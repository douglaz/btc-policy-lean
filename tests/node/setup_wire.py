"""Wire fixtures for setup over TLS, including an anonymous guardian and a pinned coordinator."""
from contextlib import contextmanager
import base64
import json
import os
import re
import secrets

import ceremony as c
import tls as t
from cryptography import x509

TAG = "btc-policy/tls-setup-binding/v0"


@contextmanager
def memory_input(data):
    """An inherited descriptor for setup input. No path stores the pairing codes."""
    fd = os.memfd_create("setup-input")
    try:
        os.write(fd, data)
        os.lseek(fd, 0, os.SEEK_SET)
        yield f"/proc/self/fd/{fd}", fd
    finally:
        os.close(fd)


def identity(guardian_key, auth, tag=TAG):
    key = t.ed25519.Ed25519PrivateKey.generate()
    point = key.public_key().public_bytes(*t.RAW)
    proof = auth and t.compact(auth, c.tagged(tag, guardian_key + point))
    created = t.certificate(key, proof)
    encoding = t.serialization.Encoding.PEM
    private = key.private_bytes(encoding, t.serialization.PrivateFormat.PKCS8, t.serialization.NoEncryption())
    with memory_input(created.public_bytes(encoding) + private) as (file, _):
        context = t.context(file)
    return context


def code_parts(code):
    prefix, checksum = code.rsplit("/", 1)
    c.insist(c.sha256(prefix.encode()).hex()[:8] == checksum, "pairing code checksum differs")
    tag, addresses, point, secret = prefix.split("/")
    c.insist(tag == "btcpolicy1" and re.fullmatch(r"[0-9a-f]{64}", point) and re.fullmatch(r"[0-9a-f]{32}", secret),
             "pairing code format differs")
    return addresses.split(","), bytes.fromhex(point), secret


def unsigned(configuration):
    return re.sub(r'^channel_endorsement = "[^"]*"$', 'channel_endorsement = ""', configuration, flags=re.M)


def check_digest(configuration):
    return c.tagged("btc-policy/setup-check/v0", unsigned(configuration).encode()).hex()


def check_code(configuration):
    short = base64.b32encode(bytes.fromhex(check_digest(configuration))[:10]).decode()
    return "-".join(short[offset:offset + 4] for offset in range(0, len(short), 4))


class Client:
    def __init__(self, code, auth):
        self.addresses, self.tls_key, self.secret = code_parts(code)
        self.auth = auth
        self.context = identity(self.tls_key, auth)

    def connection(self, context=None):
        host, port = self.addresses[0].rsplit(":", 1)
        return t.Pinned(host.strip("[]"), int(port), context or self.context,
                        lambda der: x509.load_der_x509_certificate(der).public_key().public_bytes(*t.RAW) == self.tls_key)

    def request(self, route, body, *, expect=200, context=None):
        status, response = t.exchange(self.connection(context), "POST", "/setup/" + route,
                                      json.dumps(body).encode(), {"Content-Type": "application/json"})
        c.insist(expect is None or status == expect, f"setup {route} returned HTTP {status}, expected {expect}")
        return status, json.loads(response) if response else None

    def pair(self):
        _, bundle = self.request("pair", {"protocol_version": 5, "secret": self.secret,
                                           "coordinator_auth_pubkey": c.public(self.auth).hex()})
        c.insist(set(bundle) == {"parent_pubkey", "signing_pubkey", "channel_pubkey"}, "unexpected guardian bundle")
        return bundle

    def endorse(self, configuration, *, expect=200):
        return self.request("endorse", {"configuration": unsigned(configuration)}, expect=expect)[1]

    def prepare(self, configuration, pins, attempt, bearer=None, *, expect=200, **changes):
        endorsements = re.findall(r'^channel_endorsement = "([^"]*)"$', configuration, re.M)
        body = dict(check=check_digest(configuration), attempt=attempt, endorsements=endorsements,
                    normal_pin=pins[0].decode(), duress_pin=pins[1].decode())
        if bearer is not None:
            body["read_credential"] = bearer
        return self.request("prepare", body | changes, expect=expect)[1]

    def start(self, attempt, *, expect=200):
        return self.request("start", {"attempt": attempt}, expect=expect)[1]


def attempt():
    return secrets.token_hex(32)

class Stub:
    """Scripted guardian for coordinator ordering tests. Only the real guardian tests client authentication."""

    def __init__(self, held, *, change=None, host="127.0.0.1"):
        import http.server
        import socket
        import threading

        key = t.ed25519.Ed25519PrivateKey.generate()
        self.key = key.public_key().public_bytes(*t.RAW)
        self.secret = secrets.token_hex(16)
        self.calls = []
        self.configuration = None
        self.prepared = None
        self.started = None
        self.refuse_connections = False
        self.refuse_setup = False
        self.held = held
        self.change = change
        encoding = t.serialization.Encoding.PEM
        private = key.private_bytes(encoding, t.serialization.PrivateFormat.PKCS8, t.serialization.NoEncryption())
        with memory_input(t.certificate(key).public_bytes(encoding) + private) as (file, _):
            context = t.context(file, server=True)
        stub = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, *_):
                pass

            def do_POST(self):
                route = self.path.removeprefix("/setup/")
                body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                stub.calls.append(route)
                result = stub.change(stub, route, body) if stub.change else NotImplemented
                if result is NotImplemented:
                    result = stub.answer(route, body)
                if isinstance(result, bytes):
                    self.wfile.write(result)
                    self.close_connection = True
                elif result is not None:
                    self.send(*result)

            def do_GET(self):
                if self.path == "/healthz" and stub.started:
                    self.send(200, {"serving": True,
                                    "setup_attempt": c.tagged("btc-policy/setup-attempt/v0", bytes.fromhex(stub.started)).hex()})
                else:
                    self.send(404, {})

            def send(self, status, value):
                data = json.dumps(value).encode()
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                try:
                    self.wfile.write(data)
                except (OSError, ValueError):
                    pass

        class Server(http.server.ThreadingHTTPServer):
            def get_request(self):
                client, address = super().get_request()
                client.settimeout(3)
                try:
                    if stub.refuse_connections:
                        raise ConnectionError("fixture listener refused the connection")
                    if client.recv(1, socket.MSG_PEEK) == b"\x16":
                        if stub.refuse_setup:
                            raise ConnectionError("fixture has retired its setup interface")
                        client = context.wrap_socket(client, server_side=True)
                    return client, address
                except OSError:
                    client.close()
                    raise

            def handle_error(self, *_):
                pass

        self.server = Server((host, 0), Handler)
        self.worker = threading.Thread(target=self.server.serve_forever, kwargs={"poll_interval": .02})
        prefix = f"btcpolicy1/{host}:{self.server.server_port}/{self.key.hex()}/{self.secret}"
        self.code = f"{prefix}/{c.sha256(prefix.encode()).hex()[:8]}"

    def answer(self, route, body):
        if route == "pair":
            if body["secret"] != self.secret:
                return None
            return 200, {name: getattr(self.held, name) for name in ("parent_pubkey", "signing_pubkey", "channel_pubkey")}
        if route == "endorse":
            import tomllib

            self.configuration = body["configuration"]
            doc = tomllib.loads(self.configuration)
            channel = doc["channel"]
            row = next(row for row in channel["nodes"] if row["signing_pubkey"] == self.held.signing_pubkey)
            descriptor = doc["descriptor"]
            manifest = {"wallet_id": c.sha256(descriptor.encode()).hex(), "manifest_hash": channel["expected_manifest_hash"],
                        "protocol_version": doc["protocol_version"]}
            node = row | {"transport_endpoints": row["endpoints"]}
            return 200, {"endorsement": self.held.endorse(manifest, node, self.configuration)}
        if route == "prepare":
            if body["check"] != check_digest(self.configuration):
                return 422, {"error": "check"}
            self.prepared = body["attempt"]
            return 200, {"ready": self.prepared}
        if route == "start":
            if self.prepared != body["attempt"]:
                return 422, {"error": "attempt"}
            self.started = self.prepared
            return 200, {"started": self.started}
        return 404, {}

    def __enter__(self):
        self.worker.start()
        return self

    def __exit__(self, *_):
        self.server.shutdown()
        self.server.server_close()
        self.worker.join(timeout=5)
