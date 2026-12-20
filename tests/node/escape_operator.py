"""An escape wallet. It proves its credential before it is sent a parent. On loopback it
listens in plaintext; anywhere else it serves TLS 1.3 from the context it is given."""
import hashlib
import hmac
import http.server
import json
import os
import sys
import threading
import time

HOST = "127.0.0.1"
VALUES = ("wallet_id", "recipient", "txid", "challenge")


def mac(credential, role, request, answer):
    """HMAC-SHA-512 over one value per line, as docs/node.md describes it."""
    lines = ["btc-policy-node escape operator v1", role, *(str(request[key]) for key in VALUES), answer]
    return hmac.new(credential, "\n".join(lines).encode(), hashlib.sha512).hexdigest()


class Operator(http.server.ThreadingHTTPServer):
    """Takes exported parents for one vault. `tamper` lets a fixture answer dishonestly."""

    daemon_threads = False

    def __init__(self, credential, tamper=lambda path, request, status, reply: (status, reply),
                 host=HOST, port=0, tls=None):
        super().__init__((host, port), OperatorHandler)
        if tls is not None:
            self.socket = tls.wrap_socket(self.socket, server_side=True)
        self.credential = credential
        self.expected = credential
        self.tamper = tamper
        self.lock = threading.Lock()
        self.sessions = []
        self.parents = []
        self.rejected = []
        self.errors = []

    def handle_error(self, request, address):
        self.errors.append(sys.exc_info()[1])

    def answer(self, path, request, session):
        received = time.time()
        with self.lock:
            if path == "/session":
                fresh = os.urandom(32).hex()
                self.sessions.append((received, request))
                return 200, {"answer": fresh, "proof": mac(self.expected, "listener", request, fresh)}
            # One parent per session, proved over the answer this listener issued.
            if path != "/export" or session is None:
                self.rejected.append((received, request, path))
                return 401, {}
            scope, fresh = session
            if scope != tuple(request[key] for key in VALUES) or fresh != request["answer"] or \
                    not hmac.compare_digest(mac(self.expected, "node", request, fresh), request["proof"]):
                self.rejected.append((received, request, path))
                return 401, {}
            self.parents.append((received, request))
            return 200, {"receipt": mac(self.expected, "receipt", request, fresh)}


class OperatorHandler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 10
    session = None

    def log_message(self, *_):
        pass

    def handle_one_request(self):
        try:
            super().handle_one_request()
        except ConnectionResetError:
            if self.session is None:
                raise
            self.close_connection = True

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        credential = self.server.credential
        if self.headers.get("Authorization") is not None or credential in body or credential.hex().encode() in body:
            raise ValueError("the node sent its escape operator credential")
        request = json.loads(body)
        status, reply = self.server.answer(self.path, request, self.session)
        self.session = ((tuple(request[key] for key in VALUES), reply["answer"])
                        if self.path == "/session" else None)
        status, reply = self.server.tamper(self.path, request, status, reply)
        reply = json.dumps(reply).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(reply)))
        self.end_headers()
        self.wfile.write(reply)
