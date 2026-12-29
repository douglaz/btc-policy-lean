{
  description = "Offline ceremony verifier development shell";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/aff8a0b28396750446e5537a96461bc4facdb287";
  inputs.nixpkgs-lean.url = "github:NixOS/nixpkgs/08188e72276848880a783b2a36619fe3766f3173";
  inputs.bips = {
    url = "git+https://github.com/bitcoin/bips.git?ref=refs/heads/master&rev=0eb2775bd8fffe05fabc61a6a263db0f9f503a1a";
    flake = false;
  };
  inputs.wycheproof = {
    url = "github:C2SP/wycheproof/c0cfeee0654850a5f407628a00381e6e685227cd";
    flake = false;
  };

  outputs = { nixpkgs, nixpkgs-lean, bips, wycheproof, ... }:
    let
      pkgs = nixpkgs.legacyPackages.x86_64-linux;
      inherit (nixpkgs-lean.legacyPackages.x86_64-linux) lean4;
    in {
      devShells.x86_64-linux.default = pkgs.mkShell {
        BIP_VECTORS = bips.outPath;
        WYCHEPROOF_VECTORS = wycheproof.outPath;
        SECP256K1_INCLUDE = "${pkgs.lib.getDev pkgs.secp256k1}/include";
        SECP256K1_LIB = "${pkgs.lib.getLib pkgs.secp256k1}/lib";
        OPENSSL_INCLUDE = "${pkgs.lib.getDev pkgs.openssl}/include";
        OPENSSL_LIB = "${pkgs.lib.getLib pkgs.openssl}/lib";
        # A copied executable must search the dependency store paths, without the shell's output directory.
        NIX_NO_SELF_RPATH = "1";
        buildInputs = [ pkgs.secp256k1 pkgs.openssl ];
        packages = [
          lean4
          pkgs.bitcoind
          pkgs.strace
          pkgs.util-linux
          pkgs.iproute2
          pkgs.git
          pkgs.pkg-config
          (pkgs.python3.withPackages (ps: [ ps.cryptography ps.argon2-cffi ps.pycryptodome ps.pyyaml ]))
        ];
      };
    };
}
