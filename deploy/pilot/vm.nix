# The five guardian VMs of the signet pilot, and the host tools that run them.
#
#   nix-build deploy/pilot/vm.nix -A guardians -o STATE/vms     # STATE/vms-0 .. STATE/vms-4
#   nix-build deploy/pilot/vm.nix -A tools -o STATE/tools
#
# nixpkgs is the revision the repository's flake.lock pins, so the VMs, QEMU and the
# development shell come from one package set. Each VM shares the host's /nix/store read-only
# over 9p and keeps a small qcow2 root of its own; up.sh puts that disk and everything else
# a VM changes under the caller's --state-dir.
{
  memoryMiB ? 1536,
  cores ? 1,
  diskMiB ? 4096,
}:
let
  locked = (builtins.fromJSON (builtins.readFile ../../flake.lock)).nodes.nixpkgs.locked;
  nixpkgs = builtins.fetchTarball {
    url = "https://github.com/${locked.owner}/${locked.repo}/archive/${locked.rev}.tar.gz";
    sha256 = locked.narHash;
  };
  pkgs = import nixpkgs { system = "x86_64-linux"; };
  lib = pkgs.lib;

  guardian =
    index:
    let
      n = toString index;
    in
    (import "${nixpkgs}/nixos/lib/eval-config.nix" {
      system = "x86_64-linux";
      modules = [
        "${nixpkgs}/nixos/modules/virtualisation/qemu-vm.nix"
        (
          { ... }:
          {
            system.stateVersion = "25.11";
            networking.hostName = "guardian-${n}";
            virtualisation = {
              memorySize = memoryMiB;
              inherit cores;
              diskSize = diskMiB;
              # No window: up.sh passes -display none and -daemonize, and the serial console
              # goes to a file.
              graphics = true;
              qemu.consoles = [
                "tty0"
                "ttyS0,115200n8"
              ];
              # wan0: QEMU user networking, outbound only, with SSH forwarded from the host's
              # loopback. lan0: the pilot's own LAN, a user-space switch shared by the five VMs
              # and the desk. up.sh sets both variables.
              qemu.networkingOptions = lib.mkForce [
                "-netdev user,id=wan,hostfwd=tcp:127.0.0.1:\${PILOT_SSH_PORT}-:22"
                "-device virtio-net-pci,netdev=wan,mac=52:54:00:77:01:0${n}"
                "-netdev vde,id=lan,sock=\"$PILOT_VDE_SOCK\""
                "-device virtio-net-pci,netdev=lan,mac=52:54:00:77:00:0${n}"
              ];
            };
            networking.useNetworkd = true;
            networking.useDHCP = false;
            networking.firewall.enable = false;
            systemd.network.links."10-wan0" = {
              matchConfig.PermanentMACAddress = "52:54:00:77:01:0${n}";
              linkConfig.Name = "wan0";
            };
            systemd.network.links."10-lan0" = {
              matchConfig.PermanentMACAddress = "52:54:00:77:00:0${n}";
              linkConfig.Name = "lan0";
            };
            systemd.network.networks."10-wan0" = {
              matchConfig.Name = "wan0";
              networkConfig.DHCP = "ipv4";
            };
            systemd.network.networks."10-lan0" = {
              matchConfig.Name = "lan0";
              address = [ "10.77.0.1${n}/24" ];
              linkConfig.RequiredForOnline = "no";
            };
            # The drills step this clock by hand; nothing may step it back.
            services.timesyncd.enable = false;
            services.openssh = {
              enable = true;
              settings.PermitRootLogin = "prohibit-password";
              settings.PasswordAuthentication = false;
            };
            # The disposable key up.sh made is in the VM's share. Its copy lives on tmpfs, so
            # it is gone with the VM.
            systemd.services.pilot-authorized-key = {
              wantedBy = [ "multi-user.target" ];
              before = [ "sshd.service" ];
              serviceConfig.Type = "oneshot";
              script = ''
                install -d -m 0700 /run/pilot-ssh
                install -m 0600 /tmp/shared/authorized_keys /run/pilot-ssh/root
              '';
            };
            services.openssh.authorizedKeysFiles = [ "/run/pilot-ssh/%u" ];
            # The guardian's configuration and ceremony socket: tmpfs, so a reboot destroys them
            # (ADR-0007). tmpfs keeps user extended attributes, which the node's one-shot
            # generation marker needs.
            # The qemu-vm module sets the VM's file systems from this option.
            virtualisation.fileSystems."/guardian" = {
              device = "tmpfs";
              fsType = "tmpfs";
              options = [
                "mode=0700"
                "size=64m"
              ];
            };
            environment.systemPackages = with pkgs; [
              bitcoind
              iproute2
              nftables
              tcpdump
              procps
              iputils
            ];
            boot.kernelModules = [ "sch_netem" ];
          }
        )
      ];
    }).config.system.build.vm;
in
{
  guardians = map guardian [
    0
    1
    2
    3
    4
  ];
  tools = pkgs.symlinkJoin {
    name = "pilot-tools";
    paths = with pkgs; [
      vde2
      openssh
      socat
      iproute2
      util-linux
      bitcoind
      tcpdump
      coreutils
      iputils
    ];
  };
}
