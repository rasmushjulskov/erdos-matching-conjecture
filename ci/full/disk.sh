#!/usr/bin/env bash
# Make room on a temporary GitHub runner. Never run this on your own machine.
#   disk.sh DIR [compressed]     DIR becomes a new folder, with `compressed` on a compressed file system
set -euo pipefail
if [[ "${GITHUB_ACTIONS:-}" != true || "${RUNNER_ENVIRONMENT:-}" != github-hosted ]]; then
  echo "ERROR: only for GitHub-hosted runners, because it removes installed programs" >&2
  exit 1
fi
dir="$1"
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /usr/local/.ghcup /usr/share/swift \
  /opt/hostedtoolcache/CodeQL /usr/local/share/powershell /usr/local/julia* /opt/microsoft /opt/google
sudo docker image prune --all --force >/dev/null 2>&1 || true
mkdir -p "$dir"
if [[ "${2:-}" == compressed ]]; then
  # The objects of all jobs together are larger than the free space. They compress well.
  command -v mkfs.btrfs >/dev/null || { sudo apt-get update -q; sudo apt-get install -qy --no-install-recommends btrfs-progs; }
  free="$(df --output=avail -BG "$(dirname "$dir")" | tail -1 | tr -dc 0-9)"
  truncate -s "$((free - 4))G" "$dir.img"
  mkfs.btrfs -q -m single "$dir.img"
  sudo mount -o loop,noatime,compress-force=zstd:3 "$dir.img" "$dir"
  sudo chown "$(id -u):$(id -g)" "$dir"
fi
df -h / "$dir"
