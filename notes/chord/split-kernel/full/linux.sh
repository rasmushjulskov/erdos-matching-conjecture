#!/usr/bin/env bash
# Run in the isolated Linux checkout with independent tool and input pins.
set -euo pipefail
: "${NANODA_SHA256:?independently approved kernel digest}"
: "${PLATFORM_SHA256:?approved platform}"
: "${KIT_SHA256:?pinned job kit}"
: "${PROJECT_SHA256:?approved projector digest}"
root="$PWD"
d=notes/chord/split-kernel/full
k=build/kernel-run
kernel="${NANODA_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/nanoda_bin}"
test -f "$k/workers/linux/assignment.json"
printf '%s  %s\n' "$NANODA_SHA256" "$kernel" "$PROJECT_SHA256" "$root/target/release/project" \
    "$KIT_SHA256" "$k/portable.zip" | nice -n 15 sha256sum --quiet -c -
exec systemd-run --user --unit=nanoda-points --collect --working-directory="$root" \
    --property=Nice=15 --property=CPUQuota=100% --property=MemoryMax=4500M \
    --property=MemoryHigh=3500M --property=OOMScoreAdjust=950 --property=OOMPolicy=stop \
    --property=Restart=no --property=UMask=0077 --property=KillMode=control-group \
    --property=StandardOutput="append:$root/$k/workers/linux/service.log" \
    --property=StandardError=inherit \
    --setenv=PYTHONDONTWRITEBYTECODE=1 --setenv=LEAN_MEM_MB=4000 --setenv=SPLIT_MAX_MB=3900 \
    --setenv=CARGO_TARGET_DIR="$root/target" --setenv=LEAN_NUM_THREADS=1 --setenv=RAYON_NUM_THREADS=1 \
    --setenv=OMP_NUM_THREADS=1 --setenv=MKL_NUM_THREADS=1 --setenv=OPENBLAS_NUM_THREADS=1 \
    --setenv=NANODA_BIN="$kernel" --setenv=NANODA_SHA256="$NANODA_SHA256" \
    /usr/bin/python3 -B -S -u "$d/server.py" "$k" --platform "$PLATFORM_SHA256" \
    --kit-pin "$KIT_SHA256" --project-pin "$PROJECT_SHA256"
