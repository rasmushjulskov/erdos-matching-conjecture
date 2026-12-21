#!/usr/bin/env bash
# Use the same verifier and isolation as the two-archive run.
set -euo pipefail
exec "$(dirname "$0")/signs.sh" --compact "$@"
