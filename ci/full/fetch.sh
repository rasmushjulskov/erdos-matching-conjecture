#!/usr/bin/env bash
# Download the source archive of one job from a release. check.py compares it with the pinned digest.
#   fetch.sh JOB TAG DIR       needs GH_TOKEN and GITHUB_REPOSITORY
set -euo pipefail
job="$1" tag="$2" dir="$3"
if [[ ! "$tag" =~ ^[A-Za-z0-9._-]+$ ]]; then
  echo "ERROR: invalid release tag" >&2
  exit 1
fi
mkdir -p "$dir"
file="$(python3 -B -c 'import json, sys
print(json.load(open("meta/full/plan.json"))["archives"].get(sys.argv[1], {}).get("file", ""))' "$job")"
if [[ -z "$file" ]]; then
  echo "$job has all its sources in Git"
  exit 0
fi
for try in 1 2 3; do
  gh release download "$tag" --repo "$GITHUB_REPOSITORY" --pattern "$file" --dir "$dir" --clobber && exit 0
  echo "download failed ($try)" >&2
  sleep 20
done
exit 1
