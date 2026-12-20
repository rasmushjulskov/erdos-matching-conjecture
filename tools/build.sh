#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${CXX:-}" ]; then
    CXX=$(command -v clang++ || command -v g++ || {
        echo 'Install clang++ or g++ to build ls_search' >&2
        exit 1
    })
fi
mkdir -p bin
tmp=bin/ls_search.$$
trap 'rm -f "$tmp"' EXIT
nice -n 15 "$CXX" -O3 -std=c++17 -Wall -Wextra src/ls_search.cpp -o "$tmp"
mv -f "$tmp" bin/ls_search
