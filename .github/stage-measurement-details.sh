#!/usr/bin/env bash
# Stage the regular files a measurement elected to publish before scratch is removed.
set -euo pipefail

scratch=$1
destination=$2
details=$scratch/details
[[ -d "$details" && ! -L "$scratch" && ! -L "$details" ]] || exit 0

shopt -s nullglob
for file in "$details"/*; do
    [[ -f "$file" && ! -L "$file" ]] || continue
    mkdir -p -- "$destination"
    cp -- "$file" "$destination/"
done
