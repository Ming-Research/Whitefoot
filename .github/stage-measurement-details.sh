#!/usr/bin/env bash
# Stage the regular files a measurement elected to publish before scratch is removed.
set -euo pipefail

scratch=$1
destination=$2
details=$scratch/details
[[ -d "$details" && ! -L "$scratch" && ! -L "$details" ]] || exit 0

shopt -u dotglob failglob
shopt -s nullglob
# Match the file path validation in the pinned upload-artifact action.
invalid_filename_chars=$'[":<>|*?\r\n]'
for file in "$details"/*; do
    [[ -f "$file" && ! -L "$file" ]] || continue
    if [[ ${file##*/} == *$invalid_filename_chars* ]]; then
        printf '%s\n' '::warning title=Measurement details::Skipped a file with a name that the artifact action rejects.'
        continue
    fi
    mkdir -p -- "$destination"
    cp -- "$file" "$destination/"
done
