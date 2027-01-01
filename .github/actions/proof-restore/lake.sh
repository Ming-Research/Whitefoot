#!/usr/bin/env bash
# Run from the checkout. The mark belongs to the anchor, before the first
# extraction. Neither tar nor a build can restore an old inode change time.
set -euo pipefail
packed=$PWD/proof-difference
mark=$RUNNER_TEMP/anchor-mark
helper=$(cd "$(dirname "$0")" && pwd)/index.py
index=$RUNNER_TEMP/anchor.json
saved=whitefoot-anchor.json
files() {
    find . \( -type f -o -type l \) "$@" -print0
}

take_index() {
    rm -f "$index"
    if [ -f "$saved" ]; then mv "$saved" "$index"; fi
}

unpack() {
    grep -Fxq "$KEY" "$packed/key" &&
    perl -0ne 'chomp; m{^\./} && !m{(?:^|/)\.\.(?:/|$)} && unlink or die "cannot remove $_: $!\n"' < "$packed/gone" &&
    zstd -dcq "$packed/files.tar.zst" | { tar -xpf - && cat >/dev/null; }
}

case $1 in
record)
    cd proof/.lake
    take_index
    files | python3 "$helper" record
    ;;
verify)
    cd proof/.lake
    rm -f "$saved"
    unpack
    files | python3 "$helper" verify
    ;;
restore)
    # The cache action can leave files even on a miss.
    missing=
    if [ "$ANCHOR_HIT" != true ]; then
        missing=$ANCHOR
    elif [ "$KEY" != "$ANCHOR" ] && [ "$DIFFERENCE_HIT" != true ]; then
        missing=$KEY
    fi
    if [ -n "$missing" ]; then
        rm -rf "$packed"
        if [ "${FIRST:-}" != true ] || [ "$ANCHOR_HIT" != true ]; then rm -rf proof/.lake; fi
        echo "missing=$missing" >> "$GITHUB_OUTPUT"
        echo "Could not restore $missing."
        exit 0
    fi
    cd proof/.lake
    take_index
    if [ ! -f "$index" ]; then files > "$RUNNER_TEMP/anchor-files"; fi
    touch "$mark"
    sleep 1
    if [ "$KEY" != "$ANCHOR" ]; then
        if ! unpack; then
            echo "::warning::Cannot unpack $KEY. Starting clean."
            cd ../..
            rm -rf proof/.lake "$packed"
            exit 0
        fi
    fi
    echo "Restored $KEY"
    echo "matched=$KEY" >> "$GITHUB_OUTPUT"
    echo "anchor=$ANCHOR" >> "$GITHUB_OUTPUT"
    echo "WHITEFOOT_PROOF_CACHE=restored" >> "$GITHUB_ENV"
    ;;
pack|convert)
    cd proof/.lake
    path=proof/.lake
    rm -f "$RUNNER_TEMP/next.json"
    if [[ $KEY == *-on-* ]]; then
        rm -rf "$packed"
        mkdir "$packed"
        if [ "$1" = pack ]; then files -cnewer "$mark" > "$RUNNER_TEMP/candidates"; fi
        files | python3 "$helper" "$1"
        tar --format=posix --null -T "$RUNNER_TEMP/changed" -cf - |
            zstd -q -T0 -3 -o "$packed/files.tar.zst"
        echo "$KEY" > "$packed/key"
        path=proof-difference
        if [[ $KEY == proof-lake-* ]] && [ "$(wc -c < "$packed/files.tar.zst")" -gt 600000000 ]; then
            KEY=${KEY%-on-*}-a$GITHUB_RUN_ID.$GITHUB_RUN_ATTEMPT-${KEY##*-}
            path=proof/.lake
        fi
    fi
    if [[ $path == proof/.lake && $KEY == proof-lake-* ]]; then
        if [ -f "$RUNNER_TEMP/next.json" ]; then
            mv "$RUNNER_TEMP/next.json" "$saved"
        else
            files | python3 "$helper" index
            mv "$index" "$saved"
        fi
    fi
    echo "Keeping $KEY from $path"
    printf 'key=%s\npath=%s\n' "$KEY" "$path" >> "$GITHUB_OUTPUT"
    ;;
record-name)
    # A key can be as long as GitHub takes, so its record is named by a hash.
    echo "record=lean-record-$(printf %s "$KEY" | openssl dgst -sha256 -r | cut -c1-64)" >> "$GITHUB_OUTPUT"
    ;;
*) exit 2 ;;
esac
