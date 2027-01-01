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
    date -u +%Y-%m-%dT%H:%M:%S > "$RUNNER_TEMP/packed-at"
    echo "Keeping $KEY from $path"
    printf 'key=%s\npath=%s\n' "$KEY" "$path" >> "$GITHUB_OUTPUT"
    ;;
record-name)
    # Two builds can have one key, one after the other or from two checks at
    # once. The number GitHub gives an entry is one build's alone, and asking
    # for it says that the entry is still there. Without a name, the reader
    # restores the build and the writer keeps no record.
    # Two checks that save at once can still swap records, where both left the
    # same seconds of the same sources unfinished. Only the division follows a
    # record; Lake decides what is built.
    number() {
        gh api --method GET "repos/$GITHUB_REPOSITORY/actions/caches" -f key="$1" -f per_page=100 \
            --jq ".actions_caches[] | select(.key == \"$1\" and .created_at[:19] >= \"$2\" and (.ref == \"$GITHUB_REF\" or .ref == \"refs/heads/main\")) | .id"
    }
    since=
    if [ "${2:-}" = saved ]; then since=$(cat "$RUNNER_TEMP/packed-at"); fi
    id=$(number "$KEY" "$since") || id=
    if [[ $id =~ ^[0-9]+$ ]] && { [ "$KEY" = "${ANCHOR:-$KEY}" ] || [ -n "$(number "$ANCHOR" '')" ]; }; then
        echo "record=lean-record-$id" >> "$GITHUB_OUTPUT"
    else
        echo "No single entry of $KEY: '$id'."
    fi
    ;;
*) exit 2 ;;
esac
