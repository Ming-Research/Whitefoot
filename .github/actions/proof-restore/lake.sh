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
receive)
    tree=$(git rev-parse HEAD:proof)
    prefix=proof-lake-v2-$CONFIG-
    if [ -d proof-difference ]; then
        key=$(cat "$packed/key")
        base=${key#"$prefix"on-}
        base=${base%"-$tree"}
        [[ $base =~ ^a[0-9]+\.[0-9]+-[0-9a-f]{40,64}$ && $key == "$prefix"on-"$base"-"$tree" ]]
        echo "anchor=$prefix$base" >> "$GITHUB_OUTPUT"
    else
        test -d proof/.lake
        key=${prefix}a$GITHUB_RUN_ID.$GITHUB_RUN_ATTEMPT-$tree
    fi
    echo "key=$key" >> "$GITHUB_OUTPUT"
    ;;
check)
    if [ -n "$ANCHOR" ]; then
        [ "$ANCHOR_HIT" = true ] || { echo "Missing $ANCHOR. Saving nothing."; exit 1; }
        (cd proof/.lake && take_index && unpack) || { echo "Cannot unpack $KEY. Saving nothing."; exit 1; }
    fi
    # The Whitefoot library includes both Whitefoot and every Fixtures module.
    if ! (cd proof && lake --no-build build Whitefoot); then
        echo "::warning::Lake could not confirm that $KEY is up to date. Saving nothing."
        exit 0
    fi
    if [ -n "$ANCHOR" ]; then
        printf 'key=%s\npath=proof-difference\n' "$KEY" >> "$GITHUB_OUTPUT"
    else
        bash "$0" pack
    fi
    ;;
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
pack|convert|send)
    if [ "$1" = send ]; then
        # Main is read only. Compare every file because these builds did
        # not start on the same machine. Keep stdout for the archive.
        packed=$RUNNER_TEMP/proof-difference
    fi
    cd proof/.lake
    path=proof/.lake
    rm -f "$RUNNER_TEMP/next.json"
    if [[ $KEY == *-on-* ]]; then
        rm -rf "$packed"
        mkdir "$packed"
        if [ "$1" = pack ]; then files -cnewer "$mark" > "$RUNNER_TEMP/candidates"; fi
        if [ "$1" = send ]; then
            # proof-sources.pl keep removes the executables before saving.
            files ! -path './build/bin/*' | python3 -I "$helper" send
        else
            files | python3 "$helper" "$1"
        fi
        tar --format=posix --null -T "$RUNNER_TEMP/changed" -cf - |
            zstd -q -T0 -3 -o "$packed/files.tar.zst"
        echo "$KEY" > "$packed/key"
        path=proof-difference
        if [[ $KEY == proof-lake-* ]] && [ "$(wc -c < "$packed/files.tar.zst")" -gt 600000000 ]; then
            if [ "$1" != send ]; then KEY=${KEY%-on-*}-a$GITHUB_RUN_ID.$GITHUB_RUN_ATTEMPT-${KEY##*-}; fi
            path=proof/.lake
        fi
    fi
    if [ "$1" = send ]; then
        if [ "$path" = proof/.lake ]; then
            tar --exclude=proof/.lake/build/bin -C ../.. -cf - proof/.lake | zstd -q -T0 -3
        else
            tar -C "$RUNNER_TEMP" -cf - proof-difference | zstd -q -1
        fi
        exit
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
