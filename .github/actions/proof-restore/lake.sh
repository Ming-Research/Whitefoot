#!/usr/bin/env bash
# Run from the checkout. The mark belongs to the anchor, before the first
# extraction. Neither tar nor a build can restore an old inode change time.
set -euo pipefail
packed=$PWD/proof-difference
mark=$RUNNER_TEMP/anchor-mark
list=$RUNNER_TEMP/anchor-files
files() {
    find . \( -type f -o -type l \) "$@" -print0
}

case $1 in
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
    files > "$list"
    touch "$mark"
    sleep 1
    if [ "$KEY" != "$ANCHOR" ]; then
        if ! { grep -Fxq "$KEY" "$packed/key" &&
            perl -0ne 'chomp; m{^\./} && !m{(?:^|/)\.\.(?:/|$)} && unlink or die "cannot remove $_: $!\n"' < "$packed/gone" &&
            zstd -dcq "$packed/files.tar.zst" | { tar -xf - && cat >/dev/null; }; }; then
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
pack)
    path=proof/.lake
    if [[ $KEY == *-on-* ]]; then
        rm -rf "$packed"
        mkdir "$packed"
        cd proof/.lake
        files | perl -0e '
            my $list = shift;
            my %here = map { $_ => 1 } <STDIN>;
            open my $in, "<", $list or die "$list: $!";
            while (<$in>) { print unless $here{$_} }
        ' "$list" > "$packed/gone"
        files -cnewer "$mark" |
            tar --format=posix --null -T - -cf - |
            zstd -q -T0 -3 -o "$packed/files.tar.zst"
        echo "$KEY" > "$packed/key"
        path=proof-difference
        if [[ $KEY == proof-lake-* ]] && [ "$(wc -c < "$packed/files.tar.zst")" -gt 600000000 ]; then
            KEY=${KEY%-on-*}-a$GITHUB_RUN_ID.$GITHUB_RUN_ATTEMPT-${KEY##*-}
            path=proof/.lake
        fi
    fi
    echo "Keeping $KEY from $path"
    printf 'key=%s\npath=%s\n' "$KEY" "$path" >> "$GITHUB_OUTPUT"
    ;;
*) exit 2 ;;
esac
