#!/bin/sh
# Check .github/compiler-release-retention.sh on listings that name every
# release kind, and that the selection it replaced would have removed a
# bundled release, or let one take the newest lightweight release's place.
# Each case reads its own keep file, so the checked-in one never changes a
# verdict here; the last cases hold the checked-in file to its form and show
# the script reads it when given none.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
script=$here/compiler-release-retention.sh
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
nokeep=$scratch/none.txt
: > "$nokeep"
cutoff=2026-09-20T00:00:00Z
tab=$(printf '\t')

fail() {
    echo "test-compiler-release-retention: $1" >&2
    exit 1
}

# listing "DATE TAG" ... -- the input lines, tab separated.
listing() {
    for line in "$@"; do
        printf '%s\n' "$line" | sed "s/ /$tab/"
    done
}

# expect NAME EXPECTED_OUTPUT LISTING [KEEPFILE] -- compare the script's whole
# output, with no release kept by name unless KEEPFILE says so.
expect() {
    actual=$(printf '%s\n' "$3" | sh "$script" "$cutoff" "${4:-$nokeep}")
    [ "$actual" = "$2" ] || fail "$1: expected
$2
got
$actual"
}

# The selection before bundled releases existed, kept to show the cases below
# separate the two: it removed what is older than the cutoff, except the
# newest release that is not an experiment.
legacy() {
    printf '%s\n' "$1" | awk -F '\t' -v cutoff="$cutoff" '
        $2 !~ /^wf-exp-/ && newest == "" { newest = $2 }
        $1 < cutoff && $2 != newest { print $2 }'
}

# Age removes, and the newest lightweight release stays at any age.
old=$(listing '2026-08-01T00:00:00Z wf-aaaaaaaaaaaa' '2026-07-01T00:00:00Z wf-bbbbbbbbbbbb')
expect 'age and the newest lightweight release' \
"keep${tab}wf-aaaaaaaaaaaa${tab}newest
remove${tab}wf-bbbbbbbbbbbb" "$old"

# A recent release is not removed, however many are newer than it.
recent=$(listing '2026-10-01T00:00:00Z wf-aaaaaaaaaaaa' '2026-09-25T00:00:00Z wf-bbbbbbbbbbbb')
expect 'recent releases' "keep${tab}wf-aaaaaaaaaaaa${tab}newest" "$recent"

# An old bundled release is kept by name and does not take the newest place,
# which stays with the lightweight release a downstream pins; experiment
# releases, bundled or not, go by age.
mixed=$(listing \
    '2026-08-03T00:00:00Z wf-cccccccccccc-bundled' \
    '2026-08-02T00:00:00Z wf-exp-dddddddddddd-bundled' \
    '2026-08-01T00:00:00Z wf-aaaaaaaaaaaa' \
    '2026-07-01T00:00:00Z wf-exp-eeeeeeeeeeee' \
    '2026-06-01T00:00:00Z wf-bbbbbbbbbbbb')
expect 'bundled and experiment releases' \
"keep${tab}wf-cccccccccccc-bundled${tab}bundled
remove${tab}wf-exp-dddddddddddd-bundled
keep${tab}wf-aaaaaaaaaaaa${tab}newest
remove${tab}wf-exp-eeeeeeeeeeee
remove${tab}wf-bbbbbbbbbbbb" "$mixed"

# The previous selection takes the old bundled release as the newest, which
# drops the lightweight release downstreams pin ...
case $(legacy "$mixed") in
    *wf-aaaaaaaaaaaa*) ;;
    *) fail 'the mixed listing no longer separates the legacy selection' ;;
esac
# ... and, once a lightweight release follows it, removes the bundled one.
later=$(listing '2026-10-05T00:00:00Z wf-ffffffffffff' '2026-08-03T00:00:00Z wf-cccccccccccc-bundled')
case $(legacy "$later") in
    *wf-cccccccccccc-bundled*) ;;
    *) fail 'the later listing no longer separates the legacy selection' ;;
esac
expect 'a bundled release outlives a newer lightweight release' \
"keep${tab}wf-ffffffffffff${tab}newest
keep${tab}wf-cccccccccccc-bundled${tab}bundled" "$later"

# A release named in the keep file stays at any age, comments and blank lines
# in the file name nothing, and a release outside it is still removed by age.
keep=$scratch/keep.txt
printf '# pinned by a downstream\n\nwf-bbbbbbbbbbbb\n' > "$keep"
old=$(listing '2026-08-01T00:00:00Z wf-aaaaaaaaaaaa' '2026-07-01T00:00:00Z wf-bbbbbbbbbbbb' '2026-06-01T00:00:00Z wf-cccccccccccc')
expect 'a listed release outlives its age' \
"keep${tab}wf-aaaaaaaaaaaa${tab}newest
keep${tab}wf-bbbbbbbbbbbb${tab}listed
remove${tab}wf-cccccccccccc" "$old" "$keep"

# A listed release does not take the newest place, so a release a newer
# lightweight release follows stays kept by name, and the newest lightweight
# release is kept as well.
printf 'wf-aaaaaaaaaaaa\n' > "$keep"
newer=$(listing '2026-10-05T00:00:00Z wf-ffffffffffff' '2026-08-01T00:00:00Z wf-aaaaaaaaaaaa' '2026-07-01T00:00:00Z wf-bbbbbbbbbbbb')
expect 'a listed release behind a newer lightweight release' \
"keep${tab}wf-ffffffffffff${tab}newest
keep${tab}wf-aaaaaaaaaaaa${tab}listed
remove${tab}wf-bbbbbbbbbbbb" "$newer" "$keep"
# Without the list the same release is removed by age, so the list decides.
expect 'the same listing with no keep file' \
"keep${tab}wf-ffffffffffff${tab}newest
remove${tab}wf-aaaaaaaaaaaa
remove${tab}wf-bbbbbbbbbbbb" "$newer"

# A listed release does not take the newest place when it is the newest
# lightweight release itself: the place goes to the first release the file
# does not name, as a bundled release leaves it, and the listed one is
# reported as listed.
expect 'a listed release does not take the newest place' \
"keep${tab}wf-aaaaaaaaaaaa${tab}listed
keep${tab}wf-bbbbbbbbbbbb${tab}newest" "$(listing '2026-10-01T00:00:00Z wf-aaaaaaaaaaaa' '2026-08-01T00:00:00Z wf-bbbbbbbbbbbb')" "$keep"

# An unreadable keep file is an error, never an empty list.
if printf '' | sh "$script" "$cutoff" "$scratch/absent.txt" 2>/dev/null; then
    fail 'a missing keep file was accepted'
fi

# The checked-in keep file lists only lightweight releases of main commits,
# which a bundled release or an experiment release never needs.
repo_keep=$here/compiler-release-keep.txt
[ -r "$repo_keep" ] || fail 'compiler-release-keep.txt is missing'
bad=$(grep -v -E '^[[:space:]]*(#.*)?$' "$repo_keep" | grep -v -E '^wf-[0-9a-f]{12}$' || true)
[ -z "$bad" ] || fail "compiler-release-keep.txt lists a line that is not a lightweight release tag: $bad"

# The cleanup workflow gives the script no keep file, so it reads the checked-in
# one: the file must be readable there, and each release it names is kept
# behind a newer lightweight release whatever its age.
printf '' | sh "$script" "$cutoff" > /dev/null || fail 'the checked-in keep file cannot be read by default'
for tag in $(grep -v -E '^[[:space:]]*(#.*)?$' "$repo_keep"); do
    got=$(listing '2026-10-05T00:00:00Z wf-ffffffffffff' "2020-01-01T00:00:00Z $tag" | sh "$script" "$cutoff")
    want="keep${tab}wf-ffffffffffff${tab}newest
keep${tab}${tag}${tab}listed"
    [ "$got" = "$want" ] || fail "the checked-in keep file does not keep $tag by default: got
$got"
done

# The release the downstream mains pin is kept at the run of 2027-01-04 13:00
# UTC, whose cutoff is 2026-12-05T13:00:00Z: it was published before that cutoff
# and is not the newest release, so only the keep file keeps it.
frozen_got=$(listing '2026-12-07T20:40:53Z wf-127a075cb4cc' '2026-12-05T01:22:03Z wf-fdb30312b4ce' | sh "$script" 2026-12-05T13:00:00Z)
frozen_want="keep${tab}wf-127a075cb4cc${tab}newest
keep${tab}wf-fdb30312b4ce${tab}listed"
[ "$frozen_got" = "$frozen_want" ] || fail "the checked-in keep file does not keep wf-fdb30312b4ce at the 2027-01-04 cutoff: got
$frozen_got"

echo 'test-compiler-release-retention: ok'
