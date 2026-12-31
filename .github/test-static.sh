#!/bin/sh
# Exercise both public Make recipes without recursively running the gate.
# Only the group and the two base consumers need to execute their commands.
set -eu
unset MAKEFLAGS MFLAGS MAKEOVERRIDES TOOLCHAIN_READY
unset REVIEW_BASE DESIGN_REVIEW_BASE STATIC_BASE_SELECTED
work=$(mktemp -d "${TMPDIR:-/tmp}/whitefoot-static.XXXXXX")
trap 'rm -rf "$work"' EXIT
export work
mkdir "$work/compiler" "$work/.github"
cp Makefile "$work/"
cp compiler/Makefile compiler/runtime-units.mk "$work/compiler/"
cd "$work"
cat > runner <<'RUNNER'
#!/bin/sh
label=$1
shift
echo "$label" >> "$work/stages"
case " $failures " in
    *" $label "*) echo "diagnostic from $label" >&2; exit 7 ;;
esac
case "$label" in
    check/static|spec-archives|readme-translation) exec "$@" ;;
esac
RUNNER
cat > .github/merge-base.sh <<'BASE'
echo resolve >> bases
if [ "$mode" = empty ]; then exit 0; fi
echo resolved
# Even if a failed command wrote a plausible base, nobody may use it.
test "$mode" != missing
BASE
for script in spec-version check-spec-archives check-readme-translation; do
    echo 'echo "$0 $*" >> bases' > ".github/$script.sh"
done

# The expected trace pins the boundary between the two public targets.
inner='repository-invariants test-fast-state test-change-scope spec-archives spec-form reference-table readme-translation spec-prose-integrity guidance source-size design-lint safety-claims'
outer="check/static $inner conformance performance-instrument rust-format compiler/lint"
errors=0
bad() {
    echo "test-static: $target ($mode, $failures): $*" >&2
    cat output >&2
    errors=1
}
check() {
    target=$1 mode=$2 failures=$3
    export mode failures
    expected=$inner
    if [ "$target" = check-group ]; then expected=$outer; fi
    base=
    if [ "$mode" = pinned ]; then base=pinned; fi
    : > stages
    : > bases
    status=0
    make --no-print-directory "$target" GROUP=static CHECK_RUN="sh $work/runner" REVIEW_BASE="$base" > output 2>&1 || status=$?
    actual=$(paste -sd ' ' stages)
    [ "$actual" = "$expected" ] || bad "ran [$actual], expected [$expected]"
    summary=$failures
    if [ "$mode" = missing ] || [ "$mode" = empty ]; then
        summary='spec-archives readme-translation'
        for label in $summary; do
            grep -i "$label.*skip.*REVIEW_BASE" output >/dev/null || bad "missing skip reason for $label"
        done
    fi
    if [ -n "$summary" ]; then
        [ "$status" -ne 0 ] || bad 'failure lost'
        grep -Fx "Failed stages: $summary" output >/dev/null || bad "expected failures [$summary]"
    else
        [ "$status" -eq 0 ] || bad "unexpected exit $status"
        if grep -q 'Failed stages:' output; then bad 'unexpected failure summary'; fi
    fi
    for label in $failures; do
        grep -Fx "diagnostic from $label" output >/dev/null || bad "lost $label diagnostic"
    done
    {
        if [ "$mode" != pinned ]; then echo resolve; fi
        echo '.github/spec-version.sh --self-test'
        for script in check-spec-archives check-readme-translation; do
            echo ".github/$script.sh --self-test"
            if [ "$mode" != missing ] && [ "$mode" != empty ]; then echo ".github/$script.sh ${base:-resolved}"; fi
        done
    } > expected
    diff -u expected bases || bad 'wrong base acquisition or comparison'
}
check static resolved 'spec-form source-size'
check check-group pinned 'spec-form source-size conformance performance-instrument rust-format'
check check-group resolved 'conformance performance-instrument'
check check-group resolved ''
check static pinned ''
check check-group pinned compiler/lint
check static resolved safety-claims
check check-group missing ''
check static empty ''

# The direct command starts the same group in parallel. Every stage must
# still run once. Wait for both failures and name them in inventory order.
: > stages
mode=pinned failures='spec-form compiler/lint'
export mode failures
if WHITEFOOT_PARALLEL_STATIC=1 make --no-print-directory check-group GROUP=static \
    CHECK_RUN="sh $work/runner" REVIEW_BASE=pinned > output 2>&1; then
    bad 'parallel failure lost'
fi
printf '%s\n' $outer | sort > expected
sort stages > actual
diff -u expected actual || bad 'parallel inventory differs'
grep -Fx "Failed stages: $failures" output >/dev/null || bad 'parallel failure summary'
exit "$errors"
