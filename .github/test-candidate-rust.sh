#!/usr/bin/env bash
# Tests of .github/toolchain/candidate-rust.sh, the release recipe's choice of
# Rust for a candidate's sources.
#
# Reference: a candidate that declares a toolchain, at its root or in
# `compiler/`, is built with it; one without a declaration is built with stable,
# also when it lies inside the recipe's checkout, whose own declaration rustup
# would otherwise find. RUSTUP_TOOLCHAIN is what rustup takes over every file,
# so the checks read it from the command the entry runs.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
helper=${TEST_HELPER:-$here/toolchain/candidate-rust.sh}
work=$(mktemp -d "${TMPDIR:-/tmp}/test-candidate-rust.XXXXXX")
trap 'rm -rf "$work"' EXIT
unset RUSTUP_TOOLCHAIN

die() {
    echo "test-candidate-rust: $*" >&2
    exit 1
}

# shellcheck disable=SC1090
. "$helper"

selected() {
    candidate_rust "$1" sh -c 'printf "%s" "${RUSTUP_TOOLCHAIN-declared}"'
}

# The package qualification's layout: the candidate inside the recipe's
# checkout, which declares a toolchain of its own.
recipe=$work/recipe
for candidate in undeclared compiler-pin root-pin; do
    mkdir -p "$recipe/$candidate/compiler"
done
printf '[toolchain]\nchannel = "recipe"\n' > "$recipe/rust-toolchain.toml"
printf '[toolchain]\nchannel = "old"\n' > "$recipe/compiler-pin/compiler/rust-toolchain.toml"
printf '[toolchain]\nchannel = "new"\n' > "$recipe/root-pin/rust-toolchain.toml"

[ "$(selected "$recipe/undeclared")" = stable ] || die "a candidate without a declaration does not get stable"
[ "$(selected "$recipe/compiler-pin")" = declared ] || die "a compiler/ declaration is overridden"
[ "$(selected "$recipe/root-pin")" = declared ] || die "a root declaration is overridden"

# Each mutant must fail the check of the condition it breaks.
if [ -z "${TEST_HELPER:-}" ]; then
    mutant() {
        local name=$1 expression=$2 diagnostic=$3
        local copy=$work/mutant-$name.sh output=$work/mutant-$name.txt
        sed -e "$expression" "$helper" > "$copy"
        if cmp -s "$copy" "$helper"; then
            die "mutant $name: the expression changed nothing"
        fi
        if TEST_HELPER=$copy bash "$0" > "$output" 2>&1; then
            die "mutant $name: its checks passed"
        fi
        grep -Fxq "test-candidate-rust: $diagnostic" "$output" ||
            die "mutant $name: expected '$diagnostic', got: $(cat "$output")"
    }
    mutant no-fallback 's|export RUSTUP_TOOLCHAIN=stable|:|' "a candidate without a declaration does not get stable"
    mutant no-root-declaration 's|! -f \.\./rust-toolchain\.toml &&|-n x \&\&|' "a root declaration is overridden"
    echo "candidate Rust: 3 checks passed, 2 mutants were detected"
fi
