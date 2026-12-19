# Called only by the manual carry pilot. Cargo has no option to add a
# child of a private test module. Stage it in a throwaway source copy.
set -euo pipefail
input="$MEASURE_CANDIDATE/research/experiments/carried-invariants"
root="$MEASURE_SCRATCH/probe"
mkdir -p "$root"
# The toolchain pin and cargo settings come too, so the copy builds with the
# repository's own toolchain rather than the machine's default.
git -C "$MEASURE_CANDIDATE" archive HEAD compiler lib spec tests docs .github .cargo rust-toolchain.toml README.md \
    > "$MEASURE_SCRATCH/src.tar"
tar -xf "$MEASURE_SCRATCH/src.tar" -C "$root"
cd "$root"
module=compiler/src/semantic/kernel/sources/tests/invariants
cp "$input"/pilot.{rs,wf} "$module/"
printf '\nmod pilot;\n' >> "$module.rs"
export CARRY_REPORT="$MEASURE_SCRATCH/observations"
if [[ "$MEASURE_ARGUMENTS" == carry-pilot=negative ]]; then
    export CARRY_NEGATIVE=1
fi
rustc --version
perl .github/run-check.pl carry-meter rustc --edition 2024 -O --crate-name carry_meter \
    --crate-type rlib "$input/meter.rs" -o "$root/libcarry_meter.rlib"
export RUSTFLAGS="--extern carry_meter=$root/libcarry_meter.rlib"
export CARGO_INCREMENTAL=0
perl .github/run-check.pl carry-build cargo test --locked --manifest-path compiler/Cargo.toml \
    --profile gate --lib --no-run
perl .github/run-check.pl carry-sample taskset -c "$MEASURE_CORE" cargo test --locked --offline \
    --manifest-path compiler/Cargo.toml --profile gate --lib carry_observation_pilot -- --nocapture --test-threads=1
test -s "$CARRY_REPORT"
# The measurement workflow publishes this directory when a request sets
# publish_details=yes; a temporary workflow prints the same file.
details="$MEASURE_SCRATCH/../details"
mkdir -p "$details"
{
    git -C "$MEASURE_CANDIDATE" rev-parse HEAD
    rustc --version
    sha256sum "$module/pilot.wf" "$input/pilot.rs" "$input/meter.rs"
    cat "$CARRY_REPORT"
} > "$details/carry-pilot-base-prepare.txt"
cat "$details/carry-pilot-base-prepare.txt"
{
    echo '### Carried invariant pilot'
    echo '~~~'
    cat "$details/carry-pilot-base-prepare.txt"
    echo '~~~'
} >> "$GITHUB_STEP_SUMMARY"
