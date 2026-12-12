# The stock build cache exports one unchanged tree per commit. Build the
# instrument from that same revision in independent scratch so it can
# neither overwrite that compiler nor be used for a timed check.
set -euo pipefail
input="$MEASURE_CANDIDATE/research/experiments/generic-expansion"
root="$MEASURE_SCRATCH/probe"
mkdir "$root"
git -C "$MEASURE_CANDIDATE" archive HEAD > "$MEASURE_SCRATCH/probe.tar"
tar -xf "$MEASURE_SCRATCH/probe.tar" -C "$root"
cd "$root"
git apply "$input/probe.patch"
check=compiler/src/semantic/check
mkdir -p "$check/expansion" "$check/generics/finiteness"
cp "$input/expansion.rs" "$check/"
cp "$input/model.rs" "$check/expansion/"
cp "$input/written.rs" "$check/generics/finiteness/"
unset CARGO_TARGET_DIR
make -C compiler build
