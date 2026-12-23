# Called only by the carried invariant experiment (#1106), from a temporary
# workflow or the manual measurement's preparation. Cargo has no option to
# add a child of a private test module, so the pilot, the probe and the
# extraction are staged in a throwaway copy of the sources.
#
# MEASURE_CANDIDATE is the checkout, MEASURE_SCRATCH a fresh directory and
# MEASURE_CORE the processor the pilot runs on. MEASURE_ARGUMENTS
# `carry-pilot=negative` asks the pilot to pass its altered observations.
# The temporary workflow invokes build, pilot, extract and calibrate in
# separate steps so that an interrupted run still identifies its stage.
# With no argument the measurement runs the build and pilot together.
# CARRY_INPUTS names an input list (inputs/list.tsv's form) to extract into
# CARRY_DUMP; CARRY_CALIBRATE names the fork depths to calibrate.
set -euo pipefail
input="$MEASURE_CANDIDATE/research/experiments/carried-invariants"
root="$MEASURE_SCRATCH/probe"
export RUSTFLAGS="--extern carry_meter=$root/libcarry_meter.rlib"
export CARGO_INCREMENTAL=0
module=compiler/src/semantic/kernel/sources/tests/invariants
stage=${1:-sample}
case ${CARRY_ALLOCATOR:-meter} in
    meter|plain) instrument=${CARRY_ALLOCATOR:-meter} ;;
    *) exit 2 ;;
esac
if [[ "$stage" == build || "$stage" == sample ]]; then
    mkdir -p "$root"
    # The toolchain pin and cargo settings come too, so the copy builds with the
    # repository's own toolchain rather than the machine's default.
    git -C "$MEASURE_CANDIDATE" archive HEAD compiler lib spec tests docs .github .cargo rust-toolchain.toml README.md \
        > "$MEASURE_SCRATCH/src.tar"
    tar -xf "$MEASURE_SCRATCH/src.tar" -C "$root"
    cd "$root"
    cp "$input"/pilot.{rs,wf} "$module/"
    mkdir -p "$module/../one"
    cp "$input/problems.rs" "$module/../one/problems.rs"
    printf '\nmod problems;\n' >> "$module/../one.rs"
    printf '\nmod pilot;\n' >> "$module.rs"
    cp "$input/probe.rs" compiler/src/semantic/kernel/invariant/probe.rs
    cp "$input/inventory.rs" compiler/src/semantic/check/carry.rs
    mkdir -p compiler/src/semantic/kernel/state/recording
    cp "$input/stream.rs" compiler/src/semantic/kernel/state/recording/stream.rs
    git apply "$input/probe.patch"
    mkdir -p "$module/adversarial"
    cp "$input/extract.rs" "$module/adversarial/extract.rs"
    printf '\nmod extract;\n' >> "$module/adversarial.rs"
    echo "toolchain in the copy: $(rustc --version)"
    perl .github/run-check.pl carry-meter rustc --edition 2024 -O --crate-name carry_meter \
        --crate-type rlib "$input/$instrument.rs" -o "$root/libcarry_meter.rlib"
    perl .github/run-check.pl carry-build cargo test --locked --manifest-path compiler/Cargo.toml \
        --profile gate --lib --no-run
fi
cd "$root"
case "$stage" in
build) ;;
problems)
    filters=(
        carry_problems
        instances_are_formed_in_two_rounds_and_no_third
        instances_of_two_rounds_count_together_against_the_ceiling
        atoms_past_the_instances_ceiling_are_counted_before_it_is_named
        an_invariant_payload_names_its_place_and_its_repair_follows_the_disposition
        the_type_lookup_reads_the_first_value_s_type
        an_unknown_name_rejects_before_redundancy
        a_named_step_whose_lookups_pass_stops_after_the_count
    )
    perl .github/run-check.pl carry-problems cargo test --locked --offline \
        --manifest-path compiler/Cargo.toml --profile gate --lib -- "${filters[@]}" --nocapture --test-threads=1 \
        2>&1 | tee "$MEASURE_SCRATCH/problems.log"
    grep -F "test result: ok. ${#filters[@]} passed" "$MEASURE_SCRATCH/problems.log"
    ;;
pilot|sample)
    export CARRY_REPORT="$MEASURE_SCRATCH/observations"
    if [[ "${MEASURE_ARGUMENTS:-}" == carry-pilot=negative ]]; then
        export CARRY_NEGATIVE=1
    fi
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
        sha256sum "$module/pilot.wf" "$input/pilot.rs" "$input/meter.rs" "$input/probe.rs" "$input/probe.patch" "$input/extract.rs"
        cat "$CARRY_REPORT"
    } > "$details/carry-pilot-base-prepare.txt"
    cat "$details/carry-pilot-base-prepare.txt"
    if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
        {
            echo '### Carried invariant pilot'
            echo '~~~'
            cat "$details/carry-pilot-base-prepare.txt"
            echo '~~~'
        } >> "$GITHUB_STEP_SUMMARY"
    fi
    ;;
extract)
    mkdir -p "$CARRY_DUMP"
    # The test runs in the package's directory: name each input by its
    # absolute path, the fixture's programs by name.
    awk -F '\t' -v base="$MEASURE_CANDIDATE" 'BEGIN { OFS = "\t" }
        /^#/ || NF == 0 { next }
        { if ($2 == "files") for (i = 3; i <= NF; i++) if ($i !~ /^\//) $i = base "/" $i; print }' \
        "$CARRY_INPUTS" > "$MEASURE_SCRATCH/inputs.tsv"
    CARRY_INPUTS="$MEASURE_SCRATCH/inputs.tsv" perl .github/run-check.pl carry-extract cargo test --locked --offline \
        --manifest-path compiler/Cargo.toml --profile gate --lib carry_extract -- --nocapture --test-threads=1
    while IFS=$'\t' read -r name rest; do
        test -s "$CARRY_DUMP/$name.jsonl"
    done < "$MEASURE_SCRATCH/inputs.tsv"
    ;;
calibrate)
    mkdir -p "$CARRY_DUMP"
    perl .github/run-check.pl carry-calibrate taskset -c "$MEASURE_CORE" cargo test --locked --offline \
        --manifest-path compiler/Cargo.toml --profile gate --lib carry_calibrate -- --nocapture --test-threads=1
    if [[ -v CARRY_ISOLATED ]]; then
        test -s "$CARRY_DUMP/isolated.jsonl"
    else
        test -s "$CARRY_DUMP/calibration.jsonl"
    fi
    ;;
*) echo "unknown stage $stage" >&2; exit 2 ;;
esac
