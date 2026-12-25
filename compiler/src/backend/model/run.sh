#!/usr/bin/env bash
# Checks the map's and the shared objects' protocols with GenMC, which visits
# every execution of a small client of the production source that the memory
# model allows. Runs inside the image runtime-model.yml pins:
#
#   run.sh PART...       runs the rows of those parts and judges each
#   run.sh self-test     shows that the judge refuses four wrong rows
#
# Any row that does not give what it expects makes the exit status 1. A bash
# script because GenMC judges one client at a time and knows nothing of an
# expected violation, and because its image holds no build tool of ours.
set -u
here=$(cd "$(dirname "$0")" && pwd)
backend=$(dirname "$here")

# One row a line: PART SOURCE VARIANT FLAGS MODEL SECONDS EXPECTED. FLAGS are
# joined by commas. EXPECTED is `ok`, every execution visited and none a
# violation, or the line of GenMC's log that names the violation.
rows() {
    local case hash model
    # The map: one key's writers (1 to 3), a whole hold (4), a reader (5), a
    # move (6, 9), two keys at once (7, 8), payload-only writes (10, 11), a
    # suspended holder beside another statement of its user (12), a move left
    # unfinished (13), and the way in past a hold (14).
    for model in rc11 imm; do
        for case in 1 2 3 4 5 6 7 8 10 11 12 14; do
            echo "map-$model map good -DCASE=$case $model 600 ok"
        done
        # Patience used up at the first wait: the statement holds the map.
        for case in 1 3 4 5 6 7 8 10 11; do
            echo "map-$model map good -DHASTY,-DCASE=$case $model 600 ok"
        done
        # An absent key stays absent until the payload-only statement ends.
        for case in 10 11; do
            echo "map-$model map good -DSTABLE=1,-DCASE=$case $model 600 ok"
        done
        # Every key has one of two hashes.
        for case in 2 3; do
            echo "map-$model map good -DWF_CMAP_TAG_MASK=1,-DCASE=$case $model 1200 ok"
        done
    done
    # The unfinished move did not finish under IMM in 600 s.
    echo "map-rc11 map good -DCASE=13 rc11 600 ok"
    # The two keys' move. IMM takes half an hour, so it runs only on request.
    echo "map-rc11 map good -DCASE=9 rc11 1200 ok"
    echo "map-imm-move map good -DCASE=9 imm 2700 ok"
    # Shared objects: two threads under both models, then three.
    for model in rc11 imm; do
        for case in 1 2 3 4 10 12; do
            echo "shared-short shared good -DCASE=$case,-DDUE=0 $model 600 ok"
            echo "shared-short shared good -DCASE=$case,-DDUE=2 $model 600 ok"
        done
        for case in 4 10 12; do
            echo "shared-short shared good -DCASE=$case,-DDUE=2,-DAGED $model 600 ok"
        done
    done
    # A statement that takes to read, which only a map's lock is asked for.
    for case in 14 15; do
        echo "shared-short shared good -DCASE=$case,-DDUE=0 rc11 600 ok"
    done
    for case in 5 6 7; do
        echo "shared-short shared good -DCASE=$case,-DDUE=0 rc11 600 ok"
        echo "shared-short shared good -DCASE=$case,-DDUE=2 rc11 600 ok"
    done
    echo "shared-guard shared good -DCASE=8,-DDUE=2 rc11 900 ok"
    echo "shared-guard shared good -DCASE=8,-DDUE=2,-DAGED rc11 900 ok"
    echo "shared-guard shared good -DCASE=11,-DDUE=2 rc11 900 ok"
    echo "shared-guard shared good -DCASE=11,-DDUE=2,-DAGED rc11 900 ok"
    echo "shared-guards shared good -DCASE=9,-DDUE=2 rc11 1700 ok"
    echo "shared-guards shared good -DCASE=9,-DDUE=2,-DAGED rc11 1700 ok"
    echo "shared-unwritten shared good -DCASE=13,-DDUE=2 rc11 1500 ok"
    echo "shared-unwritten shared good -DCASE=13,-DDUE=2,-DAGED rc11 1500 ok"
    # Each property's planted fault must be found, for its own reason.
    local race='Error: Non-atomic race!'
    echo "faults map first-claim -DCASE=1 rc11 300 $race"
    for case in 1 2; do
        echo "faults map first-claim -DCELLS_ONLY,-DCASE=$case rc11 300 Assertion violation: cells_of(K, &value) == 1"
    done
    echo "faults map map-relaxed-unlock -DCASE=1 rc11 300 Error: Attempt to access non-allocated memory!"
    echo "faults map map-hold-unseen -DCASE=4 rc11 300 $race"
    echo "faults map map-move-unseen -DCASE=9 rc11 300 Assertion violation: cells_of(H, &value) == 1"
    echo "faults map map-reader-unseen -DCASE=5 rc11 300 $race"
    echo "faults map map-reader-late -DCASE=5 rc11 300 $race"
    # A hold whose wake is lost: it parked, and its thread was never woken.
    local lost='Assertion violation: atomic_load(&a->woken)'
    echo "faults map map-drain-late -DCASE=4 rc11 300 $lost"
    echo "faults map map-exit-unordered -DCASE=4 rc11 300 $lost"
    echo "faults map map-active-flag -DCASE=12 rc11 300 Assertion violation: inside_k == 0"
    echo "faults map map-door-early -DCASE=14 rc11 300 Assertion violation: atomic_load_explicit(&map->gate, memory_order_relaxed) == 0"
    echo "faults map map-block-dropped -DCASE=13 rc11 300 Assertion violation: cells_of(G, &value) == 1"
    echo "faults shared shared-relaxed-unlock -DCASE=1,-DDUE=0 rc11 300 $race"
    echo "faults shared shared-lost-wake -DCASE=1,-DDUE=0 rc11 300 Error: Liveness violation!"
    echo "faults shared shared-claim-late -DCASE=3,-DDUE=0 rc11 300 Error: Liveness violation!"
    echo "faults shared shared-grant-unseen -DCASE=3,-DDUE=0 rc11 300 Error: Liveness violation!"
    echo "faults shared shared-claim-run -DCASE=14,-DDUE=0 rc11 300 $race"
    echo "faults shared shared-turn-lost -DCASE=12,-DDUE=2,-DAGED rc11 300 Error: Liveness violation!"
}

# Rows the judge must refuse, each with the verdict it must give instead of
# an expected violation.
wrong_rows() {
    echo "wrong map first-claim -DCELLS_ONLY,-DCASE=1 rc11 300 ok"
    echo "wrong map good -DCASE=1 rc11 300 Error: Non-atomic race!"
    echo "wrong shared good -DCASE=9,-DDUE=2 rc11 1 ok"
    echo "wrong map unmatched -DCASE=1 rc11 300 Error: Non-atomic race!"
}
wrong_verdicts='FAILED: a violation where none was expected
FAILED: the expected violation was not found
FAILED: not finished in 1 s
FAILED: planted fault unmatched no longer matches the source'

# fault VARIANT FILE FROM TO [FROM TO]...: a copy of the runtime with each
# FROM, which one line holds, changed.
fault() {
    local variant=$1 file=$2
    shift 2
    cp -R "$out/good" "$out/$variant"
    while [ $# -gt 0 ]; do
        if [ "$(grep -cF -- "$1" "$out/$variant/$file")" != 1 ]; then
            rm -rf "${out:?}/$variant"
            return
        fi
        FROM=$1 TO=$2 perl -pi -e 's/\Q$ENV{FROM}\E/$ENV{TO}/' "$out/$variant/$file"
        shift 2
    done
}
plant() {
    case $1 in
    first-claim) # the protocol before a claim was marked pending and settled
        cp -R "$out/good" "$out/$1"
        # No fuzz: a context line that changed is a fault to plant again.
        (cd "$out/$1" && patch -s -F0 -p4 < "$here/first-claim.patch") || rm -rf "${out:?}/$1" ;;
    map-relaxed-unlock) fault "$1" concurrent_map.c \
        'static inline void unlock(cell *c, uint64_t key) { atomic_store_explicit(&c->key, key, memory_order_release); }' \
        'static inline void unlock(cell *c, uint64_t key) { atomic_store_explicit(&c->key, key, memory_order_relaxed); }' ;;
    map-hold-unseen) fault "$1" concurrent_map.c \
        'if (atomic_load_explicit(&map->users[i].active, memory_order_seq_cst) != 0)' 'if (0)' ;;
    map-drain-late) fault "$1" concurrent_map.c 'if (!drained(map) || ' 'if (1 || ' ;;
    map-exit-unordered) fault "$1" concurrent_map.c \
        'atomic_fetch_sub_explicit(&u->active, 1, memory_order_seq_cst);' \
        'atomic_fetch_sub_explicit(&u->active, 1, memory_order_release);' ;;
    map-active-flag) fault "$1" concurrent_map.c \
        'atomic_fetch_add_explicit(&u->active, 1, memory_order_seq_cst);' \
        'atomic_store_explicit(&u->active, 1, memory_order_seq_cst);' \
        'atomic_fetch_sub_explicit(&u->active, 1, memory_order_seq_cst);' \
        'atomic_store_explicit(&u->active, 0, memory_order_seq_cst);' ;;
    map-door-early) fault "$1" concurrent_map.c \
        'WF_CMAP_LOCK_GIVE(map->hold_lock, 0);' '' \
        'if (WF_CMAP_LOCK_TAKE(map->hold_lock, 0, frame))' \
        'if (WF_CMAP_LOCK_TAKE(map->hold_lock, 0, frame) || (WF_CMAP_LOCK_GIVE(map->hold_lock, 0), 0))' ;;
    map-block-dropped) fault "$1" concurrent_map.c \
        'if (move_block(map, t, nt, block, index))' 'if (1)' ;;
    map-move-unseen) fault "$1" concurrent_map.c \
        'if (atomic_load_explicit(&t->next, memory_order_seq_cst) == NULL)' 'if (1)' ;;
    map-reader-unseen) fault "$1" concurrent_map.c \
        'while (atomic_load_explicit(&c->value, memory_order_seq_cst) >> READER_SHIFT)' 'while (0)' ;;
    map-reader-late) fault "$1" concurrent_map.c \
        'if (atomic_load_explicit(&c->key, memory_order_seq_cst) != k) {' 'if (0) {' ;;
    shared-relaxed-unlock) fault "$1" completion/bridge.c \
        'atomic_flag_clear_explicit(flag, memory_order_release);' 'atomic_flag_clear_explicit(flag, memory_order_relaxed);' ;;
    shared-lost-wake) fault "$1" completion/bridge.c \
        'if (gate == WF_WAKE_EARLY) wf_context_ready(context);' '' ;;
    shared-claim-late) fault "$1" completion/bridge.c \
        'if (wf_shared_claims(shared) == NULL && wf_shared_admits(shared, write)) {' 'if (0) {' ;;
    shared-grant-unseen) fault "$1" completion/bridge.c \
        'int parks = atomic_load_explicit(&claim->state, memory_order_relaxed) != WF_CLAIM_GRANTED;' 'int parks = 1;' ;;
    shared-claim-run) fault "$1" completion/bridge.c \
        'more = claim != tail && claim->write == 0u && claim->next->write == 0u;' 'more = claim != tail;' ;;
    shared-turn-lost) fault "$1" completion/bridge.c \
        'if (candidate->shared_turn == shared || candidate->shared_holds != 0u' 'if (candidate->shared_holds != 0u' ;;
    unmatched) fault "$1" concurrent_map.c 'no line of the source holds this text' '' ;;
    *) echo "run.sh: no planted fault $1" >&2; exit 2 ;;
    esac
}

judge() { # LOG STATUS SECONDS EXPECTED: the row's verdict
    local complete
    complete=$(sed -n 's/^Number of complete executions explored: //p' "$1")
    if [ "$2" = 124 ]; then
        echo "FAILED: not finished in $3 s"
    elif [ "$4" = ok ]; then
        if [ "$2" = 0 ] && grep -qx 'No errors were detected.' "$1" && [ "${complete:-0}" -gt 0 ]; then
            echo passed
        elif grep -q '^Error: .*!$' "$1"; then
            echo "FAILED: a violation where none was expected"
        else
            echo "FAILED: no complete check (exit $2, ${complete:-0} complete executions)"
        fi
    elif [ "$2" != 0 ] && grep -qxF -- "$4" "$1"; then
        echo passed
    else
        echo "FAILED: the expected violation was not found"
    fi
}

one() { # NUMBER: runs that row and writes its log, table line and verdict
    local source variant flags model limit expected begin status passes base verdict
    read -r _ source variant flags model limit expected <<< "$(sed -n "$1p" "$out/rows")"
    base=$out/$(printf %03d "$1")
    begin=$SECONDS
    if [ ! -d "$out/$variant" ]; then
        verdict="FAILED: planted fault $variant no longer matches the source"
        : > "$base.log"
    else
        # A map's waits are assumptions already; a shared object's stay loops,
        # whose endless turning --check-liveness reports.
        passes='--disable-spin-assume --disable-loop-jump-threading'
        [ "$source" = shared ] && passes='--check-liveness --disable-function-inliner'
        # GenMC's own compile flags, then only what main reaches: its passes
        # do not finish on the whole of bridge.c in minutes.
        # shellcheck disable=SC2086
        clang-19 -fno-discard-value-names -Xclang -disable-O0-optnone -g -D_GNU_SOURCE \
            -I/usr/local/include/genmc/runtime -I"$out/$variant" ${flags//,/ } -fno-builtin -w \
            -S -emit-llvm -o "$base.raw.ll" "$here/$source.c" > "$base.log" 2>&1 &&
        opt-19 -S -passes=internalize,globaldce -internalize-public-api-list=main \
            "$base.raw.ll" -o "$base.ll" >> "$base.log" 2>&1 &&
        timeout "$limit" genmc "--$model" $passes --disable-estimation --disable-load-annotation \
            "$base.ll" >> "$base.log" 2>&1
        status=$?
        verdict=$(judge "$base.log" "$status" "$limit" "$expected")
    fi
    echo "$verdict" > "$base.verdict"
    printf '%-7s %-22s %-34s %-5s %9s %9s %6s  %s\n' "$source" "$variant" "$flags" "$model" \
        "$(sed -n 's/^Number of complete executions explored: //p' "$base.log")" \
        "$(sed -n 's/^Number of blocked executions seen: //p' "$base.log")" \
        "$((SECONDS - begin))" "$verdict" | tee "$base.line"
}

[ $# -gt 0 ] || { echo "usage: run.sh PART... | self-test" >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [ "$1" = self-test ]; then
    wrong_rows > "$out/rows"
else
    for part in "$@"; do
        rows | awk -v part="$part" '$1 == part { print; found = 1 } END { exit !found }' >> "$out/rows" ||
            { echo "run.sh: no part $part" >&2; exit 2; }
    done
fi
cp -R "$backend" "$out/good"
awk '$3 != "good" { print $3 }' "$out/rows" | sort -u > "$out/variants"
while read -r variant; do plant "$variant"; done < "$out/variants"
export -f one judge
export out here
printf '%-7s %-22s %-34s %-5s %9s %9s %6s  %s\n' source variant flags model complete blocked secs verdict
seq "$(wc -l < "$out/rows")" | xargs -n 1 -P "$(nproc)" bash -c 'one "$1"' _

if [ "$1" = self-test ]; then
    cat "$out"/*.verdict > "$out/verdicts"
    diff <(echo "$wrong_verdicts") "$out/verdicts" || { echo "run.sh: the judge gave other verdicts"; exit 1; }
    echo "The judge refused every wrong row for its reason."
    exit 0
fi
failed=0
for verdict in "$out"/*.verdict; do
    grep -qx passed "$verdict" && continue
    failed=$((failed + 1))
    echo "===== $(cat "${verdict%.verdict}.line")"
    head -20 "${verdict%.verdict}.log"
    echo ...
    tail -150 "${verdict%.verdict}.log"
done
[ "$(ls "$out"/*.verdict | wc -l)" -eq "$(wc -l < "$out/rows")" ] || { echo "run.sh: a row gave no verdict"; exit 1; }
echo "$failed of $(wc -l < "$out/rows") rows failed"
[ "$failed" = 0 ]
