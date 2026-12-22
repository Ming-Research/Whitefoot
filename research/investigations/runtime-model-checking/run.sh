#!/usr/bin/env bash
# Runs inside the GenMC image: run.sh OUTPUT-DIR SECONDS CASE...
# A case is SOURCE:VARIANT:FLAGS, with commas for the spaces of FLAGS.
set -u
root=$(cd "$(dirname "$0")/../../.." && pwd)
here=$root/research/investigations/runtime-model-checking
out=$1; limit=$2; shift 2
mkdir -p "$out/good"
cp -R "$root/compiler/src/backend/." "$out/good/"
sed -i 's/^#define WF_SHARED_SPINS 256u/#define WF_SHARED_SPINS 0u/; s/^#define WF_CONTEXT_RECORD_BUCKETS 4096u/#define WF_CONTEXT_RECORD_BUCKETS 1u/' "$out/good/completion/bridge.c"
cp -R "$out/good" "$out/first-claim"
(cd "$out/first-claim" && patch -p4 < "$here/first-claim.patch") || exit 1
change() { # VARIANT FILE FROM TO: one changed line, which must be there once
    cp -R "$out/good" "$out/$1"
    [ "$(grep -cF -- "$3" "$out/$1/$2")" = 1 ] || { echo "no single line for $1"; exit 1; }
    FROM=$3 TO=$4 perl -0pi -e 's/\Q$ENV{FROM}\E/$ENV{TO}/' "$out/$1/$2"
}
change map-relaxed-unlock concurrent_map.c \
    'static inline void unlock(cell *c, uint64_t key) { atomic_store_explicit(&c->key, key, memory_order_release); }' \
    'static inline void unlock(cell *c, uint64_t key) { atomic_store_explicit(&c->key, key, memory_order_relaxed); }'
change shared-relaxed-unlock completion/bridge.c \
    'atomic_flag_clear_explicit(flag, memory_order_release);' 'atomic_flag_clear_explicit(flag, memory_order_relaxed);'
change shared-lost-wake completion/bridge.c \
    'if (gate == WF_WAKE_EARLY) wf_context_ready(context);' ''
change map-hold-unseen concurrent_map.c \
    'while (atomic_load_explicit(&map->users[i].active, memory_order_seq_cst) != 0)' 'while (0)'
change map-move-unseen concurrent_map.c \
    'if (atomic_load_explicit(&t->next, memory_order_seq_cst) == NULL)' 'if (1)'
change map-reader-unseen concurrent_map.c \
    'while (atomic_load_explicit(&c->value, memory_order_seq_cst) >> READER_SHIFT)' 'while (0)'
change map-reader-late concurrent_map.c \
    'if (atomic_load_explicit(&c->key, memory_order_seq_cst) != k) {' 'if (0) {'
change shared-lent-twice completion/bridge.c \
    'if (granted == NULL || atomic_load_explicit(&shared->borrowed, memory_order_relaxed) != 0u' 'if (granted == NULL'
change shared-turn-lost completion/bridge.c \
    'if (candidate->shared_turn == shared || candidate->shared_holds != 0u' 'if (candidate->shared_holds != 0u'
export MODEL=${MODEL---rc11}
export ESTIMATE=${ESTIMATE---disable-estimation}
one() {
    IFS=: read -r source variant flags <<< "$1"
    name=$(tr -c 'A-Za-z0-9\n' _ <<< "$1")
    live='--disable-spin-assume --disable-loop-jump-threading'
    [ "$source" = shared ] && live='--check-liveness --disable-function-inliner'
    [ "${flags/REAL_LOCK/}" != "$flags" ] && live=
    [ "${flags/LIVE/}" != "$flags" ] && live='--check-liveness --disable-loop-jump-threading'
    begin=$(date +%s)
    # GenMC's own compile flags, then only what main reaches: its passes do
    # not finish on the whole of bridge.c in minutes.
    clang-19 -fno-discard-value-names -Xclang -disable-O0-optnone -g -D_GNU_SOURCE \
        -I/usr/local/include/genmc/runtime -I"$out/$variant" ${flags//,/ } -fno-builtin -w \
        -S -emit-llvm -o "$out/$name.raw.ll" "$here/$source.c" > "$out/$name.log" 2>&1 &&
    opt-19 -S -passes=internalize,globaldce -internalize-public-api-list=main \
        "$out/$name.raw.ll" -o "$out/$name.ll" >> "$out/$name.log" 2>&1 &&
    timeout "$limit" genmc $MODEL $live $ESTIMATE --disable-load-annotation \
        "$out/$name.ll" >> "$out/$name.log" 2>&1
    echo "exit $? in $(( $(date +%s) - begin )) s" >> "$out/$name.log"
}
export -f one; export out limit here
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
for f in "$out"/*.log; do
    echo "===== $(basename "$f")"
    lines=$(wc -l < "$f")
    if [ "$lines" -gt 110 ]; then head -30 "$f"; echo ...; tail -75 "$f"; else cat "$f"; fi
done
