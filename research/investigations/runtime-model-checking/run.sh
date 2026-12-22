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
one() {
    IFS=: read -r source variant flags <<< "$1"
    name=$(tr -c 'A-Za-z0-9\n' _ <<< "$1")
    live=--disable-spin-assume
    [ "$source" = shared ] && live=--check-liveness
    [ "${flags/REAL_LOCK/}" != "$flags" ] && live=
    begin=$(date +%s)
    # GenMC's own compile flags, then only what main reaches: its passes do
    # not finish on the whole of bridge.c in minutes.
    clang-19 -fno-discard-value-names -Xclang -disable-O0-optnone -g -D_GNU_SOURCE \
        -I/usr/local/include/genmc/runtime -I"$out/$variant" ${flags//,/ } -w \
        -S -emit-llvm -o "$out/$name.raw.ll" "$here/$source.c" > "$out/$name.log" 2>&1 &&
    opt-19 -S -passes=internalize,globaldce -internalize-public-api-list=main \
        "$out/$name.raw.ll" -o "$out/$name.ll" >> "$out/$name.log" 2>&1 &&
    timeout "$limit" genmc --rc11 $live --disable-estimation --disable-load-annotation \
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
