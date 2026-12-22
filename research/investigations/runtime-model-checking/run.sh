#!/usr/bin/env bash
# Runs inside the GenMC image: run.sh OUTPUT-DIR SECONDS CASE...
# A case is SOURCE:VARIANT:FLAGS, with commas for the spaces of FLAGS.
set -u
root=$(cd "$(dirname "$0")/../../.." && pwd)
here=$root/research/investigations/runtime-model-checking
out=$1; limit=$2; shift 2
mkdir -p "$out/good"
cp -R "$root/compiler/src/backend/." "$out/good/"
sed -i 's/^#define WF_SHARED_SPINS 256u/#define WF_SHARED_SPINS 0u/' "$out/good/completion/bridge.c"
cp -R "$out/good" "$out/first-claim"
(cd "$out/first-claim" && patch -p4 < "$here/first-claim.patch") || exit 1
one() {
    IFS=: read -r source variant flags <<< "$1"
    name=$(tr -c 'A-Za-z0-9\n' _ <<< "$1")
    live=; [ "$source" = shared ] && live=--check-liveness
    begin=$(date +%s)
    timeout "$limit" genmc --rc11 $live --disable-estimation --disable-load-annotation -- -D_GNU_SOURCE \
        -I"$out/$variant" ${flags//,/ } "$here/$source.c" > "$out/$name.log" 2>&1
    echo "exit $? in $(( $(date +%s) - begin )) s" >> "$out/$name.log"
}
export -f one; export out limit here
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'one {}'
for f in "$out"/*.log; do
    echo "===== $(basename "$f")"
    lines=$(wc -l < "$f")
    if [ "$lines" -gt 130 ]; then head -60 "$f"; echo ...; tail -60 "$f"; else cat "$f"; fi
done
