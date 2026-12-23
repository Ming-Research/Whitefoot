#!/bin/sh
# Compiles each program here at several array lengths and prints the size of
# its LLVM IR, clang's time and the whole-value aggregate operations in it.
# usage: probe.sh <whitefootc> <clang> <scratch directory> <lengths> [programs]
# prototype.patch is the trial change the workflow builds a second compiler from.
wf=$1; clang=$2; out=$3; lengths=$4; d=$(dirname "$0"); mkdir -p "$out"
shift 4
[ $# -gt 0 ] || set -- "$d"/*.wf
for f in "$@"; do
  name=$(basename "$f" .wf)
  for n in $lengths; do
    p="$out/$name-$n"
    sed "s/@N@/$n/g" "$f" > "$p.wf"
    if ! timeout 60 "$wf" --emit-llvm -o "$p.ll" "$p.wf" > "$p.log" 2>&1; then echo "== $name $n REFUSED"; head -c 1200 "$p.log"; break; fi
    start=$(date +%s.%N)
    timeout 90 "$clang" -x ir -O2 -c -o "$p.o" "$p.ll" > "$p.clang" 2>&1; s=$?
    echo "== $name $n: $(wc -l < "$p.ll") IR lines, clang exit $s, $(echo "$(date +%s.%N) - $start" | bc) s"
    whole=$(awk '/= load %wf|= load \[|store %wf|store \[[0-9]+ x [^]]*\] |insertvalue %wf|extractvalue %wf/' "$p.ll" | wc -l)
    echo "whole-value lines: $whole"
    [ $s = 0 ] || break
    if timeout 120 "$wf" -o "$p.bin" "$p.wf" > "$p.log" 2>&1; then "$p.bin"; echo "run exit $?"; else echo "build failed"; head -c 1200 "$p.log"; fi
  done
done
