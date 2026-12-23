#!/bin/sh
# Compiles each program here at several array lengths and prints the size of
# its LLVM IR, the whole-value aggregate operations in it and clang's time.
# usage: probe.sh <whitefootc> <clang> <scratch directory>
wf=$1; clang=$2; out=$3; d=$(dirname "$0")
for f in "$d"/*.wf; do
  name=$(basename "$f" .wf)
  for n in 64 1024 4096; do
    p="$out/$name-$n"
    sed "s/@N@/$n/g" "$f" > "$p.wf"
    if ! timeout 60 "$wf" --emit-llvm -o "$p.ll" "$p.wf" > "$p.log" 2>&1; then echo "== $name $n REFUSED"; head -c 2000 "$p.log"; break; fi
    for level in -O0 -O2; do
      start=$(date +%s.%N)
      timeout 60 "$clang" -x ir $level -c -ftime-report -o "$p.o" "$p.ll" > "$p$level.time" 2>&1; s=$?
      echo "== $name $n $level: $(wc -l < "$p.ll") IR lines, clang exit $s, $(echo "$(date +%s.%N) - $start" | bc) s"
      if [ $n = 4096 ]; then grep -A10 'Pass execution timing report' "$p$level.time" | head -11; fi
      [ $s = 0 ] || break
    done
    if [ $n = 4096 ]; then
      # each whole-value operation on an aggregate, with its function
      awk '/^define/ {fn=$0; sub(/\(.*/, "", fn)} /= load %wf|= load \[|= load \{ i|store %wf|store \[[0-9]+ x [^]]*\] %|insertvalue %wf|extractvalue %wf/ {print NR": "fn" |"$0}' "$p.ll" | cut -c1-220 | head -30
      # size of the module after the middle end
      start=$(date +%s.%N)
      timeout 30 "$clang" -x ir -O2 -S -emit-llvm -o "$p.opt.ll" "$p.ll" > /dev/null 2>&1
      echo "-- middle end alone: exit $?, $(echo "$(date +%s.%N) - $start" | bc) s, $(wc -l < "$p.opt.ll" 2>/dev/null) lines"
      timeout 60 "$clang" -x ir -O2 -c -mllvm -print-after-all -o "$p.o" "$p.ll" 2>&1 | awk '/IR Dump After/ {if (pass != "") print count, pass; pass=$0; count=0; next} {count++} END {print count, pass, "(last)"}' | awk '$1 > 4000' | head -4
      echo "-- built program:"; timeout 120 "$wf" -o "$p.bin" "$p.wf" > "$p.log" 2>&1; echo "build exit $?"; [ -x "$p.bin" ] && { "$p.bin"; echo "run exit $?"; }
    fi
  done
done
