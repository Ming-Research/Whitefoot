#!/bin/sh
# Compiles each program here at several array lengths and prints the size of
# its LLVM IR, the whole-value aggregate operations in it and clang's time.
# usage: probe.sh <whitefootc> <clang> <scratch directory>
wf=$1; clang=$2; out=$3; d=$(dirname "$0")
whole='(= load (%|\[|\{ *i)|store (%|\[)[^,]* %|insertvalue|extractvalue|= phi (%|\[)|ret %|= select i1 [^,]*, (%|\[))'
for f in "$d"/*.wf; do
  name=$(basename "$f" .wf)
  for n in 64 1024 4096 16384; do
    p="$out/$name-$n"
    sed "s/@N@/$n/g" "$f" > "$p.wf"
    if ! timeout 60 "$wf" --emit-llvm -o "$p.ll" "$p.wf" > "$p.log" 2>&1; then echo "== $name $n REFUSED"; head -c 2000 "$p.log"; break; fi
    for level in -O0 -O2; do
      start=$(date +%s.%N)
      timeout 60 "$clang" -x ir $level -c -ftime-report -o "$p.o" "$p.ll" > "$p$level.time" 2>&1; s=$?
      echo "== $name $n $level: $(wc -l < "$p.ll") IR lines, clang exit $s, $(echo "$(date +%s.%N) - $start" | bc) s"
      if [ $n = 4096 ]; then grep -B3 -A14 'execution timing report' "$p$level.time" | head -70; fi
      [ $s = 0 ] || break
    done
    if [ $n = 4096 ]; then
      grep -E "$whole" "$p.ll" | cut -c1-200 | sort | head -30
      # where the time goes when clang does not finish: passes started before the limit
      start=$(date +%s.%N)
      timeout 30 "$clang" -x ir -O2 -S -emit-llvm -o "$p.opt.ll" "$p.ll" > /dev/null 2>&1
      echo "-- middle end alone: exit $?, $(echo "$(date +%s.%N) - $start" | bc) s, $(wc -l < "$p.opt.ll" 2>/dev/null) lines"
      timeout 60 "$clang" -x ir -O2 -c -mllvm -print-after-all -o "$p.o" "$p.ll" 2>&1 | awk '/IR Dump After/ {if (pass != "") print count, pass; pass=$0; count=0; next} {count++} END {print count, pass, "(last)"}' | awk '$1 > 2000' | head -20
      echo "-- built program:"; timeout 120 "$wf" -o "$p.bin" "$p.wf" > "$p.log" 2>&1; echo "build exit $?"; [ -x "$p.bin" ] && { "$p.bin"; echo "run exit $?"; }
    fi
  done
done
