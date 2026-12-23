#!/usr/bin/env bash
# Temporary (#1820): slow.sh MODULE: main's file and this commit's, each
# compiled three times in turn on this host, then this one's slow steps.
f=${1//.//}
git show "origin/main:proof/$f.lean" > "/tmp/$1.main.lean"
cp "$f.lean" "/tmp/$1.new.lean"
cmp -s "/tmp/$1.main.lean" "/tmp/$1.new.lean" && echo "$1 is main's"
run() { /usr/bin/time -o "/tmp/$1.t" -f '%e' lean "/tmp/$1.$2.lean" -o "/tmp/$1.$2.olean" --setup ".lake/build/ir/$f.setup.json" > "/tmp/$1.$2.out" 2>&1; echo "TIME $1 $2 exit $? $(tail -1 "/tmp/$1.t") s"; }
sides="main new"; cmp -s "/tmp/$1.main.lean" "/tmp/$1.new.lean" && sides=main
for i in 1 2 3; do for s in $sides; do run "$1" $s; done; done
grep -m5 'error' "/tmp/$1.new.out"
for s in $sides; do
  lean "/tmp/$1.$s.lean" -o "/tmp/$1.p.olean" --setup ".lake/build/ir/$f.setup.json" -Dprofiler=true -Dprofiler.threshold=400 > "/tmp/$1.prof" 2>&1
  echo "== $1 $s"; sed '/cumulative profiling/,$d' "/tmp/$1.prof" | grep -E ' took ' | cut -c1-220 | sort -u | head -50
  [ "$s" = new ] || continue
  lean "/tmp/$1.$s.lean" -o "/tmp/$1.p.olean" --setup ".lake/build/ir/$f.setup.json" -Dtrace.profiler=true -Dtrace.profiler.threshold=1000 > "/tmp/$1.trace" 2>&1
  grep -E '^/tmp|\[(Kernel|Elab\.(command|step|definition\.value|async|block))\]|^ {0,14}\[' "/tmp/$1.trace" | cut -c1-200 | head -150
done
