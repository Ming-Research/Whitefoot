# run.sh COMPILER RUNS PROGRAM...
wf=$1; runs=$2; shift 2
ulimit -c 0
for p in "$@"; do
  echo "== $p"
  rm -f x.*
  "$wf" --format $p.wf > x.log 2>&1 || head -20 x.log
  "$wf" $p.wf -o x.seq > x.log 2>&1 || { echo "seq compile failed"; head -30 x.log; continue; }
  ./x.seq; echo "seq exit $?"
  "$wf" --par --par-ledger $p.wf -o x.par > x.log 2>&1 || { echo "par compile failed"; head -30 x.log; continue; }
  grep "^PAR" x.log | grep -v "^PAR-1" | grep -v frontier | cut -c1-520
  for w in 1 4; do
    bad=0; last=0
    for k in $(seq 1 $runs); do WF_WORKERS=$w timeout 60 ./x.par; s=$?; [ $s -eq 0 ] || { bad=$((bad+1)); last=$s; }; done
    echo "RESULT $p workers=$w wrong=$bad of $runs last=$last"
  done
  if [ "$TSAN" = 1 ]; then
    "$wf" --par --sanitize thread $p.wf -o x.tsan > x.log 2>&1 || { echo "tsan compile failed"; head x.log; continue; }
    WF_WORKERS=4 timeout 300 ./x.tsan > x.log 2>&1; echo "RESULT $p tsan exit $? races=$(grep -c 'WARNING: ThreadSanitizer: data race' x.log)"
    grep -A3 "WARNING: Thread\|Previous" x.log | grep "#0\|#1\|  Read\|  Write\|Previous" | cut -c1-120 | sort | uniq -c | sort -rn | head -12
  fi
done
exit 0
