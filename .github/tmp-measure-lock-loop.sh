#!/usr/bin/env bash
# Temporary (item 1606): loops the reservation tests that failed on hosted
# runners (O5306, O5345) under CPU load with the guard given as $1 (`fixed` or
# `before`, the guard of a87fa6c5323a) and prints one count line per loop.
# Removed before the full check.
set -u
if [ "$1" = before ]; then
  git show a87fa6c5323a:ci/measure-lock.py > ci/measure-lock.py
fi
git diff --shortstat -- ci/measure-lock.py
uname -r
for i in 1 2 3 4; do python3 -c 'while True: pass' & done
loop() {
  end=$((SECONDS + 450)); n=0; fail=0
  while [ $SECONDS -lt $end ]; do
    n=$((n+1))
    python3 -B .github/test-measure-lock.py \
      ReservationTests.test_interrupted_retirement_preserves_successor \
      ReservationTests.test_killed_guard_and_nested_checks \
      ReservationTests.test_completed_work_keeps_status_during_release_contention \
      ReservationTests.test_release_failures_report_the_operation_and_keep_payload_status \
      > "$RUNNER_TEMP/out.$2.$n" 2>&1 || fail=$((fail+1))
  done
  echo "RESULT guard=$1 shard=$3 loop=$2 iterations=$n failures=$fail"
}
loop "$1" a "$2" & loop "$1" b "$2" &
wait $(jobs -p | tail -2) || true
kill $(jobs -p) 2>/dev/null || true
echo "failed tests:"
cat "$RUNNER_TEMP"/out.* | grep -E '^(FAIL|ERROR):' | sort | uniq -c
for f in $(grep -lE '^(FAIL|ERROR):' "$RUNNER_TEMP"/out.* | head -1); do echo "=== $f"; grep -E '^(FAIL|ERROR|AssertionError|Refusal|measure-lock: (retained|release))' "$f" | cut -c1-400; done
