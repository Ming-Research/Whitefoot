#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
sudo apt-get install -y -q gdb > /dev/null 2>&1 || (sudo apt-get update -q > /dev/null && sudo apt-get install -y -q gdb > /dev/null)
bin=$PWD/.lake/build/bin/reader
for c in $(cat ../.github/tmp-w2435.txt); do timeout 400 /usr/bin/time -f 'peak %M KB, wall %e s' "$bin" "$c" 2>&1 | cut -c1-600; done
c=ent6-pos-field-image-front-shift
"$bin" "$c" > /tmp/out.txt 2>&1 & pid=$!
SECONDS=0
for i in $(seq 1 45); do
  while [ $SECONDS -lt $((i * 4)) ] && kill -0 $pid 2>/dev/null; do sleep 0.5; done
  kill -0 $pid 2>/dev/null || break
  echo "-- at $SECONDS s, after: $(tail -n 1 /tmp/out.txt | cut -c1-60)"
  sudo gdb -p $pid -batch -ex 'set print frame-arguments none' -ex 'thread apply all bt 300' 2>/dev/null |
    grep '^#' | sed -E 's/^#[0-9]+ +(0x[0-9a-f]+ in )?//; s/ \(.*//; s/lp_whitefoot_x2dproof_//; s/Whitefoot_//g; s/Kernel_//g' | uniq -c |
    grep -v 'futex\|clone3\|start_thread\|pthread_cond\|epoll\|task_manager\|lean_apply\|List_' | cut -c1-150 | head -n 24
done
cat /tmp/out.txt | cut -c1-400
exit 0
