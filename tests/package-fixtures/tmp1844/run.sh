#!/bin/sh
# run.sh PROGRAM: one line, the result for each compiler and mode
f=$1; n=$(basename "$f" .wf); o="$RUNNER_TEMP/out/$n"; mkdir -p "$o"; line=""
for w in new old; do
  for m in plain par asan parasan; do
    case $m in plain) a="";; par) a="--par";; asan) a="--sanitize address";; parasan) a="--par --sanitize address";; esac
    [ $w = old ] && [ $m = par ] && continue
    if timeout 200 "$RUNNER_TEMP/$w" $a -o "$o/$w.$m" "$f" > "$o/$w.$m.log" 2>&1; then
      timeout 60 "$o/$w.$m" > "$o/$w.$m.run" 2>&1; s=$?
      grep -q AddressSanitizer "$o/$w.$m.run" && s="$s:$(grep -o 'AddressSanitizer: [a-z-]*' "$o/$w.$m.run" | head -1 | cut -d' ' -f2)"
      line="$line $w.$m=$s"
    elif grep -q "\[[A-Z0-9]*-[0-9]*\]" "$o/$w.$m.log"; then line="$line $w.$m=REFUSED"; break
    else line="$line $w.$m=STOPPED"; fi
  done
done
echo "$n$line"
