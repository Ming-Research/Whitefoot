#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/reader; chmod +x "$bin"
one() { # one case or program in its own process, 100 s and 6 GB
  local out s; ulimit -v 6000000
  out=$(timeout 100 /usr/bin/time -f 'peak %M KB, wall %e s' "$bin" "$1" 2>&1); s=$?
  if ! grep -q '^RESULT' <<<"$out"; then out="$out"$'\n'"RESULT"$'\t'"$1"$'\t'"NO RESULT, exit $s"; fi
  printf '%s\n' "$(tail -c 3500 <<<"$out")"
}
export -f one; export bin
if [ "$1" = programs ]; then
  for f in ../tests/w2435/*.wf; do echo "$f"; done | xargs -P 3 -I{} bash -c 'one "$@"' _ {}
else
  awk -v n="$1" '(NR - 1) % 20 == n' ../tests/w2435/order.txt | xargs -P 3 -I{} bash -c 'one "$@"' _ {}
fi
exit 0
