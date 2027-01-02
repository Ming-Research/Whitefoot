#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$PWD/.lake/build/bin/reader
one() { # one case in its own process, 100 s and 6 GB
  local out s; ulimit -v 6000000
  out=$(timeout 100 /usr/bin/time -f 'peak %M KB, wall %e s' "$bin" "$1" 2>&1); s=$?
  if ! grep -q '^RESULT' <<<"$out"; then out="$out"$'\n'"RESULT"$'\t'"$1"$'\t'"NO RESULT, exit $s"; fi
  printf '%s\n' "$(tail -c 3500 <<<"$out")"
}
export -f one; export bin
xargs -P 3 -I{} bash -c 'one "$@"' _ {} < ../.github/tmp-w2435.txt
exit 0
