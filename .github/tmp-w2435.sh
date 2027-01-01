#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/syntax; chmod +x "$bin"
cases=../tests/conformance/cases
of() { if [ -d "$cases/$1" ]; then echo "$cases/$1"; else echo "$cases/$1.wf"; fi; }
one() { # limit mode path label
  local out s; ulimit -v 6000000
  out=$(timeout "$1" /usr/bin/time -f 'wall %e s, peak %M KB' "$bin" "$2" "$3" 2>&1); s=$?
  printf '== %s %s exit %s\n%s\n' "$2" "$4" "$s" "$(tail -c "${5:-1500}" <<<"$out")"
}
export -f one of; export bin cases
case $1 in
  join481) ulimit -v 14000000; timeout 2400 "$bin" join "$(of ent5-pos-header-real-boundary)" 2>&1 | cut -c1-900 | tail -n 600; echo "exit ${PIPESTATUS[0]}" ;;
  control)
    for i in ent6-pos-field-image-front-shift range2-pos-helper-append-frame par2-pos-indexed-measures state4-pos-a-member-of-a-conjunction-is-kept-over-a-join ent6-pos-join-shape-independence ent5-pos-value-if-literal-carrier; do echo "900 both $(of $i) $i 9000"; done | xargs -P 3 -L 1 bash -c 'one "$@"' _ ;;
  types)
    for i in par1-pos-two-calls-write-two-bindings ent6-pos-field-image-front-shift ent5-pos-header-real-boundary range2-pos-helper-append-frame run-sysfile-multichunk x-crc32-standard-vector-run; do echo "900 types $(of $i) $i 12000"; done | xargs -P 1 -L 1 bash -c 'one "$@"' _ ;;
  rest*)
    awk -v n="${1#rest}" 'NR % 4 == n' ../tests/w2435/noentry.txt | while read -r i id kind rule; do echo "100 judge $(of "$id") $i/$id/$kind/$rule"; done | xargs -P 3 -L 1 bash -c 'one "$@"' _ ;;
esac
exit 0
