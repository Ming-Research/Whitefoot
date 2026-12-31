#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=$RUNNER_TEMP/bin/syntax; chmod +x "$bin"
cases=../tests/conformance/cases
of() { if [ -d "$cases/$1" ]; then echo "$cases/$1"; else echo "$cases/$1.wf"; fi; }
one() { # limit mode path label
  local out s; ulimit -v 6000000
  out=$(timeout "$1" /usr/bin/time -f 'wall %e s, peak %M KB' "$bin" "$2" "$3" 2>&1); s=$?
  printf '== %s %s exit %s\n%s\n' "$2" "$4" "$s" "$(tail -c "${5:-900}" <<<"$out")"
}
export -f one of; export bin cases
case $1 in
  eager481 | lazy481) timeout 2400 "$bin" "${1%481}" "$(of ent5-pos-header-real-boundary)"; echo "exit $?" ;;
  eager498 | lazy498) timeout 2400 "$bin" "${1%498}" "$(of ent6-pos-field-image-front-shift)"; echo "exit $?" ;;
  reported)
    { for f in ../tests/w2435/*.wf; do echo "600 judge $f $(basename "$f") 6000"; done
      for i in par1-pos-two-calls-write-two-bindings par2-pos-indexed-measures par2-pos-indexed-temporary par2-pos-affine-element-measure-read; do echo "600 compare $(of $i) $i 6000"; done
    } | xargs -P 2 -L 1 bash -c 'one "$@"' _ ;;
  sweep*)
    awk -v n="${1#sweep}" 'NR % 10 == n' ../tests/w2435/order.txt | while read -r i id kind rule; do echo "100 judge $(of "$id") $i/$id/$kind/$rule"; done | xargs -P 3 -L 1 bash -c 'one "$@"' _ ;;
esac
exit 0
