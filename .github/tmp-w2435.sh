#!/usr/bin/env bash
# Temporary (work W2435). Never merged.
ulimit -s unlimited || ulimit -s 1000000 || true
bin=.lake/build/bin/syntax
cases=../tests/conformance/cases
of() { if [ -d "$cases/$1" ]; then echo "$cases/$1"; else echo "$cases/$1.wf"; fi; }
one() { # limit mode path
  local out; out=$(timeout "$1" /usr/bin/time -f 'wall %e s, peak %M KB' "$bin" "$2" "$3" 2>&1); local s=$?
  printf '== %s %s exit %s\n%s\n' "$2" "$(basename "$3")" "$s" "$(tail -c 6000 <<<"$out")"
}
export -f one of; export bin cases
case $1 in
  eager481 | lazy481) timeout 2000 "$bin" "${1%481}" "$(of ent5-pos-header-real-boundary)"; echo "exit $?" ;;
  eager498 | lazy498) timeout 2000 "$bin" "${1%498}" "$(of ent6-pos-field-image-front-shift)"; echo "exit $?" ;;
  sample)
    { for f in ../tests/w2435/*.wf; do echo "300 judge $f"; done
      for i in par1-pos-two-calls-write-two-bindings par2-pos-indexed-measures par2-pos-indexed-temporary par2-pos-affine-element-measure-read; do echo "300 compare $(of $i)"; done
      while read -r i; do echo "150 judge $(of "$i")"; done < ../tests/w2435/sample.txt
    } | xargs -P 3 -L 1 bash -c 'one "$@"' _ ;;
esac
exit 0
