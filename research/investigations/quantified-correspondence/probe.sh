#!/bin/sh
# Item #1819: interface/implementation header variants under MOD-7.
# usage: sh probe.sh WHITEFOOTC
# Prints one line per variant: name, the verdict MOD-7 asks for, and what the
# compiler said. It exists for the plan's research and goes once the
# conformance cases of #1819 hold these variants.
set -u
cc=$1
work=$(mktemp -d)

# probe NAME WANT INTERFACE_HEADER DEFINITION_HEADER BODY [EXTRA_TYPES]
probe() {
    dir=$work/$1
    mkdir -p "$dir/data"
    printf 'pkg::data: [];\n' >"$dir/modules.wfg"
    printf '%spublic %s doc "Probes.";\n' "${6:-}" "$3" >"$dir/data/module.wfm"
    printf '%s {\n%s\n}\n' "$4" "$5" >"$dir/data/f.wf"
    out=$("$cc" --graph "$dir/modules.wfg" --check-modules 2>&1)
    code=$?
    printf '== %s want=%s exit=%s\n' "$1" "$2" "$code"
    [ "$code" = 0 ] || printf '%s\n' "$out" | head -8
}

u='-> r: unit pure'
ret='  return unit;'
bytes() { printf 'fn f(n: &[u8], m: u64) %s contract {\n  %s\n}' "$u" "$1"; }
zero='requires forall p(k in 0_u64..n^.len): n^[k] == 0_u8;'

h=$(bytes "$zero")
probe requires-copied accept "$h" "$h" "$ret"
val() { printf 'fn f(n: &[u8], m: u64) -> r: u64 pure contract {\n  %s\n}' "$1"; }
h=$(val "$zero
  ensures forall q(k in 0_u64..n^.len): n^[k] == 0_u8;")
probe ensures-copied accept "$h" "$h" '  return m;'
probe ensures-renamed accept "$h" "$(val 'requires forall p(a in 0_u64..n^.len): n^[a] == 0_u8;
  ensures forall q(b in 0_u64..n^.len): n^[b] == 0_u8;')" '  return m;'
routed() { printf 'fn f(n: &[u8]) -> r: Option<u64> pure contract {\n  %s\n}' "$1"; }
some='  return Some<u64>(value: 0_u64);'
h=$(routed 'ensures when Some(value: v): forall q(k in 0_u64..v): k < v;')
probe route-range-copied accept "$h" "$h" "$some"
probe route-range-renamed accept "$h" "$(routed 'ensures when Some(value: w): forall q(j in 0_u64..w): j < w;')" "$some"
h=$(bytes 'requires forall p(i in 0_u64..n^.len, j in 0_u64..i): n^[j] <= n^[i];')
probe dependent-binders-renamed accept "$h" "$(bytes 'requires forall p(a in 0_u64..n^.len, b in 0_u64..a): n^[b] <= n^[a];')" "$ret"
h=$(bytes 'requires forall p(i in 0_u64..n^.len, j in 0_u64..n^.len) when i < j: n^[i] <= n^[j];')
probe two-binders-copied accept "$h" "$h" "$ret"
probe two-binders-renamed accept "$h" "$(bytes 'requires forall p(a in 0_u64..n^.len, b in 0_u64..n^.len) when a < b: n^[a] <= n^[b];')" "$ret"
probe two-binders-swapped-use reject "$h" "$(bytes 'requires forall p(i in 0_u64..n^.len, j in 0_u64..n^.len) when i < j: n^[j] <= n^[i];')" "$ret"
probe range-differs reject "$(bytes "$zero")" "$(bytes 'requires forall p(k in 1_u64..n^.len): n^[k] == 0_u8;')" "$ret"
probe relation-differs reject "$(bytes "$zero")" "$(bytes 'requires forall p(k in 0_u64..n^.len): n^[k] <= 0_u8;')" "$ret"
probe clause-name-renamed reject-today "$(bytes "$zero")" "$(bytes 'requires forall other(k in 0_u64..n^.len): n^[k] == 0_u8;')" "$ret"

opt() { printf 'fn f(x: u64) -> r: Option<u64> pure contract {\n  %s\n}' "$1"; }
pick='  if x <= 10_u64 {
    return Some<u64>(value: x);
  }
  return None<u64>();'
h=$(opt 'ensures when Some(value: v): v <= 10_u64;')
probe route-copied accept "$h" "$h" "$pick"
probe route-renamed accept "$h" "$(opt 'ensures when Some(value: w): w <= 10_u64;')" "$pick"
probe route-differs reject "$h" "$(opt 'ensures when Some(value: w): w <= 11_u64;')" "$pick"

def() { printf 'fn f(x: u64, y: u64) %s contract {\n  %s\n}' "$u" "$1"; }
probe define-atom-renamed accept "$(def 'define a = x;
  requires a < y;')" "$(def 'define b = x;
  requires b < y;')" "$ret"
probe define-compound-renamed accept "$(def 'define a = x <= y;
  define a2 = a;
  requires x < y;')" "$(def 'define b = x <= y;
  define b2 = b;
  requires x < y;')" "$ret"
h=$(bytes 'define top = n^.len;
  requires forall p(k in 0_u64..top): n^[k] == 0_u8;')
probe define-in-range-copied accept "$h" "$h" "$ret"
probe define-in-range-renamed accept "$h" "$(bytes 'define end = n^.len;
  requires forall p(k in 0_u64..end): n^[k] == 0_u8;')" "$ret"

pair='public struct Pair {
  public a: u64;
  public b: u64;
}

'
h="fn f(s: Pair) $u contract {
  define t = s;
  requires t.a < 10_u64;
}"
probe define-field-copied accept "$h" "$h" "$ret" "$pair"
probe define-field-written-in-place accept "$h" "fn f(s: Pair) $u contract {
  requires s.a < 10_u64;
}" "$ret" "$pair"

