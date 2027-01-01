import Fixtures.ProgramReaderDefs

namespace Testing2173
open Kernel Kernel.ReadProgram ProgramReader Kernel.ReadProgram.Fixtures
/- Raw function arguments [FN-4]. -/
def raw (formal actual : String) := bundle ("fn act(x: u64) -> result: u64 pure" ++ actual ++ " {\n  return x;\n}\n\nfn apply<fn run(x: u64) -> result: u64 pure" ++ formal ++ ">(x: u64) -> result: u64 pure {\n  return " ++ "run(x: x);\n}\n\nfn main() -> result: unit pure {\n  let y = apply::<fn act>(x: 9_u64);\n  return unit;\n}\n")
def need := " contract {\n  requires x < 4_u64;\n}"
def give (n : String) := " contract {\n  ensures result <= " ++ n ++ "_u64;\n}"

/- Members of an interface with header parameters. -/
def generic (pre actual : String) := bundle ("interface Key<K> {\n  fn code(k: K, m: u64) -> result: u64 pure" ++ pre ++ ";\n}\n\nfn act(k: u8, m: u64) -> result: u64 pure" ++ actual ++ " {\n  return m;\n}\n\nbinding Small : Key<u8> {\n  code = act;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

def meter (b : String) := bundle ("struct Meter {\n  inner: u8;\n  invariant small(m): m.inner <= 9_u8;\n}\n\nfn main() -> result: unit pure {\n" ++ b ++ "  return unit;\n}\n")
def meterFn (f : String) := bundle ("struct Meter {\n  inner: u8;\n  invariant small(m): m.inner <= 9_u8;\n}\n\n" ++ f ++ "\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")
def invs (b : String) := bundle ("fn main(a: u64) -> result: unit pure contract {\n  requires a <= 9_u64;\n} {\n" ++ b ++ "  return unit;\n}\n")

def verdicts : List (String × SourceProgram) := [
  ("raw plain ok", raw "" ""),
  ("raw requires more: NO", raw "" need),
  ("raw promised bound absent: NO", raw (give "4") ""),
  ("raw weaker ensures: NO", raw " contract {\n  requires x <= 3_u64;\n  ensures result <= 2_u64;\n}" " contract {\n  ensures result == x;\n}"),
  ("generic iface ok", generic "" ""),
  ("generic iface requires more: NO", generic "" " contract {\n  requires m < 4_u64;\n}"),
  ("generic iface promise: NO", generic " contract {\n  ensures result <= 4_u64;\n}" ""),
  ("generic iface equal ok", generic " contract {\n  requires m < 4_u64;\n}" " contract {\n  requires m < 4_u64;\n}"),
  ("meter ok", meter "  let m = Meter(inner: 9_u8);\n"),
  ("meter bad: NO", meter "  let m = Meter(inner: 10_u8);\n"),
  ("meter set bad: NO", meter "  let m = Meter(inner: 9_u8);\n  set m.inner = 10_u8;\n"),
  ("meter fn bad: NO", meterFn "fn make(x: u8) -> result: Meter pure {\n  return Meter(inner: x);\n}"),
  ("meter ref set: NO", meterFn "fn raise(m: &Meter) -> result: unit writes(m.inner) {\n  set m^.inner = 200_u8;\n  return unit;\n}"),
  ("meter ref inner: NO", meterFn "fn raise(p: &u8) -> result: unit writes(p) {\n  set p^ = 200_u8;\n  return unit;\n}\n\nfn via(m: &Meter) -> result: unit writes(m.inner) {\n  raise(p: &m^.inner);\n  return unit;\n}"),
  ("uncalled div zero: NO", meterFn "fn half(x: u64) -> result: u64 pure {\n  return 8_u64 / x;\n}"),
  ("inv names apart ok", invs "  invariant low: a <= 9_u64;\n  invariant wide: a <= 12_u64;\n"),
  ("inv dup sibling: NO", invs "  invariant low: a <= 9_u64;\n  invariant low: a <= 12_u64;\n"),
  ("inv nested shadow: NO", invs "  invariant low: a <= 9_u64;\n  if a < 3_u64 {\n    invariant low: a <= 12_u64;\n    return unit;\n  }\n"),
  ("inv branches ok", invs "  if a < 3_u64 {\n    invariant low: a <= 12_u64;\n    return unit;\n  } else {\n    invariant low: a <= 13_u64;\n  }\n"),
  ("inv in loop shadows header: NO", invs "  for (\n    i in 0_u64..1_u64,\n    invariant low: i <= 1_u64\n  ) {\n    invariant low: a <= 9_u64;\n  }\n"),
  ("inv false: NO", invs "  invariant low: a <= 8_u64;\n")]

def answers (start : Nat) := ((verdicts.drop start).take 7).map fun (n,p) =>
  (n, (R p).readable p, checksPass (R p) p)

end Testing2173
