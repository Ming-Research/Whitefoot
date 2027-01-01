import Fixtures.ProgramReader

namespace ProgramReader.ContractBoundaries
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def verdict (p : SourceProgram) := ((R p).readable p, checksPass (R p) p)

-- [FN-4, REL-6] The actual must admit every argument the formal admits.
-- The binding itself owes the check even if the body never invokes run.
def application (bound : String) (formal : String := "") (body : String := "x") := bundle ("fn act(x: u64) -> result: u64 pure" ++ bound ++ " {
  return x;
}

fn apply<fn run(n: u64) -> result: u64 pure" ++ formal ++ ">(x: u64) -> result: u64 pure {
  return " ++ body ++ ";
}

fn main() -> result: unit pure {
  let y = apply::<fn act>(x: 1_u64);
  return unit;
}
")

#guard verdict (application "") == (true, true)
def stronger := application " contract {
  requires x < 4_u64;
}"
#guard (R stronger).readable stronger
#guard !checksPass (R stronger) stronger

def limited (limit : String) := application " contract {
  requires x < 4_u64;
}" (" contract {
  requires n < " ++ limit ++ "_u64;
}")
#guard verdict (limited "4") == (true, true)
#guard verdict (limited "5") == (true, false)
#eval let p := application "" "" "run(n: x)"
      (verdict p, domain p, reprStr ((outerOf (builtOf (inputs p none 64) p)).unread.map (·.form)))

-- [TYPE-6] A local name stays live in nested blocks, but ends with its block.
def scopes (first second : String) := bundle ("fn main(a: u64) -> result: unit pure {
" ++ first ++ "  if a < 3_u64 {
    invariant low: a <= a;
    return unit;
  } else {
" ++ second ++ "    return unit;
  }
}
")

#guard verdict (scopes "" "    invariant low: a <= a;\n") == (true, true)
#guard verdict (scopes "  invariant low: a <= a;\n" "") == (true, false)

-- [REL-6] A caller must restore the enclosing invariant after a field write.
def field (value : String) := bundle ("struct Meter {
  inner: u8;
  invariant small(m): m.inner <= 9_u8;
}

fn raise(p: &u8) -> result: unit writes(p) contract {
  ensures p^ == " ++ value ++ "_u8;
} {
  set p^ = " ++ value ++ "_u8;
  return unit;
}

fn via(m: &Meter) -> result: unit writes(m.inner) {
  raise(p: &m^.inner);
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
")

#guard verdict (field "9") == (true, true)
#guard verdict (field "10") == (true, false)

end ProgramReader.ContractBoundaries
