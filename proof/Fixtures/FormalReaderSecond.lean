import Fixtures.FormalReaderTesting

/-!
# More programs with function parameters, judged by every condition of acceptance

The programs of `FormalReaderTesting`, each with a fault, and programs on what a
formal of several results, a member's const parameter and an overlap site add.
-/

namespace Kernel.ReadProgram.Fixtures.FormalReader

#eval reads "constMember, refused" (other constMember "ensures r <= 5_u64;"
  "ensures r <= 7_u64;") ["bindings"]
#eval reads "twoResultsMember, refused" (other twoResultsMember "  ensures a <= 3_u64;
  ensures b <= 9_u64;"
  "  ensures a <= 9_u64;
  ensures b <= 3_u64;") ["bindings"]
#eval reads "suppliedActual, refused" (other suppliedActual "ensures w^[0_u64] == entry(w)^[0_u64];"
  "ensures w^[0_u64] == v;") ["bindings"]
#eval reads "besideAnother, refused" (other besideAnother "fn op(p: &u64) -> r: unit pure"
  "fn op(p: &u64) -> r: unit writes(p)") ["requirements"]
#eval reads "twoMembers, refused" (other twoMembers "  return x;"
  "  return y;") ["states"]
#eval reads "recursive, refused" (other recursive "op(n: n)"
  "op(n: 9_u64)") ["requirements"]

/-- A member with a type parameter and a const parameter of its interface, and two
results of different types [FN-3, FN-4]. -/
def typedMember : String := "interface Pick<T, const k: u64> {
  fn op(n: u64, v: T) -> (r: u64, kept: T) pure contract {
    ensures r <= k;
  };
}

fn act(n: u64, v: u8) -> (a: u64, b: u8) pure contract {
  ensures a <= 5_u64;
} {
  return 1_u64, v;
}

binding Five : Pick<u8, 5> {
  op = act;
}

fn apply<interface Pick<T, k>>(v: T) -> (r: u64, w: T) pure contract {
  ensures r <= k;
} {
  let (x, y) = Pick<T, k>::op(n: 1_u64, v: move v);
  return x, move y;
}

fn main() -> result: unit pure {
  let (x, y) = apply::<Five>(v: 3_u8);
  return unit;
}
"

#eval reads "typedMember" typedMember
#eval reads "typedMember, refused" (other typedMember "ensures a <= 5_u64;"
  "ensures a <= 7_u64;") ["bindings"]

/-- Two calls side by side through a formal whose contract names a constant of the
module. Both are judged by that contract. -/
def limited : String := "const LIMIT: u64 = 4_u64;

fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn act(n: u64) -> r: u64 pure contract {
  requires n <= 4_u64;
  ensures r <= 4_u64;
} {
  return n;
}

fn apply<fn op(n: u64) -> r: u64 pure contract {
  requires n <= LIMIT;
  ensures r <= LIMIT;
}>() -> result: unit pure {
  let x = op(n: 1_u64);
  let y = op(n: 2_u64);
  need(n: y);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "limited" limited
#eval reads "limited, refused" (other limited "op(n: 2_u64)"
  "op(n: 5_u64)") ["requirements"]

/-- Two calls side by side through a formal that writes and gives several results. -/
def listsBeside : String := "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn act(q: &u64) -> (a: u64, b: u64) writes(q) contract {
  ensures a <= 3_u64;
  ensures b <= 9_u64;
} {
  set q^ = 1_u64;
  return 1_u64, 2_u64;
}

fn apply<fn op(p: &u64) -> (lo: u64, hi: u64) writes(p) contract {
  ensures lo <= 3_u64;
  ensures hi <= 9_u64;
}>() -> result: unit pure {
  let v = 1_u64;
  let w = 2_u64;
  let (a, b) = op(p: &v);
  let (c, d) = op(p: &w);
  need(n: c);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "listsBeside" listsBeside
#eval reads "listsBeside, refused" (other listsBeside "need(n: c)"
  "need(n: d)") ["requirements"]

/-- A parameter of the function has the name of a result of the formal. Each
contract speaks of its own names [FN-4]. -/
def borrowedName : String := "fn two(hi: u64) -> (a: u64, b: u64) pure contract {
  requires hi <= 9_u64;
  ensures a <= 9_u64;
  ensures b <= hi;
} {
  return 7_u64, hi;
}

fn apply<fn op(n: u64) -> (hi: u64, lo: u64) pure contract {
  requires n <= 3_u64;
  ensures hi <= 9_u64;
  ensures lo <= 3_u64;
}>() -> result: unit pure {
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn two>();
  return unit;
}
"

#eval reads "borrowedName" borrowedName
#eval reads "borrowedName, refused" (other borrowedName "ensures b <= hi;"
  "ensures a <= 9_u64;
  ensures b <= 9_u64;") ["bindings"]

/-- A formal of several results passed on to another that names them otherwise
[FN-6]. -/
def listPassedOn : String := "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn two() -> (a: u64, b: u64) pure contract {
  ensures a <= 3_u64;
  ensures b <= 9_u64;
} {
  return 1_u64, 2_u64;
}

fn inner<fn ip() -> (x: u64, y: u64) pure contract {
  ensures x <= 4_u64;
}>() -> result: unit pure {
  let (l, h) = ip();
  need(n: l);
  return unit;
}

fn apply<fn op() -> (y: u64, x: u64) pure contract {
  ensures y <= 3_u64;
  ensures x <= 9_u64;
}>() -> result: unit pure {
  let z = inner::<fn op>();
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn two>();
  return unit;
}
"

#eval reads "listPassedOn" listPassedOn
#eval reads "listPassedOn, refused" (other listPassedOn "  ensures y <= 3_u64;
  ensures x <= 9_u64;"
  "  ensures x <= 9_u64;") ["bindings"]

/-- The results of a function and of a formal have the same types in order [FN-4]. -/
def listTypes : String := "fn two() -> (a: u8, b: u64) pure {
  return 1_u8, 2_u64;
}

fn apply<fn op() -> (lo: u8, hi: u64) pure>() -> result: unit pure {
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn two>();
  return unit;
}
"

#eval reads "listTypes" listTypes
#eval reads "listTypes, refused" (other listTypes "(lo: u8, hi: u64)"
  "(lo: u64, hi: u8)") ["modules"]

/-- A member's clauses on a const parameter hold together for some value of it
[CALL-6]. No value satisfies the second pair. -/
def constClauses : String := "interface Cap<const k: u64> {
  fn op(n: u64) -> r: u64 pure contract {
    requires n < k;
    requires n >= 3_u64;
  };
}

fn act(n: u64) -> r: u64 pure {
  return n;
}

binding Nine : Cap<9> {
  op = act;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "constClauses" constClauses
#eval reads "constClauses, refused" (other constClauses "requires n >= 3_u64;"
  "requires n >= k;") ["invariants"]

/-- A const parameter of a narrow type. -/
def narrowConst : String := "interface Cap<const k: u8> {
  fn op(n: u8) -> r: u8 pure contract {
    requires n <= k;
    ensures r <= k;
  };
}

fn act(n: u8) -> r: u8 pure contract {
  requires n <= 9_u8;
  ensures r <= 9_u8;
} {
  return n;
}

binding Nine : Cap<9> {
  op = act;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "narrowConst" narrowConst
#eval reads "narrowConst, refused" (other narrowConst "Cap<9>"
  "Cap<7>") ["bindings"]

/-! Two statements that may overlap are judged by the row the formal declares
[PAR-1, FN-5]. The function bound to it writes nothing in each program. -/

/-- Whether the second and the third statement of `apply` are in one run. -/
def overlaps (text : String) : Bool :=
  let a := ProgramReader.R (bundle text)
  let p := bundle text
  (sitesOf (a.params p) (a.source p)).any fun s =>
    "apply".isPrefixOf s.fn && s.form == .run && s.positions.contains [1] && s.positions.contains [2]

/-- A call through a formal of this row, and a second statement. -/
def sideBySide (row second : String) : String := "fn act(p: &u64) -> r: unit pure {
  return unit;
}

fn apply<fn op(p: &u64) -> r: unit " ++ row ++ ">(v: &u64, w: &u64) -> result: u64 reads(v), reads(w)" ++
  (if row == "pure" then "" else ", writes(v), writes(w)") ++ " {
  let z = 3_u64;
  op(p: v);
  " ++ second ++ "
  return z;
}

fn main() -> result: unit pure {
  let v = 1_u64;
  let w = 2_u64;
  let x = apply::<fn act>(v: &v, w: &w);
  return unit;
}
"

#eval demand <| [("pure", "op(p: v);", true), ("writes(p)", "op(p: w);", true), ("writes(p)", "op(p: v);", false),
    ("writes(p)", "let y = v^;", false), ("writes(p)", "let y = w^;", true), ("pure", "let y = v^;", true)].filterMap
  fun (row, second, expected) => if overlaps (sideBySide row second) == expected then none else
    some s!"{row}, {second}: overlap is not {expected}\n"

end Kernel.ReadProgram.Fixtures.FormalReader
