import Fixtures.FormalReader

/-!
# Valid programs with function parameters that the whole judgment must accept

Each program is accepted by the rules named at it and by the compiler (run
53218504368 and the later run of this testing round). Each condition is that of
`Reader.Accepts`.
-/

namespace Kernel.ReadProgram.Fixtures.FormalReader

/-- A formal of several results [FN-1, FN-4]. The function bound to it names them
otherwise, and results correspond by their ordinal. With the function called by
its own name the program is accepted. -/
def twoResults : String := "fn need(n: u64) -> result: unit pure contract {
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

fn apply<fn op() -> (lo: u64, hi: u64) pure contract {
  ensures lo <= 3_u64;
  ensures hi <= 9_u64;
}>() -> result: unit pure {
  let (l, h) = op();
  need(n: l);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn two>();
  return unit;
}
"

#eval reads "twoResults" twoResults
#eval reads "twoResults, refused" (other twoResults "  ensures a <= 3_u64;
  ensures b <= 9_u64;"
  "  ensures a <= 9_u64;
  ensures b <= 3_u64;") ["bindings"]

/-- The same call where no contract is written. -/
def twoResultsPlain : String := "fn two() -> (a: u64, b: u64) pure {
  return 1_u64, 2_u64;
}

fn apply<fn op() -> (lo: u64, hi: u64) pure>() -> result: u64 pure {
  let (l, h) = op();
  return l;
}

fn main() -> result: unit pure {
  let x = apply::<fn two>();
  return unit;
}
"

#eval reads "twoResultsPlain" twoResultsPlain

/-- The same contract at a member that nothing calls. -/
def twoResultsMember : String := "fn two() -> (a: u64, b: u64) pure contract {
  ensures a <= 3_u64;
  ensures b <= 9_u64;
} {
  return 1_u64, 2_u64;
}

interface Stage {
  fn op() -> (lo: u64, hi: u64) pure contract {
    ensures lo <= 3_u64;
    ensures hi <= 9_u64;
  };
}

binding Acting : Stage {
  op = two;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "twoResultsMember" twoResultsMember

/-- The formal and the function state their two routes in different orders. REL-6
derives each promise of the formal after a call of the function, so the order
has no part in it. -/
def routes : String := "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn act(n: u64) -> r: Result<u64, u64> pure contract {
  ensures when Ok(value: v): v <= 9_u64;
  ensures when Err(error: e): e <= 4_u64;
} {
  if n == 0_u64 {
    return Err<u64, u64>(error: 1_u64);
  }
  return Ok<u64, u64>(value: 1_u64);
}

fn apply<fn op(n: u64) -> r: Result<u64, u64> pure contract {
  ensures when Err(error: e): e <= 4_u64;
  ensures when Ok(value: v): v <= 9_u64;
}>() -> result: unit pure {
  let got = op(n: 1_u64);
  match got {
    Ok(value: v) => {
      return unit;
    }
    Err(error: e) => {
      need(n: e);
      return unit;
    }
  }
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "routes" routes
#eval reads "routes, refused" (other routes "  ensures when Ok(value: v): v <= 9_u64;
  ensures when Err(error: e): e <= 4_u64;"
  "  ensures when Ok(value: v): v <= 4_u64;
  ensures when Err(error: e): e <= 9_u64;") ["bindings"]

/-- A member's clause names its interface's const parameter. A binding owes it at the
binding's own argument [FN-3, REL-3]. -/
def constMember : String := "interface Cap<const k: u64> {
  fn op(n: u64) -> r: u64 pure contract {
    ensures r <= k;
  };
}

fn act(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  return 1_u64;
}

binding Five : Cap<5> {
  op = act;
}

binding Nine : Cap<9> {
  op = act;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "constMember" constMember

/-- Two statements that touch nothing in common, one of them a call through a
formal. Called by its own name, the same function leaves nothing unread. -/
def besideAnother : String := "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn act(p: &u64) -> r: unit pure {
  return unit;
}

fn apply<fn op(p: &u64) -> r: unit pure>() -> result: unit pure {
  let v = 3_u64;
  op(p: &v);
  need(n: v);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "besideAnother" besideAnother

/-- Two calls through two members that touch nothing in common [FN-5]. -/
def twoMembers : String := "interface Cap<const k: u64> {
  fn op(n: u64) -> r: u64 pure contract {
    ensures r <= k;
  };
}

fn four(n: u64) -> r: u64 pure contract {
  ensures r <= 4_u64;
} {
  return 1_u64;
}

fn nine(n: u64) -> r: u64 pure contract {
  ensures r <= 9_u64;
} {
  return 2_u64;
}

binding Four : Cap<4> {
  op = four;
}

binding Nine : Cap<9> {
  op = nine;
}

fn apply<interface Cap<a>, interface Cap<b>>() -> result: u64 pure contract {
  ensures result <= a;
} {
  let x = Cap<a>::op(n: 1_u64);
  let y = Cap<b>::op(n: 1_u64);
  return x;
}

fn main() -> result: unit pure {
  let x = apply::<Four, Nine>();
  return unit;
}
"

#eval reads "twoMembers" twoMembers

/-- A function that passes its formal on to itself [FN-6]. -/
def recursive : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 8_u64;
} {
  return n;
}

fn down<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 8_u64;
}>(n: u64) -> result: u64 pure contract {
  requires n <= 8_u64;
} {
  if n == 0_u64 {
    return 0_u64;
  }
  let x = op(n: n);
  let m = n - 1_u64;
  let y = down::<fn op>(n: m);
  return y;
}

fn main() -> result: unit pure {
  let x = down::<fn act>(n: 8_u64);
  return unit;
}
"

#eval reads "recursive" recursive

/-- A prelude function bound to a formal [FN-4, OP-17]: `place_back` keeps the first
element. -/
def suppliedActual : String := "fn apply<fn op(w: &Slots<u64, 4>, v: u64) -> r: unit writes(w) contract {
  requires w^.len > 0_u64;
  requires w^.len < w^.cap;
  ensures w^[0_u64] == entry(w)^[0_u64];
}>() -> result: unit pure {
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn place_back::<Slots<u64, 4>, u64>>();
  return unit;
}
"

#eval reads "suppliedActual" suppliedActual

end Kernel.ReadProgram.Fixtures.FormalReader
