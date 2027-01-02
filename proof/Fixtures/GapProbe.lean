import Fixtures.FormalReader

namespace Kernel.ReadProgram.Fixtures.FormalReader

#eval reads "ordinary take" "struct Small {
  n: u64;
  invariant low(s): s.n <= 15_u64;
}

fn act(w: &Slots<Small, 4>) -> r: Small writes(w) contract {
  requires w^.len > 0_u64;
} {
  let e = take_back(window: w);
  return e;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "ordinary equal" "struct Two {
  low: u64;
  high: u64;
}

fn act(pair: &Two) -> result: unit pure contract {
  ensures pair^ == pair^;
} {
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "two results beside" "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn two(p: &u64) -> (a: u64, b: u64) reads(p) {
  return p^, 2_u64;
}

fn run() -> result: unit pure {
  let v = 3_u64;
  let (l, h) = two(p: &v);
  need(n: v);
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "const beside" "fn act<const k: u64>(n: u64) -> r: unit pure contract {
  requires n <= k;
} {
  return unit;
}

fn run() -> result: unit pure {
  act::<5>(n: 3_u64);
  act::<5>(n: 4_u64);
  return unit;
}

fn main() -> result: unit pure {
  let x = run();
  return unit;
}
"

end Kernel.ReadProgram.Fixtures.FormalReader
