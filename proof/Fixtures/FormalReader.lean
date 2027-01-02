import Fixtures.ProgramReaderDefs

/-!
# Programs with function parameters, judged by every condition of acceptance

`Fixtures/FormalCalls.lean` and `Fixtures/ProgramBindings.lean` ask single
judgments of a program. Here each program is asked every condition that
`Reader.Accepts` has of the concrete reader, so a second judgment that refuses a
valid program, or a part left unread, shows. The references are the rules named
at each pair. The compiler gave the same verdict for each of these programs in
run 53218504368.
-/

namespace Kernel.ReadProgram.Fixtures.FormalReader

open Kernel.Modules.Fixtures.Forms (demand)
open Kernel.SafetyControls (headersPass isAccept)
local instance : DecidableEq Ty := Ty.decEq

/-- The conditions of `Reader.Accepts` that a program fails on its own text. -/
def failing (p : SourceProgram) : List String :=
  let a := ProgramReader.R p
  letI := a.bodyTypes p
  let c := a.symbolic p
  let st := statesOf c (a.derives p)
  ([("unread", a.readable p), ("invariants", (a.invariantFailures p).isEmpty), ("binds", p.binds),
    ("records", p.records.all ProgramReader.record),
    ("modules", isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p))),
    ("ownership", accepted (a.cells p) (a.answers p) (a.bodies p)),
    ("calls", (a.functions p).all fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone),
    ("flow", (incompleteFlow (a.params p) (a.source p) c st).isEmpty),
    ("missing calls", (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty),
    ("unformed calls", (unformedCalls c st).isEmpty), ("unformed steps", (unformedSteps c (a.derives p) st).isEmpty),
    ("headers", headersPass c (a.derives p)), ("requirements", (callRejections c (a.derives p)).isEmpty),
    ("states", (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty),
    ("contexts", (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty),
    ("certificates", (a.certified p).all fun l => ((a.judges p).certificate l).isNone),
    ("bindings", (bindingRejections (a.derives p) (a.bindings p)).isEmpty)].filter (!·.2)).map (·.1)

/-- A program of this text fails exactly these conditions. A refused binding may
be reported among the declarations' failures too. -/
def reads (name text : String) (expected : List String := []) : IO Unit :=
  let all := failing (bundle text)
  let got := if all.contains "bindings" then all.filter (· != "invariants") else all
  demand (if got == expected then [] else [s!"{name}: fails {got}, not {expected}\n"])

/-- The text with one part of it, which it has once, replaced. -/
def other (text old new : String) : String :=
  if (text.splitOn old).length == 2 then text.replace old new else "no such part"

/-- A member of a binding named where a function is passed is the function the
binding gives it [FN-3]. That function promises 5, the member 9. -/
def qualified : String := "fn act(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  return 1_u64;
}

interface Stage {
  fn op(n: u64) -> r: u64 pure contract {
    ensures r <= 9_u64;
  };
}

binding Acting : Stage {
  op = act;
}

fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
}>() -> result: unit pure {
  let x = op(n: 1_u64);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn Acting::op>();
  return unit;
}
"

#eval reads "qualified" qualified
#eval reads "qualified, refused" (other qualified "fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;"
  "fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 4_u64;") ["bindings"]

/-- A member of an introduced interface that is passed on promises what the
interface states, whatever is bound to it [FN-4]. -/
def inScope : String := "fn act(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  return 1_u64;
}

interface Stage {
  fn op(n: u64) -> r: u64 pure contract {
    ensures r <= 9_u64;
  };
}

binding Acting : Stage {
  op = act;
}

fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 9_u64;
}>() -> result: unit pure {
  let x = op(n: 1_u64);
  return unit;
}

fn outer<interface Stage>() -> result: unit pure {
  let x = apply::<fn Stage::op>();
  return unit;
}

fn main() -> result: unit pure {
  let x = outer::<Acting>();
  return unit;
}
"

#eval reads "inScope" inScope
#eval reads "inScope, refused" (other inScope "fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 9_u64;"
  "fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;") ["bindings"]

/-- The two signatures use each other's names. Parameters correspond by their
ordinal [FN-4], so what the function writes as `a` is the formal's `b`. -/
def crossed : String := "fn act(b: &u64, a: &u64) -> r: unit writes(a) {
  set a^ = 1_u64;
  return unit;
}

fn apply<fn op(a: &u64, b: &u64) -> r: unit writes(a), writes(b) contract {
  ensures a^ == entry(a)^;
}>(x: &u64, y: &u64) -> result: unit writes(x), writes(y) {
  op(a: x, b: y);
  return unit;
}

fn main() -> result: unit pure {
  let p = 1_u64;
  let q = 2_u64;
  let x = apply::<fn act>(x: &p, y: &q);
  return unit;
}
"

#eval reads "crossed" crossed
#eval reads "crossed, refused" (other crossed "fn act(b: &u64, a: &u64) -> r: unit writes(a) {
  set a^ = 1_u64;"
  "fn act(b: &u64, a: &u64) -> r: unit writes(b) {
  set b^ = 1_u64;") ["bindings"]

/-- The function names its parameter as the formal names its result, and the
reverse [FN-4]. -/
def renamed : String := "fn need(n: u64) -> result: unit pure contract {
  requires n < 5_u64;
} {
  return unit;
}

fn act(r: u64) -> n: u64 pure contract {
  ensures n <= r;
} {
  return r;
}

fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= n;
}>() -> result: unit pure {
  let x = op(n: 4_u64);
  need(n: x);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "renamed" renamed
#eval reads "renamed, refused" (other renamed "  ensures n <= r;"
  "  ensures r <= n;") ["bindings"]

/-- Each instance of a function with a const parameter is bound with that
instance's clauses [FN-2]. -/
def constActual : String := "fn act<const m: u64>(n: u64) -> r: u64 pure contract {
  ensures r <= m;
} {
  return 0_u64;
}

fn apply<fn op(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
}>() -> result: unit pure {
  let y = op(n: 1_u64);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act::<5>>();
  return unit;
}
"

#eval reads "constActual" constActual
#eval reads "constActual, refused" (other constActual "  let x = apply::<fn act::<5>>();"
  "  let x = apply::<fn act::<5>>();
  let y = apply::<fn act::<6>>();") ["bindings"]

/-- A formal's clause names a const parameter of its function, and each instance
owes it at its own argument [REL-3]. -/
def constBeside : String := "fn act(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  return 1_u64;
}

fn apply<const k: u64, fn op(n: u64) -> r: u64 pure contract {
  ensures r <= k;
}>() -> result: unit pure {
  let y = op(n: 1_u64);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<5, fn act>();
  let y = apply::<7, fn act>();
  return unit;
}
"

#eval reads "constBeside" constBeside
#eval reads "constBeside, refused" (other constBeside "  let y = apply::<7, fn act>();"
  "  let y = apply::<4, fn act>();") ["bindings"]

/-- The caller's row covers the formal's row, though the function that runs
writes nothing [FN-5, EFF-2]. -/
def rowOfFormal : String := "fn act(p: &u64) -> r: unit pure {
  return unit;
}

fn apply<fn op(p: &u64) -> r: unit writes(p)>(q: &u64) -> result: unit writes(q) {
  op(p: q);
  return unit;
}

fn main() -> result: unit pure {
  let v = 1_u64;
  let x = apply::<fn act>(q: &v);
  return unit;
}
"

#eval reads "rowOfFormal" rowOfFormal
#eval reads "rowOfFormal, refused" (other rowOfFormal "fn apply<fn op(p: &u64) -> r: unit writes(p)>(q: &u64) -> result: unit writes(q) {"
  "fn apply<fn op(p: &u64) -> r: unit writes(p)>(q: &u64) -> result: unit pure {") ["calls"]

/-- The call compares the formal's row, though the function that runs touches
neither argument [FN-5, EFF-5]. -/
def apart : String := "fn act(p: &u64, q: &u64) -> r: unit pure {
  return unit;
}

fn apply<fn op(p: &u64, q: &u64) -> r: unit reads(q), writes(p)>() -> result: unit pure {
  let v = 1_u64;
  let w = 2_u64;
  op(p: &v, q: &w);
  return unit;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "apart" apart
#eval reads "apart, refused" (other apart "  op(p: &v, q: &w);"
  "  op(p: &v, q: &v);") ["calls"]

/-- A reference into a window ends at a call whose formal writes the window,
though the function that runs does not [FN-5, REF-2]. -/
def living : String := "fn act(w: &Slots<u64, 4>) -> r: unit pure {
  return unit;
}

fn apply<fn op(w: &Slots<u64, 4>) -> r: unit pure>() -> result: u64 pure {
  let w = slots_new::<u64, 4>();
  place_back(window: &w, value: 7_u64);
  let e = &w[0_u64];
  op(w: &w);
  let x = e^;
  return x;
}

fn main() -> result: unit pure {
  let x = apply::<fn act>();
  return unit;
}
"

#eval reads "living" living
#eval reads "living, refused" (other living "fn apply<fn op(w: &Slots<u64, 4>) -> r: unit pure>() -> result: u64 pure {"
  "fn apply<fn op(w: &Slots<u64, 4>) -> r: unit writes(w)>() -> result: u64 pure {") ["ownership"]

/-- A generic type's instance that only an interface member's signature names
binds the function in its field [FN-2]. -/
def typeInMember : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
} {
  return n;
}

struct Inner<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
}> {
  tag: u64;
}

struct Wrap<T> {
  inner: Inner<fn act>;
  item: T;
}

interface Stage {
  fn take(w: &Wrap<u64>) -> r: unit pure;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "typeInMember" typeInMember
#eval reads "typeInMember, refused" (other typeInMember "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;"
  "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 5_u64;") ["bindings"]

/-- The same where only the argument of a binding's interface names the
instance. -/
def typeInBinding : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
} {
  return n;
}

struct Inner<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
}> {
  tag: u64;
}

struct Wrap<T> {
  inner: Inner<fn act>;
  item: T;
}

interface Stage<T> {
  fn take(w: &T) -> r: unit pure;
}

fn nothing<T>(w: &T) -> r: unit pure {
  return unit;
}

binding Acting : Stage<Wrap<u64>> {
  take = nothing::<Wrap<u64>>;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "typeInBinding" typeInBinding
#eval reads "typeInBinding, refused" (other typeInBinding "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;"
  "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 5_u64;") ["bindings"]

/-- The same where only a function parameter's signature names it. -/
def typeInFormal : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
} {
  return n;
}

struct Inner<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
}> {
  tag: u64;
}

struct Wrap<T> {
  inner: Inner<fn act>;
  item: T;
}

fn nothing(w: &Wrap<u64>) -> r: unit pure {
  return unit;
}

fn apply<fn take(w: &Wrap<u64>) -> r: unit pure>() -> result: unit pure {
  return unit;
}

fn run() -> result: unit pure {
  let x = apply::<fn nothing>();
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "typeInFormal" typeInFormal
#eval reads "typeInFormal, refused" (other typeInFormal "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;"
  "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 5_u64;") ["bindings"]

/-- The same where only an instance of a generic function makes a value of it.
-/
def typeInBody : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
} {
  return n;
}

struct Inner<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
}> {
  tag: u64;
}

struct Wrap<T> {
  inner: Inner<fn act>;
  item: T;
}

fn hold<T: drop>() -> r: unit pure {
  let w = slots_new::<Wrap<T>, 4>();
  return unit;
}

fn run() -> result: unit pure {
  let x = hold::<u64>();
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "typeInBody" typeInBody
#eval reads "typeInBody, refused" (other typeInBody "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;"
  "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 5_u64;") ["bindings"]

/-- The same where another generic type's field leads to it. -/
def typeNested : String := "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
} {
  return n;
}

struct Inner<fn op(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;
}> {
  tag: u64;
}

struct Wrap<T> {
  inner: Inner<fn act>;
  item: T;
}

struct Outer<T> {
  w: Option<Wrap<T>>;
}

fn take(w: &Outer<u64>) -> result: unit pure {
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
"

#eval reads "typeNested" typeNested
#eval reads "typeNested, refused" (other typeNested "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 9_u64;"
  "fn act(n: u64) -> r: u64 pure contract {
  requires n <= 5_u64;") ["bindings"]

end Kernel.ReadProgram.Fixtures.FormalReader
