import Fixtures.ProgramReaderDefs

/-!
# The reader's verdict on constants, waits and names [INV-2, REL-3, REL-6, WAIT-1, FN-2]

Each program has the verdict the specification gives it, apart from the
signature PROG-3 asks of an entry (`functionChecks`). The list says nothing of
how the reader finds a failure. A legal program stands beside each refused one.
-/

namespace Kernel.ReadProgram.Fixtures.ReaderVerdicts
open Kernel Kernel.ReadProgram ProgramReader
open Kernel.Modules.Fixtures.Forms (inputOf)

/-- `accept`, `none` where the program is not read, or `refuse` with the rules of
the failures reported beside the chapters' own. -/
def verdictOf (a : Reader) (p : SourceProgram) : String :=
  if !a.readable p then "none"
  else if functionChecks a p then "accept"
  else " ".intercalate ("refuse" :: ((a.invariantFailures p).map fun f => (f.form.splitOn " ").headD "").eraseDups)

/-- Compare every verdict of a list and report all that differ. -/
def compare (rows : List (String × String × String)) : IO Unit := do
  let bad := rows.filter fun (_, want, got) => want != got
  unless bad.isEmpty do
    throw (IO.userError ("\n".intercalate (bad.map fun (x, want, got) => s!"{x}: expected {want}, found {got}")))

def over (items : String) := bundle (items ++ "
fn main() -> result: unit pure {
  return unit;
}
")

def row (name want items : String) := let p := over items; (name, want, verdictOf (R p) p)

/-! ## Constants -/

def below := "struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}
"

def leaf (v : Nat) := s!"Below<u8>(value: 1_u8, v: {v}_u64)"

def pick (value : String) := below ++ "
enum Pick {
  Empty();
  Small(b: Below<u8>);
  Two(size: u64, b: Below<u8>);
}

const it: Pick = " ++ value ++ ";
"

def optional (value : String) := below ++ "
const it: Option<Below<u8>> = " ++ value ++ ";
"

/-- The inner value is of the declaration the outer one is of. -/
def twice (inner outer : Nat) := below ++ s!"
const it: Below<Below<u8>> = Below<Below<u8>>(value: {leaf inner}, v: {outer}_u64);
"

def ordered (ty first second : String) := s!"struct Pair<T> \{
  first: T;
  second: T;
  invariant ordered(pair): pair.first <= pair.second;
}

const it: Pair<{ty}> = Pair<{ty}>(first: {first}, second: {second});
"

def throughName (right : String) := s!"const two: u64 = 2_u64;

struct Split \{
  whole: u64;
  left: u64;
  right: u64;
  invariant adds(s): s.left + s.right == s.whole;
}

const it: Split = Split(whole: 5_u64, left: two, right: {right});
"

def several (a b : Nat) := s!"struct Two \{
  a: u64;
  b: u64;
  invariant one(t): t.a <= 9_u64;
  invariant two(t): t.b <= 9_u64;
}

const it: Two = Two(a: {a}_u64, b: {b}_u64);
"

/-- A relation that applies an operation evaluates nothing [REL-2], so no result
fact of the operation is in the state [OP-17] and neither relation is derived at
known operands. The compiler refuses both too, for a constant and in a body. -/
def masked (relation : String) (bits : Nat) := s!"struct Even \{
  bits: u64;
  invariant low(e): iand(e.bits, 1_u64) {relation};
}

const it: Even = Even(bits: {bits}_u64);
"

def chosen (variant : String) := s!"enum Side \{
  Left();
  Right();
}

struct Turn \{
  side: Side;
  invariant left(t): t.side is Left;
}

const it: Turn = Turn(side: Side::{variant}());
"

/-- As `chosen`, where the variant has a payload. -/
def chosenWith (variant : String) := s!"enum Side \{
  Left(n: u8);
  Right(n: u8);
}

struct Turn \{
  side: Side;
  invariant left(t): t.side is Left;
}

const it: Turn = Turn(side: Side::{variant}(n: 1_u8));
"

/-- The outer value holds an array and the inner one, which owes the
invariant, holds none. -/
def besideArray (v : Nat) := below ++ s!"
struct Outer \{
  items: Array<u64, 2>;
  inner: Below<u8>;
}

const it: Outer = Outer(items:[9_u64, 1_u64], inner: {leaf v});
"

def kinds := "nocopy struct Token {
  id: u32;
}

struct Message {
  code: u8;
  text: Array<u8, 8>;
}

const token: Token = Token(id: 1_u32);

const quoted: Message = Message(code: 7_u8, text: \"it's \\\"x\\\"\");

const rows: Array<Array<u8, 2>, 2> =[\"ab\", \"\\\\\\n\"];

const weights: Array<Option<f64>, 2> =[Some<f64>(value: -2.5_f64), None<f64>()];

const yes: Bool = True();
"

/-- Two modules name a constant alike. The invariant reads its own module's. -/
def twoModules (root size : Nat) : SourceProgram :=
  inputOf (.graph []) [[], ["a"]]
    [(([], "modules.wfg"), "pkg::a: [];\npkg: [pkg::a];\n"),
     (([], "module.wfm"), "public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     (([], "main.wf"), s!"const limit: u64 = {root}_u64;\n\nfn run() -> result: u64 pure \{\n  let x = pkg::a::probe();\n  let y = limit;\n  return x;\n}\n"),
     ((["a"], "module.wfm"), "public fn probe() -> result: u64 pure doc \"Asks.\";\n"),
     ((["a"], "a.wf"), s!"const limit: u64 = 6_u64;\n\nstruct Fits \{\n  size: u64;\n  invariant fits(f): f.size <= limit;\n}\n\nconst it: Fits = Fits(size: {size}_u64);\n\nfn probe() -> result: u64 pure \{\n  return limit;\n}\n")]

def moduleRow (name want : String) (root size : Nat) :=
  let p := twoModules root size
  (name, want, verdictOf (programReader p (some (.decl ⟨[], []⟩ "run")) 64) p)

#eval compare [
  row "payload" "accept" (pick s!"Pick::Small(b: {leaf 9})"),
  row "payload broken" "refuse REL-6" (pick s!"Pick::Small(b: {leaf 10})"),
  row "last payload" "accept" (pick s!"Pick::Two(size: 99_u64, b: {leaf 9})"),
  row "last payload broken" "refuse REL-6" (pick s!"Pick::Two(size: 1_u64, b: {leaf 10})"),
  row "no payload" "accept" (pick "Pick::Empty()"),
  row "some" "accept" (optional s!"Some<Below<u8>>(value: {leaf 9})"),
  row "some broken" "refuse REL-6" (optional s!"Some<Below<u8>>(value: {leaf 10})"),
  row "no value" "accept" (optional "None<Below<u8>>()"),
  row "one declaration twice" "accept" (twice 9 9),
  row "one declaration twice, inner broken" "refuse REL-6" (twice 10 9),
  row "one declaration twice, outer broken" "refuse REL-6" (twice 9 10)]

#eval compare [
  row "ordered" "accept" (ordered "u8" "1_u8" "2_u8"),
  row "ordered broken" "refuse REL-6" (ordered "u8" "2_u8" "1_u8"),
  row "signed" "accept" (ordered "i32" "-5_i32" "-3_i32"),
  row "signed broken" "refuse REL-6" (ordered "i32" "-3_i32" "-5_i32"),
  -- No instance of the comparison is active at Bool [REL-3].
  row "inactive" "accept" (ordered "Bool" "True()" "False()")]

#eval compare [
  row "named field" "accept" (throughName "3_u64"),
  row "named field broken" "refuse REL-6" (throughName "two"),
  row "two invariants" "accept" (several 9 9),
  row "two invariants, first broken" "refuse REL-6" (several 10 9),
  row "two invariants, second broken" "refuse REL-6" (several 9 10),
  row "bound of an operation" "refuse REL-6" (masked "<= 1_u64" 2),
  row "value of an operation" "refuse REL-6" (masked "== 0_u64" 2),
  row "variant with a payload" "accept" (chosenWith "Left"),
  row "variant with a payload, broken" "refuse REL-6" (chosenWith "Right"),
  row "variant broken" "refuse REL-6" (chosen "Right"),
  row "beside an array" "accept" (besideArray 9),
  row "beside an array, broken" "refuse REL-6" (besideArray 10),
  row "kinds of constant" "accept" kinds]

-- `Side::Left()` holds the variant `Left`, so the constant meets `t.side is Left`.
#eval compare [row "variant" "accept" (chosen "Left")]

/-- The variant is read below a struct, and is neither the first nor the last. -/
def between (variant : String) := s!"enum Side \{
  Left();
  Middle();
  Right();
}

struct Held \{
  side: Side;
  n: u8;
}

struct Turn \{
  held: Held;
  invariant middle(t): t.held.side is Middle;
}

const it: Turn = Turn(held: Held(side: Side::{variant}(), n: 1_u8));
"

/-- One variant of the enum has a payload and the other has none. -/
def absent (value : String) := s!"struct Free \{
  next: Option<u8>;
  invariant free(f): f.next is None;
}

const it: Free = Free(next: {value});
"

/-- The value that holds the variant is an array's element. -/
def turns (second : String) := (chosen "Left").replace "const it: Turn = Turn(side: Side::Left());"
  s!"const it: Array<Turn, 2> =[Turn(side: Side::Left()), Turn(side: Side::{second}())];"

#eval compare [
  row "middle variant" "accept" (between "Middle"),
  row "middle variant, first held" "refuse REL-6" (between "Left"),
  row "middle variant, last held" "refuse REL-6" (between "Right"),
  row "no value asked" "accept" (absent "None<u8>()"),
  row "no value asked, one held" "refuse REL-6" (absent "Some<u8>(value: 1_u8)"),
  row "variants of elements" "accept" (turns "Left"),
  row "variants of elements, second broken" "refuse REL-6" (turns "Right")]

#eval compare [
  moduleRow "own module's constant" "accept" 3 6,
  moduleRow "own module's constant, broken" "refuse REL-6" 100 7]

/-! ### A type over the carrying limit that no function has [INV-2] -/

def triple (n : Nat) := if n == 0 then "Leaf" else s!"Triple{n}"

def tripled (v : Nat) : Nat → String
  | 0 => s!"Leaf(value: {v}_u64)"
  | n + 1 => let x := tripled v n; s!"{triple (n + 1)}(a: {x}, b: {x}, c: {x})"

/-- `levels` structs of three fields each over one leaf. The leaf's invariant is
carried on `3 ^ levels` paths with `3 * levels` steps on a way to it, so five
levels are over the limit of `16 * 15` and four are within `16 * 12`. This is the
program of `inv2-neg-const-over-the-limit`. -/
def wide (levels : Nat) :=
  "struct Leaf {\n  value: u64;\n  invariant small(leaf): leaf.value <= 9_u64;\n}\n" ++
  String.join ((List.range levels).map fun n =>
    s!"\nstruct {triple (n + 1)} \{\n  a: {triple n};\n  b: {triple n};\n  c: {triple n};\n}\n") ++
  s!"\nconst table: {triple levels} = {tripled 1 levels};\n"

/-- The type over the limit also declares an invariant that the constant breaks. -/
def wideBroken := wide 4 ++ s!"
struct Top \{
  a: Triple4;
  b: Triple4;
  c: Triple4;
  size: u64;
  invariant few(t): t.size <= 9_u64;
}

const top: Top = Top(a: {tripled 1 4}, b: {tripled 1 4}, c: {tripled 1 4}, size: 10_u64);
"

#eval compare [row "within the limit" "accept" (wide 4)]
-- The setting gives a type over the limit no invariant, so the reader has no
-- verdict where the specification refuses the type.
#eval compare [row "over the limit" "none" (wide 5),
  row "over the limit, its own invariant broken" "none" wideBroken]

/-- One step more on the way to the leaf allows `16 * 16` paths, so `Wrap` and
`Option<Triple5>` are within the limit where `Triple5` is over it. A constant
that forms no `Triple5` is legal, and one that forms it is not: each formation is
a position of its own [REL-3]. -/
def overInside (item : String) := (wide 5).replace s!"const table: Triple5 = {tripled 1 5};" item

def wrapped := overInside s!"struct Wrap \{
  inner: Triple5;
}

const it: Wrap = Wrap(inner: {tripled 1 5});"

def unformed := overInside "const it: Option<Triple5> = None<Triple5>();"

#eval compare [row "over the limit inside a type within it" "none" wrapped,
  row "type over the limit that no value has" "accept" unformed]

/-! ## Waits -/

def word (waits : Bool) := if waits then " waits" else ""

def statement (waits : Bool) := bundle ("fn main(c: Shared<u64>) -> result: unit pure" ++ word waits ++ " {
  atomic v = &c {
    set v^ = 1_u64;
  }
  return unit;
}
")

def work := "fn work() -> done: unit pure waits {
  return unit;
}
"

/-- The call stands two blocks below the body. -/
def inner (waits : Bool) := bundle (work ++ "
fn main(go: Bool) -> result: unit pure" ++ word waits ++ " {
  for (i in 0_u64..2_u64) {
    if go {
      work();
    }
  }
  return unit;
}
")

/-- No call reaches the function that waits without saying so. -/
def unreached (waits : Bool) := bundle (work ++ "
fn idle() -> result: unit pure" ++ word waits ++ " {
  work();
  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
")

/-- The caller is an instance of a generic function. -/
def generic (waits : Bool) := bundle (work ++ "
fn keep<T: copy>(x: T) -> result: T pure" ++ word waits ++ " {
  work();
  return x;
}

fn main() -> result: unit pure waits {
  let y = keep::<u8>(x: 1_u8);
  return unit;
}
")

def waitRow (name : String) (p : Bool → SourceProgram) :=
  [true, false].map fun w => (s!"{name} {w}", if w then "accept" else "refuse WAIT-1", verdictOf (R (p w)) (p w))

#eval compare (waitRow "inner call" inner ++ waitRow "unreached call" unreached ++ waitRow "generic caller" generic)
-- The chapter on atomic statements refuses one in a function that does not wait.
#eval compare [("statement", "accept", verdictOf (R (statement true)) (statement true)),
  ("statement without waits", "refuse", verdictOf (R (statement false)) (statement false))]

/-! ## Names -/

def ran (p : SourceProgram) : String :=
  let r := project (inputs p (some (.decl ⟨[], []⟩ "run")) 64) p
  match Kernel.runFrom r.code {} 500 (startWith r.code {}) with
  | .ended [.owned (.int _ _ n)] _ => toString n
  | .ended .. => "other"
  | .stopped why _ => s!"stopped {reprStr why}"
  | .outOfFuel _ => "fuel"

-- Each module's `limit` keeps its own value.
#eval compare [("two constants of one spelling", "6", ran (twoModules 3 6))]

def parameters := bundle "fn f<const n: u64>() -> result: u64 pure contract {
  ensures result == n;
} {
  return n;
}

fn g<const n: u64>() -> result: u64 pure contract {
  ensures result == n;
} {
  return n;
}

fn main() -> result: u64 pure {
  let x = f::<3>();
  let y = g::<4>();
  let z = f::<5>();
  return y;
}
"

#eval compare [("one parameter name in two functions", "4", ran parameters)]
#guard (let r := project (inputs parameters none 64) parameters
  r.built.constantNames.eraseDups.length) == 3

end Kernel.ReadProgram.Fixtures.ReaderVerdicts
