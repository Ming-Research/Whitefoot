import Whitefoot.TypingStatements
import Whitefoot.OpFit
import Whitefoot.Prelude.Boundary
import Fixtures.FragmentRelations

/-!
# Programs that stop on a type or on their form

Each program below is wrong in one way a judgment of chapters 3 to 6 refuses.
Its run stops with the text the row gives, which `stuckOwner` gives to
chapter 6 or to the grammar, and the condition `StopsExcluded` is proved from
refuses the program there: the row's walk, or its guard's, over what its reads
give finds a fault (`SourceTyped`), or the statement stands where its row does
not know it (`SourceFormed.placed`). So no such condition can be dropped.
-/

namespace Probe.TypeStops

open Kernel

/-- The source a text derives. -/
def sourceOf (text : String) : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some (readSource t)
  | _ => none

/-- The parameters of the fragment, with the first case's reading of an object
operation. Of an atomic statement's handles the first may write and names a
state that may change more than once, and each other is read-only and names
one that settles. -/
def prm : RowParams :=
  { Fixture.params with
    callee := fun src path =>
      match path with
      | [n] =>
        match Prelude.objectOp n Owned.handles with
        | some op => .object op
        | none => Fixture.params.callee src path
      | _ => Fixture.params.callee src path
    settles := fun _ _ k => some (k != 0)
    readOnlyTarget := fun _ _ k => some (k != 0) }

def codeOf (src : Source) : SiteCode := ⟨{ source := src, params := prm }, []⟩

/-- Where a run is stuck and why: the point of the strand's frame. -/
def stopOf (src : Source) : Option (SourcePt × String) :=
  match run (codeOf src) {} 1000 false with
  | .stopped stops m =>
    stops.findSome? fun (s, stop) =>
      match stop, (m.strand? s).bind (·.frames.head?) with
      | .stuck why, some f => some (f.point, why)
      | _, _ => none
  | _ => none

/-! ## The types the walks read -/

local instance : DecidableEq Ty := Ty.decEq

def inventory : Inventory := Inventory.of []
def cells : TypeCells Ty := L3.actualCells inventory fun _ => none

def types : SourceTypes Ty where
  literal
    | .int b s _ => some (.int b s)
    | .float b _ => some (.float b)
    | .unit => some .unit
    | _ => none
  truth := Ty.bool
  row row targs ts := (targs.mapM numTyNamed?).bind fun tys => opRowType inventory [] row tys ts
  construction _ := none
  runs _ _ := none

/-- What the reads before the stop give, and which condition refuses the
program. -/
inductive Refusal where
  | row (tape : Tape Ty)
  | guard (tape : Tape Ty)
  | placed

def Refusal.holds (src : Source) (pt : SourcePt) : Refusal → Bool
  | .row tape => !(codeWalk types cells (codeOf src) pt ([], 0)).sound tape
  | .guard tape => !(headerWalk types cells (codeOf src) pt).sound tape
  | .placed =>
    match src.fn? pt.fn with
    | some f => (stmtAt f.body pt.pos).any fun s => !statementPlaced f pt.pos s.stmt
    | none => false

/-- Whether a program stops for a reason, of the part its refusal names, and
the condition refuses it at that point. -/
def stopsFor (text why : String) (r : Refusal) : Bool :=
  let owner : StopOwner := match r with
    | .placed => .form
    | _ => .typing
  match sourceOf text with
  | some src =>
    match stopOf src with
    | some (pt, stop) => stop == why && stuckOwner why == some owner && r.holds src pt
    | none => false
  | none => false

/-- A `main` of these lines that ends with status 0. -/
def mainOf (lines : List String) : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
    String.join (lines.map fun l => "  " ++ l ++ "\n") ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

def value (t : Ty) : Option (Kind Ty) := some (.value t)

/-! ## Types -/

-- A condition is a `Bool`.
def byteCondition : String :=
  mainOf ["let c = 1_u8;", "if c {", "  return std::process::exit_status(code: 1_u8);", "}"]
#guard stopsFor byteCondition "a condition that is no Bool" (.row [value Ty.u8])

-- So is a guard.
def byteGuard : String :=
  mainOf ["let cell = shared_new::<u64>(value: 0_u64);", "atomic state = &cell when state^ {",
    "  set state^ = 1_u64;", "}"]
#guard stopsFor byteGuard "a guard that is no Bool" (.guard [some .ref, value Ty.u64])

-- The guard may read the state of each object the statement names.
def besideGuard : String :=
  mainOf ["let cell = shared_new::<u64>(value: 0_u64);", "let gate = shared_new::<u64>(value: 0_u64);",
    "atomic state = &cell, beside = &gate when beside^ {", "  set state^ = 1_u64;", "}"]
#guard stopsFor besideGuard "a guard that is no Bool" (.guard [some .ref, value Ty.u64])

-- Each of an atomic statement's places holds a handle, the second too.
def besideValue : String :=
  mainOf ["let cell = shared_new::<u64>(value: 0_u64);", "let plain = 1_u64;",
    "atomic state = &cell, beside = &plain {", "  set state^ = 1_u64;", "}"]
#guard stopsFor besideValue "an atomic statement's handle place that holds no handle"
  (.row [value (.prelude "Shared" [Ty.u64]), value Ty.u64])

-- A subscript's offset is a `u64`: at a `u8` the check of a shape alone found
-- no difference, and the row stops.
def byteOffset : String :=
  mainOf ["let a = array_filled::<u8, 4>(value: 7_u8);", "let i = 2_u8;", "let v = a[i];"]
#guard stopsFor byteOffset "a subscript offset that is no u64" (.row [value Ty.u8])

-- A counted loop's endpoint is a `u64`.
def byteEndpoint : String :=
  mainOf ["let n = 0_u8;", "let last = 4_u8;", "for (i in 0_u64..last) {", "  set n = 1_u8;", "}"]
#guard stopsFor byteEndpoint "a counted loop endpoint that is no u64" (.row [value Ty.u8])

-- An operation has a row for its operands' types.
def mixedOperands : String :=
  mainOf ["let a = 1_u8;", "let b = 1_u64;", "let c = a +wrap b;"]
#guard stopsFor mixedOperands "no row of +wrap takes these operands" (.row [value Ty.u8, value Ty.u64])

-- A construction writes each declared field.
def missingField : String :=
  "struct Pair {\n  x: u8;\n  y: u8;\n}\n\n" ++ mainOf ["let p = Pair(x: 1_u8);"]
#guard stopsFor missingField "a construction that does not write each declared field" (.row [])

-- A referent step is taken of a reference.
def valueReferent : String :=
  mainOf ["let a = 1_u8;", "let b = a^;"]
#guard stopsFor valueReferent "a referent step of a value that is no reference" (.row [value Ty.u8])

/-! ## Form -/

-- A break stands in its loop.
def looseBreak : String := "fn main() -> status: std::process::ExitStatus pure {\n  break;\n}\n"
#guard stopsFor looseBreak "a break outside its loop" .placed

/-! ## The controls -/

-- With the operands' types right, the program of each kind runs to its end.
def ends (text : String) : Bool :=
  match sourceOf text with
  | some src =>
    match run (codeOf src) {} 1000 false with
    | .ended h _ => Fixture.resultStatus h == some 0
    | _ => false
  | none => false

#guard ends (mainOf ["let a = array_filled::<u8, 4>(value: 7_u8);", "let i = 2_u64;", "let v = a[i];"])
#guard ends (mainOf ["let a = 1_u64;", "let b = 1_u64;", "let c = a +wrap b;"])
#guard ends (mainOf ["let n = 0_u8;", "let last = 4_u64;", "for (i in 0_u64..last) {", "  set n = 1_u8;", "}"])

-- And the reason a program stops for is not taken for another.
#guard !stopsFor byteOffset "a condition that is no Bool" (.row [value Ty.u8])
-- Over reads of the right types the walk finds no fault.
#guard !stopsFor byteOffset "a subscript offset that is no u64" (.row [value Ty.u64, value Ty.u8])

end Probe.TypeStops
