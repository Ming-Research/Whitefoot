import Fixtures.Review2173Reading
import Fixtures.ProgramEntryCall
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls

/-! Trial for #2333: the actual program reader on starts whose references
carry a selecting key set the ordinary call rules would refuse. -/

namespace EntryGap
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

local instance : DecidableEq Ty := Ty.decEq

def here (x : String) := Place.binding ([], 0) x
def keySet : Ty := .prelude "KeySet" []
def noKeys : Prelude.KeySet := {}

structure Trial where
  src : SourceProgram
  start : EntryStart
  callerTy : String → Ty := fun _ => .u64
  objectTy : Nat → Ty := fun _ => .u64

def parts (t : Trial) := project (inputs t.src none 64) t.src

def written (t : Trial) (m : Machine SourcePt) : List Place :=
  match (parts t).calls.points.bodies.prog[0]? with
  | some b => writeEntryPlaces m.store b t.start.act
  | none => []

def localRow (t : Trial) : Bool :=
  let R := R t.src
  let f := R.entryFrame t.src t.start
  let st : Strand SourcePt := { id := [], frames := [f] }
  match execRow st.reach (Code.rowAt (R.code t.src) f.point f.act) (R.startOf t.src t.start).store [] with
  | .ok _ _ (.host ..) | .ok _ _ (.input ..) => false
  | .ok .. => true
  | _ => false

/-- acceptance, the entry's checks, StartFormed's checks without the walks,
the walks, an unsupplied entry point and an ordinary first row -/
def original (t : Trial) : List Bool :=
  let r := parts t
  let prog := r.calls.points.bodies.prog
  let consts := OwnProgram.constants prog (Code.consts ((R t.src).code t.src))
  [checksPass (R t.src) t.src, SafetyControls.entryChecked (R t.src) t.src t.start,
   prog[0]?.any fun b => OwnFixture.EntryStartTesting.startCheck r.calls.cells b t.start t.callerTy t.objectTy consts,
   (((R t.src).layout t.src).supplied ((R t.src).entryFrame t.src t.start).point).isNone, localRow t]

/-- whether every selector is backed, and whether no entry write covers one -/
def wanted (t : Trial) : Bool × Bool :=
  let m := (R t.src).startOf t.src t.start
  let ks := t.start.args.flatMap (·.2.selectors)
  (ks.all fun q => selectorBacked (m.store.get? q), ks.all fun q => (written t m).all fun p => !p.covers q)

def stopName (t : Trial) (m : Machine SourcePt) : String :=
  match stepStrand ((R t.src).code t.src) {} m [] with
  | .stop (.stuck why) => "stuck " ++ why
  | .stop .ended => "ended"
  | .stop _ => "waits"
  | _ => "steps"

def run (t : Trial) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => m :: match stepBy ((R t.src).code t.src) {} m [] with
    | some u => run t n u
    | none => []

def bindingName : Root → String
  | .binding _ x => x
  | _ => "other"

/-- each machine's next step, and the references its history has bound, with
whether REF-2 reads them as valid there -/
def seen (t : Trial) :=
  (run t 12 ((R t.src).startOf t.src t.start)).map fun m =>
    (stopName t m, m.ended.isSome, (ValidityDigest.ofTrace m.trace).map fun x => (bindingName x.root, x.valid))

def paired (xs : List (String × Held)) : List (String × Held) :=
  xs ++ xs.map fun x => (entryName x.1, x.2)

/-- `stale` writes `keys` between forming `length` and reading it. The caller
selected `entries` by the set `at_`. -/
def selected (at_ : String) : Trial where
  src := Review2173.stale
  start :=
    { caller := [("table", .emptyMap 0), ("sel", noKeys.owned), ("spare", noKeys.owned)]
      args := paired [("entries", (Sel.entries (here "table") noKeys).capture [here at_]), ("keys", .ref (here "sel"))] }
  callerTy x := if x == "table" then .prelude "ConcurrentHashMap" [.u8] else keySet

def slotOf (occupied : Bool) : Owned :=
  if occupied then OwnFixture.storage 1 1 0 [some noKeys.owned] else OwnFixture.storage 0 1 0 [none]

/-- `reference` returns `a^`. The dependency names a slot of the caller's. -/
def slot (occupied : Bool) : Trial where
  src := reference
  start :=
    { caller := [("x", .int 64 false 7), ("sets", slotOf occupied)]
      args := paired [("a", .ref (here "x") [(here "sets").below [Layout.slots, 0]])] }
  callerTy x := if x == "sets" then .prelude "Slots" [keySet] else .u64

def shared : Ty := .prelude "Shared" [.u64]
def nullary := bundle "fn main() -> result: u64 pure {\n  return 0_u64;\n}\n"

/-- The caller alone keeps a frozen object, of a number or of a shared handle. -/
def retained (hidden : Bool) : Trial :=
  let r := project (inputs nullary none 64) nullary
  let inner : StartObject := ⟨.shared, 1, .int 64 false 7, releaseWalk r.calls.cells Ty.u64⟩
  let outer : StartObject := if hidden then ⟨.frozen, 1, .handle ([], 0), releaseWalk r.calls.cells shared⟩
    else ⟨.frozen, 1, .int 64 false 7, releaseWalk r.calls.cells Ty.u64⟩
  { src := nullary
    start := { caller := [("k", .handle ([], if hidden then 1 else 0))]
               objects := if hidden then [inner, outer] else [outer] }
    callerTy := fun _ => .prelude "Frozen" [if hidden then shared else .u64]
    objectTy := fun i => if hidden && i == 1 then shared else .u64 }

def hides (t : Trial) : Bool :=
  let m := (R t.src).startOf t.src t.start
  t.start.objects.any fun o => o.kind == .frozen && m.holdsShared (.owned o.value)

#eval IO.println s!"GAP selected {["sel", "spare"].map fun x => (original (selected x), wanted (selected x))}"
#eval IO.println s!"GAP runs {["sel", "spare"].map fun x => seen (selected x)}"
#eval IO.println s!"GAP slot {[true, false].map fun x => (original (slot x), wanted (slot x))}"
#eval IO.println s!"GAP slotruns {[true, false].map fun x => seen (slot x)}"
#eval IO.println s!"GAP retained {[false, true].map fun x => (original (retained x), hides (retained x))}"
#eval IO.println s!"GAP retainedruns {[false, true].map fun x => seen (retained x)}"

end EntryGap
