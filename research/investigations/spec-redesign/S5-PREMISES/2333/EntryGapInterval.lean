import Fixtures.Review2173Reading
import Whitefoot.FactsStep
import Fixtures.ProgramEntryCall
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls
import Fixtures.ChapterSetting

/-! Trial for #2333: the actual program reader on starts whose write interval
is empty, over one window that two references name or that is frozen. -/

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
  (run t 40 ((R t.src).startOf t.src t.start)).map fun m =>
    (stopName t m, m.ended.isSome, (ValidityDigest.ofTrace m.trace).map fun x => (bindingName x.root, x.valid))

def paired (xs : List (String × Held)) : List (String × Held) :=
  xs ++ xs.map fun x => (entryName x.1, x.2)


def fill := "fn fill(part: &[u64]) -> result: unit writes(part) {
  for (k in 0_u64..part^.len) {
    set part^[k] = 9_u64;
  }
  return unit;
}
"

def contract (more : String) := "writes(rows[lo..hi]) contract {\n  requires lo <= hi;\n  requires hi <= rows^.len;\n" ++ more
  ++ "} {\n  fill(part: &rows^[lo..hi]);\n"

/-- One window parameter, written over `lo..hi`. -/
def alone := bundle ("fn main(rows: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 " ++ contract ""
  ++ "  return 0_u64;\n}\n\n" ++ fill)

/-- A second window parameter whose first element is read. -/
def beside := bundle ("fn main(rows: &Slots<u64, 4>, other: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(other), "
  ++ contract "  requires 1_u64 <= other^.len;\n" ++ "  let first = other^[0_u64];\n  return first;\n}\n\n" ++ fill)

def sources : List (String × SourceProgram) := [("alone", alone), ("beside", beside)]

def window : Owned := ChapterSettingCases.storage 1 4 0 [some (.int 64 false 5), none, none, none]
def windowTy : Ty := .prelude "Slots" [.u64] [.lit 4]
def num (n : Int) : Held := .owned (.int 64 false n)

/-- `rows` names a window of the caller's, or the frozen one the caller holds. -/
def oneWindow (src : SourceProgram) (frozen : Bool) (hi : Int) : Trial :=
  let r := parts { src, start := {} }
  let at_ : Place := if frozen then ⟨.frozen ([], 0), []⟩ else here "a"
  { src
    start := { caller := if frozen then [("k", .handle ([], 0))] else [("a", window)]
               objects := if frozen then [⟨.frozen, 1, window, releaseWalk r.calls.cells windowTy⟩] else []
               args := [("rows", .ref at_), ("lo", num 0), ("hi", num hi), (entryName "rows", .ref at_)] }
    callerTy := fun _ => if frozen then .prelude "Frozen" [windowTy] else windowTy
    objectTy := fun _ => windowTy }

/-- `rows` and `other` name one window, or two. -/
def twoWindows (src : SourceProgram) (one : Bool) (hi : Int) : Trial :=
  let b := if one then "a" else "b"
  { src
    start := { caller := [("a", window), ("b", window)]
               args := [("rows", .ref (here "a")), ("other", .ref (here b)), ("lo", num 0), ("hi", num hi),
                 (entryName "rows", .ref (here "a")), (entryName "other", .ref (here b))] }
    callerTy := fun _ => windowTy }

/-- whether the row's paths of two parameters are apart, and whether no place
the row writes has a frozen root -/
def separate (t : Trial) : Bool × Bool :=
  let m := (R t.src).startOf t.src t.start
  (((parts t).calls.points.bodies.prog[0]?).any fun b => rowsApartHeld m.store b t.start.act,
   (written t m).all fun p => match p.root with | .frozen _ => false | _ => true)

/-- what the check of the recorded facts finds at each ready arrival of the run,
on the reader's own symbolic code, derivation and history -/
def factProblems (t : Trial) : Nat × List String :=
  let A := R t.src
  let F : FactsSpec (A.setting t.src) :=
    { src := A.source t.src, sym := A.symbolic t.src, derives := A.derives t.src, hist := A.history t.src
      referent := referentBinding }
  match run t 40 (A.startOf t.src t.start) with
  | [] => (0, [])
  | m :: rest =>
    let ms := rest.filter fun m => m.ended.isNone
    let k := ms.foldl (factsStep F) (factsStart F m)
    (ms.length + 1, k.problems.map fun p => s!"{p.point.pos}: {p.text}")

/-- the entry's checks other than its requirements, the number of these, the
comparison alone, and the writes at no constant and in no frozen object -/
def entryParts (t : Trial) : Bool × Nat × Bool × Bool :=
  match (R t.src).entrySig t.src with
  | none => (false, 0, false, false)
  | some sig =>
    let a := SafetyControls.arrivalOf (R t.src) t.src t.start
    let bare := { sig with contract := { sig.contract with requires := [] } }
    (SafetyControls.meetsChecked bare t.start.args a, sig.contract.requires.length,
     comparedApart ((R t.src).setting t.src) sig a.entry (entryFrame ((R t.src).setting t.src) sig a).roots,
     SafetyControls.writesChecked sig a)

def trials : List (Bool × Int) := [(true, 0), (true, 1), (false, 0), (false, 1)]

def last (t : Trial) : String :=
  match (seen t).getLast? with
  | some x => x.1
  | none => "none"

#eval IO.println s!"GAP5 sources {sources.map fun (n, p) => (n, checksPass (R p) p)}"
#eval IO.println s!"GAP5 one {trials.map fun (f, h) => let t := oneWindow alone f h; (f, h, original t, entryParts t, separate t)}"
#eval IO.println s!"GAP5 two {trials.map fun (o, h) => let t := twoWindows beside o h; (o, h, original t, entryParts t, separate t)}"
#eval IO.println s!"GAP5 runs {trials.map fun (o, h) => (last (oneWindow alone o h), last (twoWindows beside o h))}"
#eval IO.println s!"GAP5 facts {trials.map fun (o, h) => (factProblems (oneWindow alone o h), factProblems (twoWindows beside o h))}"

end EntryGap
