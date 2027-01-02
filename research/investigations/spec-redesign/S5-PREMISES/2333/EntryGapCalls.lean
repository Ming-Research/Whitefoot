import Fixtures.Review2173Reading
import Whitefoot.FactsStep
import Fixtures.ProgramEntryCall
import Fixtures.EntryStartTesting
import Fixtures.SafetyControls
import Fixtures.ChapterSetting

/-! Trial for #2333: the actual program reader on starts whose write interval
is empty, on callers that would make them, and on two removals from a window. -/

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

def window : Owned := ChapterSettingCases.storage 1 4 0 [some (.int 64 false 5), none, none, none]
def windowTy : Ty := .prelude "Slots" [.u64] [.lit 4]
def num (n : Int) : Held := .owned (.int 64 false n)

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

def last (t : Trial) : String :=
  match (seen t).getLast? with
  | some x => x.1
  | none => "none"


/-! ## Removing twice beside a reference to the first slot -/

def pops (row guard : String) (body : String) := bundle ("fn main(v: &u64, w: &Slots<u64, 2>) -> result: u64 reads(v), " ++ row
  ++ "writes(w.last), writes(w.len)" ++ guard ++ " {\n" ++ body ++ "  return v^;\n}\n")
def take (x : String) := "let " ++ x ++ " = take_back(window: w);\n"
def twice := "  " ++ take "x" ++ "  " ++ take "y"
def guarded := "  if 1_u64 <= w^.len {\n    " ++ take "x" ++ "  }\n  if 1_u64 <= w^.len {\n    " ++ take "y" ++ "  }\n"
def nested := "  if 2_u64 <= w^.len {\n    " ++ take "x" ++ "    " ++ take "y" ++ "  }\n"
def withLen (g : String) := " contract {\n  requires " ++ g ++ ";\n}"

def removals : List (String × SourceProgram) := [
  ("equal", pops "" (withLen "w^.len == 2_u64") twice), ("least", pops "" (withLen "2_u64 <= w^.len") twice),
  ("once", pops "" (withLen "1_u64 <= w^.len") ("  " ++ take "x")),
  ("guarded", pops "" "" guarded), ("guardedReads", pops "reads(w.len), " "" guarded),
  ("nested", pops "" "" nested), ("nestedReads", pops "reads(w.len), " "" nested),
  ("equalGuarded", pops "" (withLen "w^.len == 2_u64") guarded),
  ("equalGuardedReads", pops "reads(w.len), " (withLen "w^.len == 2_u64") guarded)]

def pairTy : Ty := .prelude "Slots" [.u64] [.lit 2]
/-- `v` names the first slot of the window `w` names, or a binding apart. -/
def removing (src : SourceProgram) (alias_ : Bool) : Trial :=
  let v := if alias_ then (here "a").below [Layout.slots, 0] else here "b"
  { src
    start := { caller := [("a", ChapterSettingCases.storage 2 2 0 [some (.int 64 false 7), some (.int 64 false 8)]),
                 ("b", .int 64 false 7)]
               args := [("v", .ref v), ("w", .ref (here "a")), (entryName "v", .ref v), (entryName "w", .ref (here "a"))] }
    callerTy := fun x => if x == "a" then pairTy else .u64 }

def rejections (p : SourceProgram) :=
  let a := R p
  (checksPass a p, a.readable p, (callRejections (a.symbolic p) (a.derives p)).length,
    (stateRejections (a.stateParams p) (a.source p) (a.symbolic p) (a.derives p)).length,
    accepted (a.cells p) (a.answers p) (a.bodies p))

/-! ## Callers that would make the starts -/

def probe (other row : String) := "fn probe(rows: &Slots<u64, 4>, " ++ other ++ "lo: u64, hi: u64) -> result: unit " ++ row
  ++ "writes(rows[lo..hi]) contract {\n  requires lo <= hi;\n  requires hi <= rows^.len;\n"
def sized (body : String) := "fn main() -> result: unit pure {\n  let r = slots_new::<u64, 4>();\n  place_back(window: &r, value: 5_u64);\n"
  ++ body ++ "  return unit;\n}\n\n"
def aloneProbe := probe "" "" ++ "} {\n  fill(part: &rows^[lo..hi]);\n  return unit;\n}\n\n" ++ fill
def wholeProbe := probe "other: &Slots<u64, 4>, " "reads(other), " ++ "  requires 1_u64 <= other^.len;\n} {\n  fill(part: &rows^[lo..hi]);\n  let first = other^[0_u64];\n  return unit;\n}\n\n" ++ fill
def atProbe := probe "other: &Slots<u64, 4>, i: u64, " "reads(other[i]), " ++ "  requires i < other^.len;\n} {\n  fill(part: &rows^[lo..hi]);\n  let first = other^[i];\n  return unit;\n}\n\n" ++ fill

def callers : List (String × SourceProgram) := [
  ("alone00", bundle (sized "  probe(rows: &r, lo: 0_u64, hi: 0_u64);\n" ++ aloneProbe)),
  ("frozen00", bundle (sized "  let k = frozen_new::<Slots<u64, 4>>(value: move r);\n  let rows = &k.inner;\n  probe(rows: rows, lo: 0_u64, hi: 0_u64);\n" ++ aloneProbe)),
  ("frozenKept", bundle (sized "  let k = frozen_new::<Slots<u64, 4>>(value: move r);\n" ++ aloneProbe)),
  ("whole00", bundle (sized "  probe(rows: &r, other: &r, lo: 0_u64, hi: 0_u64);\n" ++ wholeProbe)),
  ("wholeApart", bundle (sized "  let s = slots_new::<u64, 4>();\n  place_back(window: &s, value: 5_u64);\n  probe(rows: &r, other: &s, lo: 0_u64, hi: 0_u64);\n" ++ wholeProbe)),
  ("at00", bundle (sized "  probe(rows: &r, other: &r, i: 0_u64, lo: 0_u64, hi: 0_u64);\n" ++ atProbe)),
  ("at01", bundle (sized "  probe(rows: &r, other: &r, i: 0_u64, lo: 0_u64, hi: 1_u64);\n" ++ atProbe))]

/-! ## A legal empty interval beside an element of the same window -/

def element := bundle ("fn main(rows: &Slots<u64, 4>, other: &Slots<u64, 4>, i: u64, lo: u64, hi: u64) -> result: u64 reads(other[i]), "
  ++ "writes(rows[lo..hi]) contract {\n  requires lo <= hi;\n  requires hi <= rows^.len;\n  requires i < other^.len;\n} {\n"
  ++ "  fill(part: &rows^[lo..hi]);\n  let first = other^[i];\n  return first;\n}\n\n" ++ fill)
def elementAt (hi : Int) : Trial :=
  { src := element
    start := { caller := [("a", window)]
               args := [("rows", .ref (here "a")), ("other", .ref (here "a")), ("i", num 0), ("lo", num 0), ("hi", num hi),
                 (entryName "rows", .ref (here "a")), (entryName "other", .ref (here "a"))] }
    callerTy := fun _ => windowTy }

/-! ## A frozen one-word cell only the caller keeps -/

def nullary := bundle "fn main() -> result: u64 pure {\n  return 0_u64;\n}\n"
def cellTy : Ty := .prelude "DecisionCell" []
def frozenCell : Trial :=
  let r := parts { src := nullary, start := {} }
  { src := nullary
    start := { caller := [("k", .handle ([], 1))]
               objects := [⟨.word, 1, .agg false 0 .nil, releaseWalk r.calls.cells (.prelude "DecisionState" [])⟩,
                 ⟨.frozen, 1, .handle ([], 0), releaseWalk r.calls.cells cellTy⟩] }
    callerTy := fun _ => .prelude "Frozen" [cellTy]
    objectTy := fun i => if i == 1 then cellTy else .prelude "DecisionState" [] }

def judged (t : Trial) := (original t, entryParts t, separate t, last t, factProblems t)

#eval IO.println s!"GAP6 removals {removals.map fun (n, p) => (n, rejections p)}"
#eval IO.println s!"GAP6 callers {callers.map fun (n, p) => (n, rejections p)}"
#eval IO.println s!"GAP6 element {rejections element} {[0, 1].map fun h => (h, judged (elementAt h))}"
#eval IO.println s!"GAP6 cell {judged frozenCell}"
#eval IO.println s!"GAP6 starts {(removals.filter fun x => checksPass (R x.2) x.2 || x.1 == "equal").map fun (n, p) => (n, judged (removing p true), judged (removing p false))}"

end EntryGap
