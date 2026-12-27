import Fixtures.FirstCaseReferences
import Fixtures.OwnershipTesting

/-!
# The check of the table of the reference variables that hold a run

`referencesFormed` takes the right table of a program in which each kind of
event that binds or passes a reference occurs, and refuses it with any one
entry changed (`eachEntryMatters`). Among the variables is one declared with
an array's type that a slice of an array is bound to: its declared type does
not say that it holds a run, so the table is checked where the slice is formed.

`ReferencesKinded` is false of the first concurrent case with a table that
says of its atomic statement's binding that it holds a run
(`first_refuses`), as the check says of that table.
-/

set_option Elab.async false

namespace Probe.ReferenceRuns

open Kernel

private def at_ (x : String) (steps : List (StepR String)) : RPlace String := ⟨.binding x, steps⟩

/-- `f` forms a reference of each kind, and passes them to `g`, once in a call
and once in an update, whose target is `g`'s first parameter. `g` calls itself
with a part of its run. -/
def bodies : OwnProgram String := [
  { params := [("given", "Slice<u64>", .ref)]
    locals := [("v", "Array<u64>", .own), ("h", "Shared<u64>", .own), ("m", "Map<u64>", .own), ("ks", "Keys", .own),
      ("one", "u64", .ref), ("run", "Array<u64>", .ref), ("part", "Slice<u64>", .ref), ("again", "Array<u64>", .ref),
      ("entries", "Entries<u64>", .ref), ("payload", "u64", .ref), ("state", "u64", .ref)]
    nodes := [
      { evs := [.formRef "one" (at_ "v" [.index "Array<u64>" 0])], succ := [1] },
      { evs := [.formRef "run" (at_ "v" [.range "Array<u64>" 0 2])], succ := [2] },
      { evs := [.formRange "part" (at_ "run" [.deref]) 0 1], succ := [3] },
      { evs := [.formRef "again" (at_ "part" [.deref])], succ := [4] },
      { evs := [.formEntries "entries" (at_ "m" []) (at_ "ks" []) 0], succ := [5] },
      { evs := [.selectRef (at_ "one" [.deref]) 1 [("payload", 0)]], succ := [6] },
      { evs := [.atomicBegin "state" (at_ "h" []) []], succ := [7] },
      { evs := [.call 1 [.own (.use (at_ "v" []) .bare), .ref (at_ "again" [.deref]), .ref (at_ "one" [.deref])] [] []
          false], succ := [8] },
      { evs := [.update (at_ "v" []) 1 [.ref (at_ "v" [.segAll "Array<u64>"]), .ref (at_ "payload" [.deref])] []],
        succ := [9] },
      { evs := [.call 2 [.ref (at_ "entries" [.deref])] [] [] false] }] },
  { params := [("n", "Array<u64>", .own), ("slice", "Slice<u64>", .ref), ("cell", "u64", .ref)]
    nodes := [
      { evs := [.call 1 [.own (.use (at_ "n" []) .bare), .ref (at_ "slice" [.deref, .range "Slice<u64>" 0 1]),
          .ref (at_ "cell" [.deref])] [] [] true] }] },
  { params := [("selected", "Entries<u64>", .ref)] }]

/-- What each reference variable holds. -/
def table : List ((Nat × String) × Option Bool) := [
  ((0, "given"), some false), ((0, "one"), none), ((0, "run"), some false), ((0, "part"), some false),
  ((0, "again"), some false), ((0, "entries"), some true), ((0, "payload"), none), ((0, "state"), none),
  ((1, "slice"), some false), ((1, "cell"), none), ((2, "selected"), some true)]

def runsOf (t : List ((Nat × String) × Option Bool)) (fn : Nat) (x : String) : Option Bool :=
  (t.lookup (fn, x)).join

/-- The entry starts with a run of no element. -/
def start : List (String × Held) := [("given", .range (Place.run (Place.binding ([], 0) "v")) [] [])]

def ok (t : List ((Nat × String) × Option Bool)) : Bool := referencesFormed bodies (runsOf t) start

/-- Whether the check refuses the table with any entry given another value. -/
def eachEntryMatters : Bool :=
  table.all fun (key, right) => [none, some false, some true].all fun other =>
    ok ((key, other) :: table) == (other == right)

#guard ok table
#guard eachEntryMatters

-- What the entry starts with is among what is checked.
#guard !referencesFormed bodies (runsOf table) [("given", .ref (Place.binding ([], 0) "v") [])]

/-! ## Kinds at calls and updates [REF-1, REF-4, FN-1, OP-12] -/

-- After a pop the self-tail call passes a page of one slot. Its temporary
-- has the kind of parameter s, while the preceding one holds p itself [FN-10].
private def tailKinds (fn : Nat) (x : String) : Option Bool :=
  if fn == 1 && x == "s" then some false else none

#guard
  let b := (OwnTesting.tailPageAfterPop true).prog.getD 1 {}
  bindingKind b (tailKinds 1) (tempName "arg" 1) == some .ref &&
    bindingKind b (tailKinds 1) (tempName "arg" 2) == some (.run false)

#guard referencesFormed (OwnTesting.tailPageAfterPop true).prog tailKinds []

/-- In the programs of `OwnershipTesting`, the caller binds a page to `s`
and passes a page to `part`, directly or through `s`. Each program has just
one call site for `part`, so the ordinary call and the update must each
check it even when the other is absent. -/
private def pageKinds (part : Option Bool) (fn : Nat) (x : String) : Option Bool :=
  if fn == 0 && x == "s" then some false
  else if fn == 1 && x == "part" then part
  else none

#guard [false, true].all fun update =>
  [OwnTesting.directPageArg update, OwnTesting.capturedPageArg update false].all fun l =>
    referencesFormed l.prog (pageKinds (some false)) [] &&
    !referencesFormed l.prog (pageKinds none) [] &&
    !referencesFormed l.prog (pageKinds (some true)) []

-- The selected segment has one element. The callee still receives a run.
#guard referencesFormed OwnTesting.SegmentCall.program.prog
  (fun fn x => if fn == 1 && x == "p" then some false else none) []
#guard !referencesFormed OwnTesting.SegmentCall.program.prog (fun _ _ => none) []

/-- The entry receives selected entries. Its callee's `es` is the single
entry at offset zero, and `n` names the selection's length [TYPE-12, OP-4].
The shared spelling must be looked up in the right function. -/
private def projections : OwnProgram String := [
  { params := [("es", "Entries<u8>", .ref)]
    nodes := [{ evs := [.call 1 [.ref (at_ "es" [.deref, .index "Entries<u8>" 0]),
      .ref (at_ "es" [.deref, .measure Layout.len])] [] [] false] }] },
  { params := [("es", "Option<u8>", .ref), ("n", "u64", .ref)] }]

private def projected (first second : Option Bool) : Bool :=
  let m := Place.binding ([], 0) "map"
  let keys := Place.binding ([], 0) "keys"
  referencesFormed projections (fun fn x => if fn == 0 then some true else if x == "es" then first else second)
    [("es", .range m.keyedBase [m.entry [97]] [keys])]

#guard projected none none
#guard !projected (some true) none
#guard !projected none (some false)

-- Empty selections keep the kind of their base even with no element to inspect.
#guard
  let m := Place.binding ([], 0) "map"
  let emptyEntries := [("es", Held.range m.keyedBase [] [Place.binding ([], 0) "keys"])]
  let prog : OwnProgram String := [{ params := [("es", "Entries<u8>", .ref)] }]
  referencesFormed prog (fun _ _ => some true) emptyEntries &&
    !referencesFormed prog (fun _ _ => some false) emptyEntries

/-! ## A run that a wrong table is false of -/

section
variable {C P T : Type} [Code C P] [DecidableEq T]

/-- Whether the reference variable `x` of strand `s`'s innermost frame holds a
reference to one place while the strand owes nothing, though `runs` says it
holds a run. -/
def misdescribed (R : Realized C P T) (runs : Nat → String → Option Bool) (s : StrandId) (x : String) (m : Machine P) :
    Bool :=
  m.ended.isNone && match m.strand? s with
  | none => false
  | some st => st.pending.isEmpty && match st.frames with
    | [] => false
    | f :: _ => match R.nodeOf f.point with
      | none => false
      | some (fn, _) => match R.prog[fn]? with
        | none => false
        | some b => bindingKind b (runs fn) x == some (.run false) && match m.store.root? (.binding f.act x) with
          | some (.ref _ _) => true
          | _ => false

theorem not_kinded {R : Realized C P T} {runs : Nat → String → Option Bool} {s : StrandId} {x : String} {m : Machine P}
    (reach : Reaches R.code R.env (Machine.start R.code) m) (test : misdescribed R runs s x m = true) :
    ¬ ReferencesKinded R runs := by
  intro all
  unfold misdescribed at test
  obtain ⟨live, test⟩ := Bool.and_eq_true_iff.mp test
  split at test
  · cases test
  rename_i st found
  obtain ⟨idle, test⟩ := Bool.and_eq_true_iff.mp test
  split at test
  · cases test
  rename_i f callers frames
  split at test
  · cases test
  rename_i fn j point
  split at test
  · cases test
  rename_i b body
  obtain ⟨kind, test⟩ := Bool.and_eq_true_iff.mp test
  split at test
  · rename_i q ks get
    exact (all m s st f callers fn j b reach (Option.isNone_iff_eq_none.mp live) found (List.isEmpty_iff.mp idle) frames point
      body).1 x (.run false) (.ref q ks) (.one q) (beq_iff_eq.mp kind) (.inr ⟨false, rfl⟩) get rfl
  · cases test

end

/-- The check takes the first case's bodies with the table of no run, and
refuses the table that says of every variable that it holds one. -/
theorem first_checked : referencesFormed firstCaseBodies (fun _ _ => none)
    (Code.entryStart (P := SourcePt) firstCaseCode).args = true ∧
    referencesFormed firstCaseBodies (fun _ _ => some false)
      (Code.entryStart (P := SourcePt) firstCaseCode).args = false := by
  decide +kernel

/-- So does its run: `first_references` finds the first table true of every
interleaving, and this finds the second false of one, where the atomic
statement of `wait_until_set` has bound the state it opened. -/
theorem first_refuses : ¬ ReferencesKinded EventReads.firstRun fun _ _ => some false := by
  have found : anyWithin firstCaseCode ({} : Env).unordered
      (misdescribed EventReads.firstRun (fun _ _ => some false) [0] FirstCaseBody.waitValue) 16
      (Machine.start firstCaseCode) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  exact not_kinded reach test

end Probe.ReferenceRuns
