import Fixtures.BodyReturns
import Fixtures.RowCover
import Fixtures.States
import Whitefoot.CallProof.Unopened
import Whitefoot.DescribeProof.HeldReferences.WritePaths
import Whitefoot.DescribeProof.PointEdges
import Whitefoot.DescribeProof.Returns.Restore
import Whitefoot.DescribeProof.Returns.Typed
import Whitefoot.DescribeProof.Returns.Written
import Whitefoot.DescribeProof.WaysKept.Paths

/-!
# The caller's store while a function writes a window and when it returns

Read the outer call's row once in the store the callee began in. At every
turn reconstruct the caller's window from its initial value, taking just
the covered words and slots from the machine. At the return compare all the
caller's roots (`BodyKept.kept`), before the control writes the results.
-/

namespace ReturnedStores

open Kernel ArgumentRuns
open Probe (Pt v)
open Probe.Calls (ent)
open OwnFixture (u)
open ViewsFixture (par rd wr refP fnName bnd callTo)

/-- All these windows have eight slots. An empty slot is compared too. -/
def parts (w : Place) : List Place :=
  [lenOfWindow w, w.below [Layout.cap], w.below [Layout.head]] ++ (List.range 8).map (slot w)

def returning (x : Case) (steps : List Taken) (act : ActId) : Option (Nat × Strand Pt × Store) :=
  steps.zipIdx.findSome? fun (t, i) => do
    let (st, f) ← t.frame?
    guard (f.act == act)
    let .ok store _ (.ret _) := execRow st.reach (Code.rowAt x.rows f.point f.act) t.before.store [] | none
    return (i, st, store)

/-- Compare the window at every turn, then all the kept roots at the end.
A missing call, missing return or failed store update gives no verdict. -/
def compareRun (x : Case) (steps : List Taken) (skipPart : Place → Place → Bool) : Option (Bool × Bool) := do
  let h := Run.of steps
  let b ← h.begun.head?
  let w := v b.frame.act "a"
  let (last, st, store) ← returning x steps b.act
  let written := (parts w).filter fun p =>
    x.rowCovers h last b.act b.after.store true p && !skipPart w p
  let take := fun (s : Store) => written.foldlM (fun (t : Store) p => t.put p (s.get? p)) b.after.store
  let through ← ((h.machines.take (last + 1)).drop b.index).mapM fun m => do
    let taken ← take m.store
    return sameHeld (taken.get? w) (m.store.get? w)
  let taken ← take store
  return (through.all id, BodyReturns.keptB st.id st.holding b.act store taken)

/-- The control reads the same execution with one group of writes left out. -/
def check (label : String) (x : Case) (skipPart : Place → Place → Bool) (atEnd : Bool := false) : IO Unit := do
  let runs := x.runs
  StartedArguments.expect label (runs.map fun h => compareRun x h (fun _ _ => false)) [some (true, true)]
  StartedArguments.expect (label ++ " with a narrower row") (runs.map fun h => compareRun x h skipPart)
    [some (false, atEnd)]

/-- Both calls write through the same reference. The nested call writes the
slot the outer one just appended. `last` in the outer call's entry store would
only cover slots zero through three. -/
def nestedLast : Case :=
  let x := oneArg slots4.ty slots4.held [writesLen, writesNext, writesLast]
    [node [1] (appends (par "w")), (callTo 2 [.ref [par "w"]], [2], []), finished]
    [into "w" fun w => appendTo w (goTo (1, 1)),
      into "w" fun w => call 2 [("w", .ref w)] (1, 2), leave]
  { x with
    prog := x.prog ++ [{
      name := fnName 2
      boundary := bnd [refP "w" slots4.ty] [ent .reads "w" [.measure "len"], writesLast]
      body := bodyOf [node [1] [rd (lenPath (par "w")), wr (partPath (par "w") .last)], finished] }]
    roots := x.roots ++ [[(.refParam "w", slots4.ty)]]
    code := x.code ++ [[into "w" fun w => .read (lenOfWindow w) fun n =>
      .write (slot w (OwnFixture.natOf n - 1)) (.owned (u 9)) (goTo (2, 1)), leave]] }

/-- Two successive appends and a removal. Comparing just the final store
would miss that a second free slot became occupied. -/
def twiceThenTake : Case :=
  oneArg slots4.ty slots4.held [writesNext, writesLast, writesLen]
    [node [1] (appends (par "w")), node [2] (appends (par "w")), node [3] (takes (par "w")), finished]
    [into "w" fun w => appendTo w (goTo (1, 1)), into "w" fun w => appendTo w (goTo (1, 2)),
      into "w" fun w => takeFrom w (goTo (1, 3)), leave]

#eval check "nested append" passedOn (fun w p => p == slot w 4)
#eval check "nested write through last" nestedLast (fun w p => p == slot w 4)
#eval check "the second free slot" twiceThenTake (fun w p => p == slot w 5) true

/-- An indexed write to the new first element after a removal. In the ring
the old first slot was six, and in the linear window it was zero. -/
def writeFirst (x : Case) (k : Nat) (row : EffRow) : Case :=
  let code := x.code.zipIdx.map fun (rows, i) =>
    if i == 1 then rows.set 1 (into "w" fun w => .write (slot w k) (.owned (u 9)) (goTo (1, 2))) else rows
  let prog := x.prog.zipIdx.map fun (f, i) =>
    if i == 1 then { f with
      boundary := { f.boundary with row }
      body := bodyOf [node [1] (row.map fun e => wr (par "w" e.steps)), node [2] [wr (elem "zero")], finished] }
    else f
  { x with code, prog }

#eval check "ring after take_front" (writeFirst takesFrontWhole 7 [writesAll])
  (fun w p => p == slot w 7)
#eval check "slots after remove_at" (writeFirst removesFirst 0 [ent .writes "w" [.part .filled], writesLen])
  (fun w p => p == slot w 1)

/-- `f(x, w)`, called with `x` at the element 3 of `w`, writes through `x` and then
appends to `w`. Each reference reaches a part the other's entries do not name. -/
def overlapping : Case :=
  pairWith slots4
    { name := fnName 1
      boundary := bnd [refP "x" "u64", refP "w" slots4.ty] (ent .writes "x" [] :: appendRow)
      body := bodyOf [node [1] [wr (par "x")], node [2] (appends (par "w")), finished] }
    [into "x" fun x => .write x (.owned (u 9)) (goTo (1, 1)), into "w" fun w => appendTo w (goTo (1, 2)), leave]

#eval check "a write through the reference into the window" overlapping (fun w p => p == slot w 3)
#eval check "an append beside that reference" overlapping (fun w p => p == slot w 4)

/-! `RowCovers` asks no bound of a path. A function whose row writes `w[j]` can be
called with `j` at the length: the row then covers a free slot in the store the
function begins in, though the function may only compare `j` with the length and
write nothing. So a write is listed for the caller by an entry that stands
(`StandsUnderRow`), and `WritesStandAtEntry` asks for one only where the function
writes. -/

/-- The writes entry `e` stands in `S` and leads over `d` (`StandsUnderRow`). -/
def entryStands (o : OverlapAt OwnFixture.T) (S : Store) (act : ActId) (e : Entry) (d : Place) : Bool :=
  match o.resolve ⟨.refParam e.root, e.steps⟩, rootSel S act (.refParam e.root) with
  | some (.path q), some x =>
    let ts := stepsDuringCall q.steps
    let lead := fun us => if stepsHeld o.tc values S x us then walkFrom o.tc values S (some x) us else none
    let tagged := (List.range ts.length).all fun n =>
      match walkFrom o.tc values S (some x) (ts.take n), ts[n]? with
      | some (.one c), some (.payload k _) => (ownedAt S c).any (·.tag? == some k)
      | _, _ => true
    let cut := match ts.getLast? with
      | some (.range t lo hi) => (lead ts.dropLast).bind (·.rangeBelow o.tc S t (values lo) (values hi))
      | _ => none
    tagged && ((lead ts).any (·.places.any (·.covers d)) || cut.any (·.places.any (·.covers d)))
  | _, _ => false

/-- The machine in which the first call's function first runs, with what its row says
of a place there: whether it covers it, and whether an entry stands over it. -/
def atFirst (x : Case) (steps : List Taken) : Option (Run × Beginning × (Place → Bool × Bool)) := do
  let h := Run.of steps
  let b ← h.begun.head?
  let e ← h.first b
  let m ← h.machines[e]?
  let stands := fun d => (running m).any fun (_, fr) => fr.act == b.act &&
    (x.nodeAt fr.point).any fun (fn, i, f, _) => f.boundary.row.any fun e =>
      e.cat == .writes && entryStands (x.states fn i) m.store b.act e d
  return (h, b, fun d => (x.rowCovers h h.steps.length b.act m.store true d, stands d))

/-- How many covered writes of the first call have no entry that stands
(`WritesStandAtEntry`). -/
def unstanding (x : Case) (steps : List Taken) : Option Nat := do
  let (h, b, at_) ← atFirst x steps
  return ((x.passedAccesses h).filter fun (c, y) => c.act == b.act && y.access.writes &&
    at_ y.access.place == (true, false)).length

/-- Whether the row covers slot 4, whether an entry stands over it, and how often the
execution writes it. -/
def slotAtLength (x : Case) (steps : List Taken) : Option (Bool × Bool × Nat) := do
  let (h, b, at_) ← atFirst x steps
  let q := slot (v b.frame.act "a") 4
  let (covered, stands) := at_ q
  return (covered, stands, (h.made.filter fun y => y.access.writes && y.access.place == q).length)

/-- `f(w, j)` under the row `writes(w[j])`, called with `j` at the length of `w`. -/
def indexAtLength (first : ActId → Row Pt) : Case :=
  oneArg slots4.ty slots4.held [ent .writes "w" [.index "j"]] [node [1] [wr (elem "j")], finished]
    [first, leave] (some ("j", 4))

/-- It writes nothing, as where it finds `j` past the last element. -/
def testsIndex : Case := indexAtLength fun _ => goTo (1, 1)

/-- It writes the free slot. Chapter 7 refuses such a body, whose index is not in bounds. -/
def writesPast : Case := indexAtLength (into "w" fun w => .write (slot w 4) (.owned (u 9)) (goTo (1, 1)))

#eval StartedArguments.expect "a covered slot under no entry that stands"
  ([testsIndex, writesPast].map fun x => x.runs.map (slotAtLength x))
  [[some (true, false, 0)], [some (true, false, 1)]]
#eval StartedArguments.expect "each write stands under the row at entry"
  ([passedOn, nestedLast, twiceThenTake, writeFirst takesFrontWhole 7 [writesAll],
    writeFirst removesFirst 0 [ent .writes "w" [.part .filled], writesLen], overlapping, testsIndex].map fun x =>
      x.runs.map (unstanding x)) (List.replicate 7 [some 0])
#eval StartedArguments.expect "a write past the length stands under no entry" (writesPast.runs.map (unstanding writesPast))
  [some 1]

/-- The callee enters an atomic statement and drops the last handle.
The released object really did change. Counting it as still held, or
changing the caller's binding beside it, must fail the comparison. -/
def released (steps : List Taken) : Option (Bool × Bool × Bool) := do
  let h := Run.of steps
  let b ← h.begun.head?
  let (last, st, store) ← returning guarded steps b.act
  let o ← (h.opened guarded b.act last).head?
  let old := b.after.store
  guard ((old.root? (.state o)).isSome && (store.root? (.state o)).isNone)
  let altered := old.setRoot (v b.frame.act "a").root (some (.owned (u 99)))
  return (BodyReturns.keptB st.id st.holding b.act store old,
    BodyReturns.keptB st.id (o :: st.holding) b.act store old,
    BodyReturns.keptB st.id st.holding b.act store altered)

#eval StartedArguments.expect "only the callee opened the released state"
  (guarded.runs.map released) [some (true, false, false)]

/-- Chapter 7 admits an assignment for this body. Changing only the
declaration in chapter 9 must make that assignment impossible. -/
private def atomicBody : Body String :=
  { params := [("h", "Shared", .own)], locals := [("s", "u64", .ref)]
    nodes := [OwnFixture.nd [.atomicBegin "s" (OwnFixture.B "h") {}] [1],
      OwnFixture.nd [.atomicEnd "s"] [2], OwnFixture.nd [.ret [] none] []] }

private def declaration (waits : Bool) : Fn String Probe.Calls.Clause :=
  { name := "open", boundary := { bnd [ViewsFixture.valP "h" "Shared"] [] with waits }
    body := bodyOf [node [1], node [2], finished] }

private def names : ViewMap := ⟨fun _ => "open", fun _ j => j⟩

example : CallProof.WaitsDeclared [atomicBody] [declaration true] names := by
  refine ⟨fun _ => true, by decide, ?_⟩
  intro k f hf
  change some (declaration true) = some f at hf
  obtain rfl := Option.some.inj hf
  rfl

example : ¬ CallProof.WaitsDeclared [atomicBody] [declaration false] names := by
  rintro ⟨waits, formed, agrees⟩
  have no : waits 0 = false := agrees 0 (declaration false) rfl
  have yes := formed.begin_waits (fn := 0) (b := atomicBody) (node := OwnFixture.nd
    [.atomicBegin "s" (OwnFixture.B "h") {}] [1]) (e := .atomicBegin "s" (OwnFixture.B "h") {})
    rfl List.mem_cons_self List.mem_cons_self rfl
  exact Bool.false_ne_true (no.symm.trans yes)

/-! A write beside the field an in-place assignment moved. The two
comparisons distinguish a lost write from an early assignment. -/
namespace Beside

def pair : Store :=
  { roots := [(BodyReturns.other "p", .owned (OwnFixture.strct [u 8, u 2]))], acts := [([], 0)] }

def count : Place := ⟨BodyReturns.other "p", [0]⟩
def token : Place := ⟨BodyReturns.other "p", [1]⟩

def compare : Option (List (Bool × Bool)) := do
  let before := pair.emptied [token]
  guard ((before.get? token).isNone && (pair.get? token).isSome)
  let machine ← before.put count (some (.owned (u 9)))
  let arrival ← pair.put count (some (.owned (u 9)))
  return [arrival, pair, machine].map fun b =>
    (BodyReturns.keptB [] [] ([], 1) machine (b.emptied [token]),
      sameHeld (b.get? token) (pair.get? token))

#eval StartedArguments.expect "write beside an in-place destination" compare
  (some [(true, true), (false, true), (true, false)])

example (machine : Store) (wrote : (pair.emptied [token]).put count (some (.owned (u 9))) = some machine) :
    ∃ b : Store, b.get? token = pair.get? token ∧ b.get? count = machine.get? count ∧
      StrandLocal.SameOn (KeptRoot [] [] ([], 1)) machine (b.emptied [token]) := by
  have away : ∀ d, d = count → ∀ x ∈ [token], x.overlaps d = false := by
    rintro d rfl x hx
    rw [List.mem_singleton.mp hx]
    decide
  obtain ⟨b, edits, kept⟩ := DescribeProof.Returns.restore (Z := KeptRoot [] [] ([], 1)) (a := pair)
    (t := machine) away (fun r _ => FrameStep.Edits.of_put wrote ⟨count, rfl, ov_covers_refl _⟩ r)
  refine ⟨b, CallProof.KeptOutside.apart edits trivial ?_, DescribeProof.place_of_emptied kept ?_ (away _ rfl), kept⟩
  · rintro d rfl
    decide
  · exact (BodyReturns.keptRootB_iff (r := count.root)).mp (by decide)

/-- A change beside the one place a call selected is no edit of that call, and
neither is a change to the shape of the value that holds the place [EFF-2]. -/
private def reshaped : Store :=
  { pair with roots := [(BodyReturns.other "p", .owned (.agg false 1 (Parts.ofList [some (u 8), some (u 2)])))] }

private def tagOf : Option Held → Option Nat
  | some (.owned (.agg _ tag _)) => some tag
  | _ => none

private theorem head_tag {a b : Option Held} (same : RowKept.SameHead a b) : tagOf a = tagOf b := by
  cases same <;> rfl

example : CallProof.KeptOutside (fun _ => True) (· = token) pair (pair.emptied [token]) := by
  intro r _
  exact FrameStep.Edits.of_put (p := token) (w := none) rfl ⟨token, rfl, ov_covers_refl _⟩ r

example : ¬ CallProof.KeptOutside (fun _ => True) (· = count) pair (pair.emptied [token]) := by
  intro kept
  exact absurd (kept.apart (q := token) trivial (by rintro d rfl; decide)) (by decide)

example : ¬ CallProof.KeptOutside (fun _ => True) (· = count) pair reshaped := by
  intro kept
  have same := kept.head (q := ⟨count.root, []⟩) trivial (by rintro d rfl; decide)
  exact absurd (head_tag same) (by decide)

#guard ancestorsKept [("p", count)] pair (pair.emptied [token]) ("p", count)
#guard !ancestorsKept [("p", count)] pair reshaped ("p", count)

/-- An empty range has no target to check. Its base and the key set
that selected it are still needed, even at the place itself. -/
private def emptyRange : Held := .range count.run [] [token]

example : heldPlaces emptyRange = [] ∧ WaysKept.HeadsKept pair pair emptyRange :=
  ⟨rfl, fun _ _ _ _ => .same _⟩

example : ¬ WaysKept.HeadsKept pair (pair.emptied [count]) emptyRange := by
  intro heads
  have same := heads count count (ov_covers_refl count) (.inr (by decide))
  exact absurd same.present (by decide)

example : ¬ WaysKept.HeadsKept pair (pair.emptied [token]) emptyRange := by
  intro heads
  have same := heads token token (ov_covers_refl token) (.inr (by decide))
  exact absurd same.present (by decide)

section RangeCopy

open DescribeProof.HeldReferences StateProbe

private def arrayTy := RelProbe.T.arr RelProbe.u64
private def viewTy := RelProbe.T.projection RelProbe.u64
private def container : Place := ⟨BodyReturns.other "p", []⟩

/-- Empty runs retain an element type, even when no slot can be read. -/
example : ReferentThere stSetting pair arrayTy emptyRange := by
  have entered : captureTyped stSetting arrayTy (some .contiguous) pair count emptyRange = true := by
    decide +kernel
  have now : ReferentThere stSetting pair viewTy (.range count.run [] []) :=
    ⟨_, rfl, List.nodup_nil, by simp, RelProbe.u64, rfl, by simp⟩
  exact (range_copy entered (show stSetting.element arrayTy = stSetting.element viewTy from rfl) now).2

/-- Even an arbitrary later store suffices for the empty capture. -/
example (later : Store) : ReferentThere stSetting later arrayTy emptyRange :=
  empty_range_there (show captureTyped stSetting arrayTy (some .contiguous) pair count
    (.range count.run [] [token]) = true by decide +kernel)

/-- The selector supports validity. Only the captured element
needs a typed value in the current store. -/
example : ReferentThere stSetting pair arrayTy (.range container.run [count] [token]) := by
  have entered : captureTyped stSetting arrayTy (some .contiguous) pair container
      (.range container.run [count] [token]) = true := by decide +kernel
  have now : ReferentThere stSetting pair viewTy (.range container.run [count] []) := by
    refine ⟨_, rfl, by simp, ?_, RelProbe.u64, rfl, ?_⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      decide
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨u 8, rfl, by decide +kernel⟩
  exact (range_copy entered (show stSetting.element arrayTy = stSetting.element viewTy from rfl) now).2

example : ¬ ReferentThere stSetting (pair.emptied [count]) arrayTy (.range container.run [count] [token]) := by
  rintro ⟨_, _, _, _, _, _, each⟩
  obtain ⟨w, found, _⟩ := each count List.mem_cons_self
  have gone : ownedAt (pair.emptied [count]) count = none := rfl
  rw [gone] at found
  cases found

end RangeCopy

/-! A version can fill a vacant slot. The shape includes both the tag
and the number of slots, and the path must fit even when the two
shapes are identical. -/
private def vacant (tag : Nat) : Owned := .agg false tag (Parts.ofList [some (u 8), none])

example (n : Nat) : writesAlike (OwnFixture.strct [u n, u 2]) (vacant 0) [1] = true := by
  refine DescribeProof.Returns.writes_alike ?_ ?_
  · exact StateProof.CallWrites.takes_of_alike (by decide)
  intro y hy ne
  cases y with
  | nil => rfl
  | cons i rest =>
    exact absurd (hy.eq_of_length (Nat.le_antisymm hy.length_le (Nat.succ_le_succ (Nat.zero_le _)))) ne

example : writesAlike (OwnFixture.strct [u 9, u 2]) (vacant 0) [1] = true := by decide
example : writesAlike (OwnFixture.strct [u 9, u 2]) (vacant 1) [1] = false := by decide
example : writesAlike (OwnFixture.strct [u 9]) (vacant 0) [0] = false := by decide
example : writesAlike (vacant 0) (vacant 0) [2] = false := by decide

/-! Clearing a field must leave the parent tag and the activation
alone. Comparing the sibling and the empty field misses both errors. -/
private def afterMove (tag : Nat) (acts : List ActId) : Store :=
  { roots := [(BodyReturns.other "p", .owned (vacant tag))], acts }

private def movedChecks (s : Store) : Bool × Bool × Bool :=
  (sameHeld (s.get? count) (pair.get? count), (s.get? token).isNone,
    BodyReturns.keptB [] [] ([], 1) s (pair.emptied [token]))

#eval StartedArguments.expect "whole root after an in-place move"
  ([afterMove 0 pair.acts, afterMove 1 pair.acts, afterMove 0 []].map movedChecks)
  [(true, true, true), (true, true, false), (true, true, false)]

example (args : List (String × Held)) :
    StrandLocal.SameOn (KeptRoot [] [] ([], 1)) (bindArgs (afterMove 0 pair.acts) ([], 1) args)
      (pair.emptied ((Control.call 0 args [token] (1 : Nat)).vacated (afterMove 0 pair.acts))) := by
  have put : pair.put token none = some (afterMove 0 pair.acts) := by rfl
  refine DescribeProof.Returns.after_arguments ?_ (fun _ => Iff.rfl)
  intro q off
  exact (PlaceFrame.put_held put (q := q) (by
    rw [off token List.mem_cons_self (StateProof.get?_put_self put)]
    decide)).symm

example : (pair.root? count.root).map Held.shape ≠
    ((afterMove 1 pair.acts).root? count.root).map Held.shape := by
  change some (HeldShape.agg false 0 2) ≠ some (HeldShape.agg false 1 2)
  intro eq
  cases eq

-- Project the store comparison from the call itself. Either change
-- would leave the sibling and the vacancy intact.
example {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {entry resume : SourcePt} {events : List RowEvent} {args : List (String × Held)}
    {t : Store} (initial : b.store = pair)
    (bad : t = afterMove 1 pair.acts ∨ t = afterMove 0 []) :
    ¬ ArgumentsGiven R src m s f st acts info a inputs t events (.call entry args [token] resume) b values := by
  intro given
  have agree := given.2.2.2.2.1
  rw [initial] at agree
  rcases bad with rfl | rfl
  · have shape := agree.2.2 ⟨count.root, []⟩ (by
      intro d mem _
      obtain rfl := List.mem_singleton.mp mem
      decide)
    change some (HeldShape.agg false 0 2) = some (HeldShape.agg false 1 2) at shape
    cases shape
  · exact (by decide : pair.acts ≠ (afterMove 0 []).acts) agree.2.1

open DescribeProof.Returns

/-- The common parent still agrees at its head, even though the caller
retains the token and the machine has vacated it. -/
example : pair.get? count = (pair.emptied [token]).get? count ∧
    ∀ z : Place, z.covers count = true → count.covers z = false →
      (pair.get? z).map Held.shape = ((pair.emptied [token]).get? z).map Held.shape := by
  refine selected_agreement (a := pair) (ps := [token]) (Z := fun _ => True) (D := fun _ => False)
    (ws := []) ⟨fun _ _ => rfl, ?_⟩ (fun _ h => by cases h) (fun _ _ => .refl)
    (fun _ h => h.elim) trivial ?_
  · rintro _ ⟨_, h⟩
    cases h
  · intro d hd
    rw [List.mem_singleton.mp hd]
    decide

example : token.overlaps token = true ∧ pair.get? token ≠ (pair.emptied [token]).get? token := by
  decide +kernel

def sparseStore (table : Sparse) : Store :=
  { roots := [(count.root, .owned (.keyed table))] }

def parent : Place := ⟨count.root, []⟩

example : SameShape (sparseStore (.nil false)) (sparseStore (.cell 0 (.full (u 9) .nil) (.nil false))) parent :=
  parent_shape (.inr ⟨.cell 0 (.full (u 9) .nil) (.nil false), .nil false, rfl, rfl, rfl⟩)

example : ¬ SameShape (sparseStore (.nil false)) (sparseStore (.nil true)) parent := by
  change some (HeldShape.map false) ≠ some (HeldShape.map true)
  intro eq
  cases eq

/-- The physical comparison and independently obtained typing must recover
the entire executable check, including the typing of lookup observations. -/
example {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {root : String} {p : Place}
    (typed : StoreTyped σ st a) (physical : StateProof.CallWrites.PhysicalApart st a root p) :
    PlaceApart st a root p true :=
  physical.place typed

end Beside

/-! The spelling of a suffix alone cannot recover the write. A field
called `next` and the next free slot have identical tokens. In an
interval, both bounds must come from the value arguments even if the
reference argument has another name in the caller. -/
namespace Substitution

private def fieldNext : RowRegion := { path := [.field "next"] }
private def slotNext : RowRegion := { path := [], selection := .window "next" }

example : fieldNext.rowTokens = slotNext.rowTokens := by decide
example : writtenAs slotNext [.part .next] = true := by decide
example : writtenAs fieldNext [.part .next] = false := by decide

private def interval : String × RowRegion := ("to", { path := [], selection := .interval "l" "h" })

example {σ : StateSetting} (info : CallInfo σ) :
    ({ info with refs := [("to", "w")], values := [("l", "i"), ("h", "j")] } : CallInfo σ).actualWrite
      id interval = some ("w", { path := [], selection := .interval "i" "j" }) := by rfl

example {σ : StateSetting} (info : CallInfo σ) :
    ({ info with refs := [("to", "w")], values := [("l", "i")] } : CallInfo σ).actualWrite
      id interval = none := by rfl

end Substitution

namespace Carried

/-! Two abstract readings of the same body. These do not assert acceptance
of a source program. The row of bump writes p.lo. Its pair must satisfy
lo ≤ hi both on entry and on return. Omitting written at entry loses
only the return clause, so comparing requirements alone misses it. -/

open StateProbe RelProbe

private def body (written : List String) : EntrySig stSetting :=
  { StateProbe.sig [("p", T.ref T.pair, true)] with
    fn := "bump"
    ctx := { params := [("p", T.ref T.pair)], written } }

private def declared : DeclaredFn stSetting :=
  { params := ["p"], contract := (body []).contract, resultTy := u64,
    ctx := (body ((stSetting.rowWrites "bump").map Prod.fst)).ctx }

example : ParameterClausesAgree (body ["p"]) declared := by
  intro x ty mem k kind
  rfl

example : (invariantPositions stSetting.toRelSetting declared.ctx).filterMap
    (carriedAt stSetting "p" .requirement) =
    (invariantPositions stSetting.toRelSetting (body []).ctx).filterMap
      (carriedAt stSetting "p" .requirement) := by rfl

example : ¬ ParameterClausesAgree (body []) declared := by
  intro same
  have lost := same "p" (T.ref T.pair) List.mem_cons_self .postcondition (.inr rfl)
  have size := congrArg List.length lost
  change 1 = 0 at size
  cases size

example {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    {d : DeclaredFn (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    (decl : (R.stateParams src).declared g.name = some d) : ParameterClausesAgree sig d :=
  h.parameterClauses g hg sig entry d decl

end Carried
end ReturnedStores

namespace Kernel.DescribeProof.Returns

/-- Freeze the old CalleesNamed.functions premise. A node at a supplied
entry refutes that premise, even when the call names the right function. -/
theorem supplied_refutes_old_functions {R : Reader} {w : Witness R} {src : SourceProgram}
    (reads : R.Reads src) (decls : DeclarationsAgree R src)
    {entry : SourcePt} {fa : Nat} (enter : w.nodeOf.node entry = some (fa, 0))
    {caller : String} {offset : Nat} {t : CallTarget}
    (there : (R.params src).target caller offset = some t) (kind : t.kind = .supplied entry) :
    ¬ (∀ (p : SourcePt) (k n : Nat), w.nodeOf.node p = some (k, n) →
      ∃ f ∈ (R.source src).fns, f.name = w.views.name k ∧ p.fn = f.name) := by
  intro old
  obtain ⟨_, mem, _, eq⟩ := old entry fa 0 enter
  obtain ⟨_, _, _, _, _, _, agrees⟩ := decls _ _ _ there
  have missing := (agrees.entered entry kind).2.2
  rw [eq, Formed.found_fn reads mem] at missing
  cases missing

end Kernel.DescribeProof.Returns
