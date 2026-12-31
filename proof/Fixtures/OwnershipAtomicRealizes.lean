import Fixtures.OwnershipAtomic
import Fixtures.LoweringWalks
import Fixtures.InOrderRuns
import Whitefoot.WalkRealizes
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.WordsThere

/-!
# The realization test on the first case's transcription

`firstAtomic` is the first case `tests/programs/bound_context_block_end.wf`
transcribed by hand into chapter 7's bodies and lowered by the fixtures'
lowering (`OwnershipAtomic.lean`). That the code the construct table
generates for the case realizes its program is a theorem
(`firstCase_realizes`, `Whitefoot/FirstCaseRealizes.lean`), from the
kernel's walk of that code. This file keeps what the fixtures' own lowerings
take of a walk:

- the test at each machine of a lowering's walk (`realizedTest`) and what it
  gives (`realizedTest_parts`, `realizedTest_live`, `realizedTest_words`), and the creations a walk
  carries (`createdAlong`) with the test at its ends (`typedEnd`);
- the fixtures' type property table is lawful (`cells_lawful`): every
  subscript cell is injective below the capacity, a ring's slot
  `(h + i) mod c` included, a slot within capacity stays within it, no row is
  a run of segments, and no primitive type is a handle;
- the states a lowering's rows read are the analysis's (`insOf_eq`).

The guards walk the transcription with the test natively. A lowering whose
further handle is written to another binding walks true without the
realization and false with it, so the test is what refuses a step that does
not realize its node.
-/

namespace OwnFixture

open Kernel

/-- A property every row of `rows` and every default row has holds of the
row of every type. -/
private theorem row_all {p : TRow → Bool} (hd : ∀ t, p { name := t } = true) (hr : rows.all p = true)
    (t : T) : p (row t) = true := by
  unfold row
  cases h : rows.find? (·.name == t) with
  | none => exact hd t
  | some r => exact List.all_eq_true.mp hr r (List.mem_of_find?_eq_some h)

/-- No row of the table is a run of segments. -/
private theorem row_segmented (t : T) : (row t).segmented = false := by
  have h := row_all (p := fun r => !r.segmented) (fun _ => rfl) (by decide) t
  simpa using h

/-- No primitive row is a handle. -/
private theorem row_primitive_handle (t : T) (ht : (row t).primitive = true) : (row t).handle = false := by
  have h := row_all (p := fun r => !r.primitive || !r.handle) (fun _ => rfl) (by decide) t
  simpa [ht] using h

/-- No primitive row is a key set. -/
private theorem row_primitive_keySet (t : T) (ht : (row t).primitive = true) : (row t).keySet = false := by
  have h := row_all (p := fun r => !r.primitive || !r.keySet) (fun _ => rfl) (by decide) t
  simpa [ht] using h

/-- Every subscript cell of the table says distinct offsets select distinct
slots. -/
private theorem subscriptOf_injective (t : T) : (subscriptOf t).injective = true := by
  unfold subscriptOf
  split <;> rfl

/-- `a mod c` for `a` below twice `c`. -/
private theorem mod_below_twice {a c : Nat} (h2 : a < 2 * c) : a % c = if a < c then a else a - c := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A ring's slots `(h + i) mod c` of distinct offsets below `c` are
distinct. -/
private theorem ring_slot_inj {h c i k : Nat} (hi : i < c) (hk : k < c)
    (heq : (h + i) % c = (h + k) % c) : i = k := by
  have hc : 0 < c := by omega
  have hr : h % c < c := Nat.mod_lt _ hc
  rw [Nat.add_mod h i, Nat.add_mod h k, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk,
    mod_below_twice (show h % c + i < 2 * c by omega), mod_below_twice (show h % c + k < 2 * c by omega)] at heq
  generalize h % c = r at heq hr
  split at heq <;> split at heq <;> omega

/-- `c == 0` is false where some offset lies below `c`. -/
private theorem beq_zero_false {i c : Nat} (hi : i < c) : (c == 0) = false := by
  cases c with
  | zero => omega
  | succ _ => rfl

/-- Two offsets below the capacity that select one slot are equal. -/
private theorem subscriptOf_slot_inj (t : T) {h c i k : Nat} (hi : i < c) (hk : k < c)
    (heq : (subscriptOf t).slot h c i = (subscriptOf t).slot h c k) : i = k := by
  unfold subscriptOf at heq
  by_cases hring : (row t).ring = true
  · rw [ite_eq_left hring] at heq
    dsimp only at heq
    rw [beq_zero_false hi] at heq
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    exact ring_slot_inj hi hk heq
  · rw [ite_eq_right hring] at heq
    exact heq

/-- The fixtures' cells are lawful [TYPE-12]. -/
theorem cells_lawful : LawfulCells cells := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide,
    fun t _ => ⟨subscriptOf_injective t, row_segmented t⟩, fun _ => rfl⟩
  · intro t _ h c n hn i k hi hk heq
    exact subscriptOf_slot_inj t (by omega) (by omega) heq
  · intro t _ h c
    refine ⟨fun i hi => ?_, fun _ _ => subscriptOf_slot_inj t⟩
    change (subscriptOf t).slot h c i < c
    unfold subscriptOf
    by_cases hring : (row t).ring = true
    · rw [ite_eq_left hring]
      dsimp only
      rw [beq_zero_false hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_lt _ (by omega)
    · rw [ite_eq_right hring]
      exact hi
  · intro t _
    exact subscriptOf_injective t
  · intro t _
    exact subscriptOf_injective t
  · intro t ht
    change (row t).segmented = true at ht
    rw [row_segmented] at ht
    cases ht
  · intro t ht
    exact ⟨row_primitive_handle t ht, row_primitive_keySet t ht⟩

/-- The states a lowering's rows read are the analysis's wherever its list
agrees with the analysis (`Lowered.insAgree`). -/
theorem insOf_eq (L : Lowered) (h : L.insAgree = true) :
    ∀ fn b, L.prog[fn]? = some b → L.insOf fn b = (analyzeBody cells (L.pr fn) b).pass.ins := by
  intro fn b hb
  unfold Lowered.insOf
  cases hf : L.ins.find? (·.1 == fn) with
  | none => rfl
  | some p =>
    obtain ⟨fn', t⟩ := p
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : fn' = fn := by simpa using List.find?_some hf
    subst hfn
    have hag := List.all_eq_true.mp h (fn', t) hmem
    simp only [hb] at hag
    simpa using hag

/-- The test at each machine of the walk of a lowering: no strand's next
step reads the environment, the machine records its trace, every running
frame's step realizes its node (`realizedAt`) under the valuation that gives a
symbol its own number, every object a strand's atomic statement holds or
has begun on lives (`statementObjectsLiveB`), the word of each cell a stored
handle names is there (`wordsThereB`), and no stored handle is of a frozen
object (`handlesOrdinary`). Begins are checked against the
creations on the walked path, which the walk carries (`createdAlong`). -/
def realizedTest (L : Lowered) (m : Machine Pt) : Bool :=
  envFree L m && m.record && realizedAt L cells L.prog L.pr { node := fun p => some p } Sym.own L.insOf m &&
    statementObjectsLiveB m && HandleTypes.wordsThereB cells L.prog { node := fun p => some p } m &&
    Probe.InOrderRuns.handlesOrdinary L cells L.prog { node := fun p => some p } m

/-- The test at each machine where no strand has a step: the trace has no
race by events. -/
def raceFreeEnd (_ : Unit) (m : Machine Pt) : Bool := !racesE m.trace.toList

/-- What the walk of a lowering carries: the creations its path ran and
whether every begin on it was at its object's creation type. -/
def createdAlong (L : Lowered) : Created T → Machine Pt → Created T :=
  Created.next L cells L.prog { node := fun p => some p }

/-- What it carries at the start. -/
def createdStart (L : Lowered) : Created T := Created.start L cells L.prog { node := fun p => some p }

/-- The test at each end of a walk that carries the creations: they were
begun on at their types, and the trace has no race by events. -/
def typedEnd (a : Created T) (m : Machine Pt) : Bool := a.ok && raceFreeEnd () m

/-- The test at each machine of the walk gives `envFree`, the record of the
trace and `realizedAt`. -/
theorem realizedTest_parts (L : Lowered) (m : Machine Pt) (h : realizedTest L m = true) :
    envFree L m = true ∧ m.record = true ∧
      realizedAt L cells L.prog L.pr { node := fun p => some p } Sym.own L.insOf m = true := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

/-- The test at each machine of the walk gives `statementObjectsLiveB`. -/
theorem realizedTest_live (L : Lowered) (m : Machine Pt) (h : realizedTest L m = true) :
    statementObjectsLiveB m = true := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact h.1.1.2

/-- The test at each machine of the walk gives that the words are there. -/
theorem realizedTest_words (L : Lowered) (env : Env) (m : Machine Pt) (h : realizedTest L m = true)
    (reach : Reaches L env (Machine.start L) m) : WordsThere cells L.prog { node := fun p => some p } m := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact HandleTypes.words_tested reach h.1.2

/-- The test at each machine of the walk gives the fit of frozen values: no
stored handle is of one. -/
theorem realizedTest_frozen (L : Lowered) (env : Env) (m : Machine Pt) (h : realizedTest L m = true) :
    FrozenContentsFit L env cells L.prog { node := fun p => some p } m := by
  simp only [realizedTest, Bool.and_eq_true] at h
  exact Probe.InOrderRuns.fit_of_ordinary h.2

/-- The test at each end gives that the begins were typed. -/
theorem typedEnd_ok (a : Created T) (m : Machine Pt) (h : typedEnd a m = true) : a.ok = true :=
  (Bool.and_eq_true_iff.mp h).1

/-- The test at each end gives that the trace has no race. -/
theorem typedEnd_raceFree (a : Created T) (m : Machine Pt) (h : typedEnd a m = true) :
    racesE m.trace.toList = false := by
  simpa [raceFreeEnd] using (Bool.and_eq_true_iff.mp h).2

/-- The transcription's run, as the statements of part L4 take it. -/
def firstRealized (env : Env) : Realized Lowered Pt T :=
  ⟨firstAtomic, env, cells, firstAtomic.pr, firstAtomic.prog, { node := fun p => some p }, fun _ _ => Sym.own⟩

/-! ## Controls -/

-- At the first point inside main's atomic block [SHARE-2], the analysis
-- keeps the binding valid and the machine holds the object's state there.
private def atomicSelection : Option (ActId × Root) := do
  let m := (checkRunUntil firstAtomic (· == (0, 6))).machine
  let st ← m.strand? []
  let f ← st.frames.head?
  guard (m.ended.isNone && f.point == (0, 6))
  let a ← (firstRealized {}).stateAt 0 6
  guard (a.holders.any fun h => h.name == valueM && h.invalid.isNone)
  let held ← m.store.root? (.binding f.act valueM)
  let [q] ← held.targets | none
  return (f.act, q.root)

#guard atomicSelection == some (([], 0), .state ([], 0))

-- ExitStackOrigins asks for accessibility of that selection.
example (act : ActId) (o : ObjId) : ExitFacts.accessible .machine act (.state o) := by
  simp [ExitFacts.accessible]

-- The shared state is accessible across strands, the other strand's
-- binding of that state is not. A caller cannot reach a callee's binding.
example : ¬ ExitFacts.accessible .machine ([], 0) (.binding ([0], 0) valueW) ∧
    ¬ ExitFacts.accessible .machine ([], 0) (.binding ([], 1) valueM) := by
  simp [ExitFacts.accessible, ActOrder.machine]

/-- The transcription with the further handle, at node 3 of `main`, written
to `cell`'s binding in place of `handle`'s, which `stepRealizes` refuses
(`controlMatches`). -/
def handleElsewhere : Lowered := patched firstAtomic (0, 3) fun
  | .share o _ n => .share o (Place.binding ([], 0) cellM) n
  | c => c

-- Without the realization, the walk of the patched lowering is true: its
-- executions read no environment, record their traces and end with no race.
#guard walk handleElsewhere ({} : Env).unordered (fun m => envFree handleElsewhere m && m.record)
  (fun _ _ => ()) raceFreeEnd 34 () (Machine.start handleElsewhere)

-- With it, the walk is false: the test refuses the step of the further handle.
#guard !walk handleElsewhere ({} : Env).unordered (realizedTest handleElsewhere) (fun _ _ => ()) raceFreeEnd 34 ()
  (Machine.start handleElsewhere)

-- The transcription passes, and the bound is exact: with one step fewer the
-- walk is false.
#guard walk firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (createdAlong firstAtomic) typedEnd 34
  (createdStart firstAtomic) (Machine.start firstAtomic)
#guard !walk firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (createdAlong firstAtomic) typedEnd 33
  (createdStart firstAtomic) (Machine.start firstAtomic)

end OwnFixture
