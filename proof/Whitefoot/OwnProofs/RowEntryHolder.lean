import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.LiveTargets

/-!
# Valid holders without a binding record [REF-1, REF-2, SHARE-2]

Between bindings, an event can remove a holder or mark it invalid.
Reading membership backwards from a valid holder therefore recovers
the entire holder, including its captured targets.
-/

namespace Kernel
namespace EntryHolder

open Joins

variable {Ty : Type}

private def Earlier (h : Holder Ty) (input s : AState Ty) : Prop :=
  h.invalid = none → h ∈ s.holders → h ∈ input.holders

variable {h : Holder Ty} {input a : AState Ty}

private theorem Earlier.bind (ha : Earlier h input a) (x : String) :
    Earlier h input (a.bind x) := ha

private theorem Earlier.kill (ha : Earlier h input a) (x : String) :
    Earlier h input (a.kill x) := ha

private theorem Earlier.bindRef (ha : Earlier h input a) {x : String} (ne : h.name ≠ x)
    (ls : List (Loc Ty)) (subjects : RefSubjects Ty) {capturedRange : Bool} {deps : List (SelectionDep Ty)} :
    Earlier h input (a.bindRef x ls subjects capturedRange deps) := by
  intro valid mem
  rcases List.mem_append.mp mem with old | fresh
  · exact ha valid (List.mem_filter.mp old).1
  · exact (ne (congrArg Holder.name (List.mem_singleton.mp fresh))).elim

private theorem Earlier.exit (ha : Earlier h input a) (names : List String) :
    Earlier h input (a.exit names) :=
  fun valid mem => ha valid (List.mem_filter.mp mem).1

private theorem Earlier.recordWrite (ha : Earlier h input a) (targets : List (Loc Ty)) :
    Earlier h input (a.recordWrite targets) := ha

variable [DecidableEq Ty]

private theorem Earlier.invalidate (ha : Earlier h input a) (c : Ctx Ty)
    (e : InvEv (Loc Ty) String) (why : String) : Earlier h input (a.invalidate c e why) :=
  fun valid mem => ha valid (LiveTargets.mem_invalidate mem valid).1

private theorem Earlier.write (ha : Earlier h input a) (c : Ctx Ty) (p : RPlace Ty) :
    Earlier h input (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (Earlier h input) ha (fun _ hs _ _ => hs.invalidate _ _ _)

private theorem Earlier.window (ha : Earlier h input a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : Earlier h input (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  exact fold_inv (Earlier h input) ha (fun _ hs _ _ => hs.invalidate _ _ _)

private theorem Earlier.consume (ha : Earlier h input a) (c : Ctx Ty) (p : RPlace Ty) :
    Earlier h input (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact ((ha.invalidate _ _ _).kill _).recordWrite _
  · apply Earlier.recordWrite
    exact fold_inv (Earlier h input) ha (fun _ hs _ _ => hs.invalidate _ _ _)

private theorem Earlier.leaf (ha : Earlier h input a) (c : Ctx Ty) (l : Leaf Ty) :
    Earlier h input (useLeaf c a l).1 := by
  cases l with
  | lit => exact ha
  | use p sp =>
    simp only [useLeaf]
    split
    · exact ha
    · cases sp with
      | bare => exact ha
      | move =>
        cases consumeRejection c p <;>
          cases countedRejection c c.counted ((Kernel.resolve a p).map Loc.root) <;>
          first | exact ha | exact ha.consume c p

private theorem Earlier.leaves (ha : Earlier h input a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    Earlier h input (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => Earlier h input pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact Earlier.leaf hs c l

private theorem Earlier.call (ha : Earlier h input a) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (dest : List String) : Earlier h input (callStep c a args ws dest).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : Earlier h input z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => Earlier h input pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact Earlier.leaf hs c l
    | ref => exact hs
  obtain ⟨s, rs⟩ := z
  have hw : Earlier h input (ws.foldl (writeEffect c) s) :=
    fold_inv (Earlier h input) (show Earlier h input s from hz) (fun _ hs _ _ => hs.write _ _)
  simp only
  exact fold_inv (Earlier h input) (fold_inv (Earlier h input) hw (fun _ hs _ _ => hs.window _ _ _ _))
    (fun _ hs _ _ => (hs.write _ _).bind _)

private theorem Earlier.form (ha : Earlier h input a) (c : Ctx Ty) {x : String}
    (ne : h.name ≠ x) (p : RPlace Ty) : Earlier h input (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · exact ha.bindRef ne _ _

private theorem Earlier.event (ha : Earlier h input a) (c : Ctx Ty) (e : Ev Ty)
    (free : h.name ∉ refWrites e) : Earlier h input (evStep c a e).1 := by
  cases e with
  | init | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | assign p s =>
    have hs := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact hs | skip
    split <;> first | exact hs | exact hs.write _ _ | exact (hs.bind _).write _ _
  | update p f args ws =>
    have hs := ha.call c args ws []
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact hs | exact hs.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | decide | test | storeRef | branch | join => exact ha
  | formRef x p => exact ha.form c (x := x) (by simpa [refWrites, Ev.boundRefs, Ev.begun] using free) p
  | formRange x p lo hi =>
    simp only [evStep, formRange]
    split
    · exact ha
    · exact ha.form c (x := x) (by simpa [refWrites, Ev.boundRefs, Ev.begun] using free) _
  | formEntries x m keys i =>
    have ne : h.name ≠ x := by simpa [refWrites, Ev.boundRefs, Ev.begun] using free
    simp only [evStep]
    split
    · unfold AState.bindEntries
      exact ha.bindRef ne _ _
    all_goals exact ha
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · unfold selectRef
      apply fold_inv (Earlier h input) ha
      rintro s hs ⟨x, i⟩ mem
      have ne : h.name ≠ x := by
        intro eq
        apply free
        simp only [refWrites, Ev.boundRefs, Ev.begun, List.append_nil]
        exact List.mem_map.mpr ⟨(x, i), mem, eq.symm⟩
      exact hs.bindRef ne _ _
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (Earlier h input) (ha.leaf c _)
    exact fun _ hs _ _ => (hs.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop base x =>
    simp only [evStep, popStep]
    split
    · exact ha
    · split
      · exact ((ha.window _ _ _ _).write _ _).bind _
      · exact (((ha.recordWrite (resolve a base)).invalidate _ _ _).write _ _).bind x
  | scopeExit => exact (ha.invalidate _ _ _).exit _
  | start => exact ha.leaves _ _
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x p g =>
    refine AState.bindStates_keeps ha fun s hs y hy => hs.bindRef (x := y.1) (fun eq => free ?_) _ _
    exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, eq.symm⟩)
  | atomicEnd => exact ha.invalidate _ _ _

theorem earlier_of_unbound (c : Ctx Ty) (es : List (Ev Ty)) (free : h.name ∉ es.flatMap refWrites)
    (valid : h.invalid = none)
    (mem : h ∈ (es.foldl (fun s e => (evStep c s e).1) input).holders) : h ∈ input.holders := by
  have earlier : Earlier h input (es.foldl (fun s e => (evStep c s e).1) input) := by
    apply fold_inv (Earlier h input) (show Earlier h input input from fun _ m => m)
    intro s hs e he
    exact Earlier.event hs c e fun name => free (List.mem_flatMap.mpr ⟨e, he, name⟩)
  exact earlier valid mem

end EntryHolder

/-- A valid holder absent from the row's binding records came from entry. -/
theorem rowEntryHolder : RowEntryHolder := by
  intro C P Ty _ _ d h mem valid free
  rw [d.output_after] at mem
  exact EntryHolder.earlier_of_unbound (h := h) (input := d.input) d.context d.node.evs
    (fun name => free (d.toRowRun.binds_of_refWrites name)) valid mem

end Kernel
