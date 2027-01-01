module

public import Whitefoot.OwnProofs.RowStepsAgree
public import Whitefoot.OwnProofs.SavedKeys

/-!
# What a call spares of the caller's references (#2135)

The caller's frame agrees with the state after the calling node in the store
the calling row leaves. A reference that state holds valid may be invalid at the
resume node, where another edge meets this one, and the caller may still read
through it before it gets there. So the facts of a call about the resume node's
references are not enough. This module gives them for every reference valid after
the calling node (`callSpares`):

* no structural entry of the callee's row writes strictly above a place the
  reference selects, or at or above a key set it was selected by;
* it selects nothing strictly inside a place that waits for the result;
* no such place covers a key set it was selected by. The key set is live, so it
  is release work, and the place holds none (`SavedKeys.dest_quiet`).
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {entry : P} {args : List (String × Held)} {dests : List Place} {resume : P}

/-- The key sets and handles a reference valid in an agreeing frame was
selected by are live, and the frozen values it names stand on those handles. -/
theorem holder_roots_live {lent : ObjId → Bool} {tc : TypeCells Ty} {val : Valuation} {tr : History}
    {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    (agree : frameAgrees lent tc val store tr rt b act holes releasing a = true) {z : Holder Ty} (hz : z ∈ a.holders)
    (valid : z.invalid = none) {w : Held} (found : store.root? (.binding act z.name) = some w) :
    selectorRootsLive lent store w = true := by
  obtain ⟨x, _, root, _, _, _, _, fits⟩ := holder_of_frameAgrees agree hz valid
  rw [found] at root
  obtain rfl := Option.some.inj root
  unfold heldFits at fits
  split at fits
  · exact (Bool.and_eq_true_iff.mp fits).2
  · cases fits

/-- The key sets such a reference was selected by are live. -/
theorem holder_keys_live {lent : ObjId → Bool} {tc : TypeCells Ty} {val : Valuation} {tr : History}
    {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    (agree : frameAgrees lent tc val store tr rt b act holes releasing a = true) {z : Holder Ty} (hz : z ∈ a.holders)
    (valid : z.invalid = none) {w : Held} (found : store.root? (.binding act z.name) = some w) :
    ∀ k ∈ w.selectors, EntryKeys.Backed store k :=
  fun _ hk => Anchors.backed_of (holder_roots_live agree hz valid found) hk

/-- What a call spares: the caller's frame agrees with the state `o` after the
calling node, and what the callee's structural entries write and the places that
wait for the result leave each reference `o` holds valid as it was selected. -/
theorem callSpares (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: callers) (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    ∃ fn j b o fa cb, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.outAt fn j = some o ∧
      R.nodeOf entry = some (fa, 0) ∧ R.prog[fa]? = some cb ∧
      frameAgrees R.lent R.tc (R.val m f) store (m.afterRow st.id store evs).trace (R.rootTy st.frames store)
        b f.act dests [] o = true ∧
      ∀ z ∈ o.holders, z.invalid = none → ∀ w, store.root? (.binding f.act z.name) = some w →
        (∀ q ∈ writeEntryPlaces
            (bindArgs store (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts) args)
            (cb.structuralRow R.tc) (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts),
          protectHeld [w] q = true) ∧
        ∀ d ∈ dests, w.selectsInside d = false ∧ ∀ k ∈ w.selectors, d.covers k = false := by
  obtain ⟨fn, j, b, o, fa, cb, point, body, out, enter, callee, agree, spares⟩ :=
    callSpares_of_obligations rowEventsAgreeShared otherStrandsAgree rowBoundarySelected h hp hm hs hr
  refine ⟨fn, j, b, o, fa, cb, point, body, out, enter, callee, agree, fun z hz valid w found => ?_⟩
  obtain ⟨writes, inside⟩ := spares z hz valid w found
  refine ⟨writes, fun d hd => ⟨inside d hd, fun k hk => ?_⟩⟩
  have live := holder_keys_live agree hz valid found k hk
  rcases SavedKeys.dest_quiet h.1 h.2.2.2.2.2.1 (h.running hp hm hs) hs hr (dest := d) hd with ⟨y, rfl⟩ | quiet
  · refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨x, value, work⟩ := UpdateReturn.selector_work live cover
    have none := UpdateReturn.hole_owned (x := y) agree hd rfl value
    rw [work] at none
    cases none
  · exact quiet k live

end Kernel
