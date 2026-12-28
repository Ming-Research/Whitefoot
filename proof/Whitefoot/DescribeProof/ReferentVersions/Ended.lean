import Whitefoot.DescribeProof.ReferentVersions.OwnWrites
import Whitefoot.DescribeProof.ReferentVersions.EntryKept
import Whitefoot.DescribeProof.ReferentVersions.Uses

/-!
# A parameter valid after acts was valid before them (#2199)

An act changes the validity of the reference a binding holds in one way: the
event of a write, of a scope's end or of a release can end it, and only a write
of the binding itself brings a new one. A parameter whose binding keeps the
version it was entered with is written by no act of the function, so its
reference is valid after acts only where it was before them. A write through
another reference does not reach the binding either, since it puts a value where
one is and the binding holds a reference.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart

section Acts

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation} {x ver : String} {q : Place} {h : Held}
  {act : Act σ}

theorem BindingAt.earlier (binding : BindingAt st a x q h) {skip : String → Place → Bool} {ev : InvEv Place Root}
    (history : validAfter st a b skip ev = true) (seen : skip x q = false)
    (live : σ.refValid b.history q.root = true) : σ.refValid a.history q.root = true := by
  obtain ⟨n, member⟩ := binding.root
  have step := List.all_eq_true.mp (show st.roots.all _ = true from history) (x, n) member
  simp only [binding.place, Option.all_some, seen, Bool.false_or, binding.holds, binding.reference, beq_iff_eq] at step
  rw [live] at step
  exact (Bool.and_eq_true_iff.1 step.symm).1

/-- A write of a root gives it a version of its own. -/
theorem written_renews (root : st.rootVer x = some ver) (there : st.has ver = true) {path : SPath} {wk : WriteKind}
    {new : String} (fresh : st.fresh new = true) (kept : (st.write x path wk new).rootVer x = some ver) : False := by
  unfold State.write at kept
  rw [root] at kept
  dsimp only at kept
  cases type : st.tyOf ver with
  | none =>
    unfold State.tyOf at type
    unfold State.has at there
    rw [Option.map_eq_none_iff.1 type] at there
    cases there
  | some ty =>
    rw [type] at kept
    dsimp only at kept
    rw [Growing.setRoot_rootVer_self] at kept
    have same := Option.some.inj kept
    subst same
    rw [(Growing.fresh_parts fresh).1] at there
    cases there

theorem BindingAt.stepBack (binding : BindingAt st a x q h) (plain : st.formal? x = none)
    (root : st.rootVer x = some ver) (there : st.has ver = true) (kept : (st.perform act).rootVer x = some ver)
    (formed : act.formedIn st = true) (filled : act.writes = true → WritesFilled st v a act)
    (taken : ActTaken σ st v a b act) (live : σ.refValid b.history q.root = true) :
    σ.refValid a.history q.root = true := by
  have member : (x, ver) ∈ st.roots := mem_of_lookup _ root
  have reference := binding.reference
  cases act with
  | write target path wk new =>
    obtain ⟨p, _, _, _, _, _, _, _, apart, _, hist, _⟩ := taken
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    refine binding.earlier (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ?_) live
    rintro rfl
    have off := List.all_eq_true.mp (show st.roots.all _ = true from apart) (x, ver) member
    simp only [plain, binding.place, Option.all_some, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at off
    rcases off with same | off
    · subst same
      obtain ⟨⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
      exact written_renews root there fresh kept
    · rw [overlaps_of_common (covers_self q) (covers_self q)] at off
      cases off
  | through ref path wk new =>
    obtain ⟨t, p, _, _, _, _, _, place, gives, _, _, _, _, _, hist, _⟩ := taken
    refine binding.earlier (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ?_) live
    rintro rfl
    have held := ((filled rfl).2 t q _ place gives).2
    unfold ownedAt at held
    rw [binding.holds] at held
    cases h with
    | owned => cases reference
    | ref | range => cases held
  | declare name target y new =>
    obtain ⟨p, _, _, _, _, _, _, fresh, _, hist, _⟩ := taken
    refine binding.earlier (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ?_) live
    rintro rfl
    have off := fresh (x, ver) member q binding.place
    rw [overlaps_of_common (covers_self q) (covers_self q)] at off
    cases off
  | leave target =>
    refine binding.earlier taken.2.2 (beq_eq_false_iff_ne.mpr ?_) live
    rintro rfl
    have gone : (st.leave x).rootVer x = none := by
      unfold State.leave State.rootVer
      exact RelSubst.lookup_filter_self x _
    rw [show (st.perform (.leave x)).rootVer x = (st.leave x).rootVer x from rfl, gone] at kept
    cases kept
  | atomic =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hist, _⟩ := taken
    have step := List.all_eq_true.mp (show st.roots.all _ = true from hist) (x, ver) member
    simp only [binding.place, Option.all_some, binding.holds, reference, Bool.false_or, beq_iff_eq] at step
    rw [← step]
    exact live
  | branch =>
    rw [← taken.2.2]
    exact live
  | _ =>
    rw [← taken.1]
    exact live

end Acts

variable {R : Reader} {src : SourceProgram} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
  {prior out : SValuation → Prop} {acts : List (Act (R.setting src))} {r : String} {d : FormalReads}

/-- The binding of a parameter the source fixes is where it was, and its
reference was valid at the start if it is at the end. -/
theorem FixedUse.back (use : FixedUse (R := R) (src := src) st acts r d) (laws : StateLaws (R.setting src))
    (formed : st.actsFormed acts = true) (there : ∀ pre post, acts = pre ++ post →
      (st.applyAll pre).has (entryVerName d.parameter) = true)
    (versions : ∀ pre post, acts = pre ++ post → ((st.applyAll pre).rootVer r).isSome = true)
    (fills : FillsAt st acts a prior) (taken : ActsTaken (R.setting src) st acts a b prior out) (some_ : ∃ v, out v)
    (live : Unended b d) : Unended a d := by
  have away := use.unplaced formed
  have moved := (unplaced_kept taken some_).2.2 d.parameter away
  unfold Unended at live ⊢
  rw [moved] at live
  cases place : a.place d.parameter with
  | none =>
    rw [place] at live
    cases live
  | some q =>
    rw [place] at live
    replace live : (R.setting src).refValid b.history q.root = true := live
    show (R.setting src).refValid a.history q.root = true
    suffices each : ∀ pre post, acts = pre ++ post → ∀ c held, ActsTaken (R.setting src) st pre a c prior held →
        (∃ v, held v) → ∀ rest, ActsTaken (R.setting src) (st.applyAll pre) post c b held rest → (∃ v, rest v) →
        (R.setting src).refValid c.history q.root = true from
      each [] acts rfl a prior (.nil st a prior) (unplaced_kept taken some_).1 out taken some_
    intro pre post
    induction post generalizing pre with
    | nil =>
      intro _ c held _ _ rest over _
      cases over
      exact live
    | cons act post ih =>
      intro eq c held before _ rest over given
      cases over with
      | cons _ _ _ _ e _ _ _ here after =>
        have split : acts = (pre ++ [act]) ++ post := by rw [eq, List.append_assoc]; rfl
        have state : st.applyAll (pre ++ [act]) = (st.applyAll pre).perform act := by
          rw [State.applyAll_append]
          rfl
        obtain ⟨⟨w, from_⟩, _⟩ := unplaced_kept after given
        have since := ih (pre ++ [act]) split e (FromAct (st.applyAll pre) act c e held)
          (before.append (.cons _ _ _ _ _ _ _ _ here (.nil _ _ _))) ⟨w, from_⟩ rest
          (by rw [state]; exact after) given
        obtain ⟨u, batch, holds, cover, fresh, one, _⟩ := from_
        have full := coversUnder_supply batch fresh cover
        obtain ⟨formal, root, plain⟩ := use.roots pre (act :: post) eq
        obtain ⟨_, next, _⟩ := use.roots (pre ++ [act]) post split
        rw [state] at next
        obtain ⟨ver, version⟩ := Option.isSome_iff_exists.1 (versions pre _ eq)
        obtain ⟨z, h, binding, _⟩ := binding_at laws full formal version root plain
        have same := (unplaced_kept before ⟨u, holds⟩).2.2 d.parameter fun x mem => away x (by
          rw [eq]
          exact List.mem_append_left _ mem)
        obtain rfl := Option.some.inj (binding.place.symm.trans (same.trans place))
        rw [eq, actsFormed_append, Bool.and_eq_true] at formed
        have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
          ((st.applyAll pre).perform act).actsFormed post) = true from formed.2)).1
        exact binding.stepBack plain root (there pre _ eq) next ready
          (fun writes => fills pre act post eq writes c e held before u batch holds fresh full one) one since

end Kernel.ReferentVersions
