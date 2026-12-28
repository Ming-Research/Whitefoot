import Whitefoot.DescribeProof.ReferentVersions.Separation
import Whitefoot.DescribeProof.Forms.Held

/-!
# Parameter values at every cut of a transfer (#2199)

Binding changes preserve the stored part of the invariant by placement.
For an edit use the actual selected target, including when a reference
has several possible targets. Only edits need the source row and typing.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Writes DescribeProof.FormalsApart

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v u : SValuation}
  {row : List RowEntry} {α : Type} {body : Body α} {saved : Store} {id : ActId}

theorem values_off (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row a.store)) {s : Store}
    (kept : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p →
      ∀ z, p.covers z = true → s.get? z = a.store.get? z) :
    AtFormals st v (ValueAt σ row s) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, entry, cap, value⟩ := before r d formal
  refine ⟨ver, ty, h, root, entry, cap, value.kept ?_⟩
  have mem := mem_of_lookup _ root
  obtain ⟨p, placed, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agree
  have same := Option.some.inj (parts.capture.symm.trans cap)
  subst c
  have contents := captureContents_same (kept _ mem p placed) parts.held
  intro e _ _ _ q z cut
  rw [← agrees_entry s e h q z cut, contents, agrees_entry a.store e h q z cut]

/-- A write through a reference puts an owned value where one is. -/
def ThroughFilled (st : State σ) (v : SValuation) (a : ArrivalAt σ) (ref : String) (path : SPath)
    (wk : WriteKind) : Prop :=
  ∀ t p c, throughPlace σ st v a.store ref t path = some p → WriteGives st (evalAll σ v st) c wk →
    (∃ y, c = some (.owned y)) ∧ (ownedAt a.store p).isSome = true

/-- What an act of a function's own that writes needs beside being taken. A
parameter's referent is written through references alone, and an effect stands
for what a call leaves. -/
def WritesFilled (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Prop
  | .write root _ wk _ => wk ≠ .effect ∧ st.formal? root = none
  | .through ref path wk _ => wk ≠ .effect ∧ ThroughFilled st v a ref path wk
  | _ => True

/-- The evidence specific to a store act. A write of a parameter's referent
puts an owned value where one is (`WritesFilled`). The value's own type is not
asked: coverage after the act says that the written part of the version has its
type. -/
structure EditContext (st : State σ) (a : ArrivalAt σ) (saved : Store) (body : Body α)
    (id : ActId) (act : Act σ) (v : SValuation) : Prop where
  rows : CutRows st a saved body id
  filled : WritesFilled st v a act

theorem values_change (laws : StateLaws σ) (well : st.WellFormed = true)
    (separate : Separate st a) (apart : ParameterWritesApart saved body id)
    {act : Act σ} (formed : act.formedIn st = true) (change : act.quiet = false)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (ValueAt σ body.row a.store))
    (taken : ActTaken σ st v a b act) (output : ActOutput st act v u)
    (after : CoversUnder σ (st.perform act) b u)
    (context : act.writes = true →
      EditContext st a saved body id act v) :
    AtFormals (st.perform act) u (ValueAt σ body.row b.store) := by
  cases act with
  | constant =>
    rw [show b.store = a.store from congrArg (fun t : ArrivalAt σ => t.store) taken.1]
    exact before.binding laws well formed rfl output
  | leave =>
    have same := congrArg (fun t : ArrivalAt σ => t.store) taken.1
    change b.store = a.store at same
    rw [same]
    exact before.binding laws well formed rfl output
  | declare =>
    obtain ⟨p, _, put, _, _, _, _, fresh, _⟩ := taken
    have old := values_off laws cover before (s := b.store) fun r mem q placed _ below =>
      get?_put_apart put (apart_of_covers (fresh r mem q placed) below)
    exact old.binding laws well formed rfl output
  | atomic =>
    obtain ⟨p, placement, _, _, _, _, kept, _⟩ := taken
    refine AtFormals.binding (values_off laws cover before ?_) laws well formed rfl output
    intro r mem q placed z below
    apply kept
    have off := List.all_eq_true.mp (show st.roots.all _ = true from placement.2) r mem
    have first := (Bool.and_eq_true_iff.mp off).1
    rw [placed] at first
    have ne : (q.root != p.root) = true := first
    rw [(covers_iff.mp below).1]
    simpa using ne
  | write root path wk ver =>
    have ctx := context rfl
    obtain ⟨known, own⟩ := ctx.filled
    obtain ⟨_, _, _, edit⟩ := edit_direct laws well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.values laws well formed.2 cover after output.1 separate ctx.rows apart before fun formal => by
      rw [own] at formal
      cases formal
  | through ref path wk ver =>
    have ctx := context rfl
    obtain ⟨known, fills⟩ := ctx.filled
    obtain ⟨_, _, _, _, goes, edit⟩ := edit_through well cover formed known taken output.1 after
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact edit.values laws well formed.1.2 cover after output.1 separate ctx.rows apart before fun _ =>
      fills _ _ _ goes (by
        rw [← FollowsProof.evalAll_kept (Extend.wellFormed_iff.mp well) output.1]
        exact edit.gave)
  | _ => cases change

/-- What must be recovered from the source frame at edits on this
prefix. No evidence about an unexecuted suffix is needed. -/
def EditsAt (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (prior : SValuation → Prop)
    (saved : Store) (body : Body α) (id : ActId) : Prop :=
  ∀ pre act post, acts = pre ++ act :: post →
      act.writes = true →
      ∀ c d inputs, ActsTaken σ st pre a c prior inputs →
      ∀ x (batch : List (String × Option Held)), inputs x → (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
        CoversUnder σ (st.applyAll pre) c (x.supply batch) →
      ∀ v, ActTaken σ (st.applyAll pre) (x.supply batch) c d act →
        ActOutput (st.applyAll pre) act (x.supply batch) v →
        CoversUnder σ ((st.applyAll pre).perform act) d v →
        EditContext (st.applyAll pre) c saved body id act (x.supply batch)

theorem values_acts (laws : StateLaws σ) (separate : Separate st a)
    (apart : ParameterWritesApart saved body id)
    {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (start : ∀ u, prior u → CoversUnder σ st a u → AtFormals st u (ValueAt σ body.row a.store))
    (edits : EditsAt st acts a prior saved body id) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      AtFormals (st.applyAll acts) w (ValueAt σ body.row b.store) := by
  refine along_acts laws (fun t => ValueAt σ body.row t.store) taken well formed start ?_
  rintro pre act post eq change c d inputs earlier _ ⟨x, batch, given, rfl, fresh⟩ cover before v one output after
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have wf := FormsProof.acts_wellFormed laws well formed.1
  have ready := (Bool.and_eq_true_iff.mp (show (act.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform act).actsFormed post) = true from formed.2)).1
  have sep := (acts_apart laws earlier well formed.1 ⟨x, given⟩).2 separate
  exact values_change laws wf sep apart ready change cover before one output after fun edit =>
    edits pre act post eq edit c d inputs earlier x batch given fresh cover v one output after

end Kernel.ReferentVersions
