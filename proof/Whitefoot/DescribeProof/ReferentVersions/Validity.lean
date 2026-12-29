import Whitefoot.DescribeProof.ReferentVersions.Entry
import Whitefoot.DescribeProof.KnownReferents.Proved
import Whitefoot.DescribeProof.Forms.Taken

/-!
# Validity up to a read or formation (#2199)

Use the reference actually in the parameter's binding. A copy need not
have its support, and the holder of a selected element need not have
the other elements of a run. The individual event checks below are
therefore on the parameter, even when a copy prompts the later use.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {x r : String} {q : Place} {h : Held} {act : Act σ}

/-- The facts read by the history rules at a binding. -/
structure BindingAt (st : State σ) (a : ArrivalAt σ) (x : String) (q : Place) (h : Held) : Prop where
  root : ∃ ver, (x, ver) ∈ st.roots
  place : a.place x = some q
  holds : a.store.get? q = some h
  reference : h.targets.isNone = false

theorem binding_at (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {d : FormalReads} {ver : String} (formal : st.formal? r = some d) (root : st.rootVer r = some ver)
    (kept : st.rootVer d.parameter = some (entryVerName d.parameter)) (plain : st.formal? d.parameter = none) :
    ∃ q h, BindingAt st a d.parameter q h ∧ a.capture d = some h := by
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, _, parts⟩ := Iterations.formalParts_of laws agree
  have member := mem_of_lookup _ kept
  have saved := captured laws cover formal root ⟨⟨_, member⟩, plain⟩ parts.capture
  obtain ⟨p, placed, holds⟩ := cover.2.2.2.1 (d.parameter, entryVerName d.parameter) member
  dsimp only at holds
  unfold RootAgreement at holds
  rw [plain] at holds
  refine ⟨p, c, ⟨⟨_, member⟩, placed, holds.1.trans parts.parameter, ?_⟩, saved⟩
  have typed := parts.held
  cases c with
  | owned => cases typed
  | ref | range => rfl

theorem BindingAt.after (binding : BindingAt st a x q h)
    {skip : String → Place → Bool} {ev : InvEv Place Root}
    (history : validAfter st a b skip ev = true) (seen : skip x q = false)
    (safe : h.endedBy ev = false) (live : σ.refValid a.history q.root = true) :
    σ.refValid b.history q.root = true := by
  obtain ⟨ver, member⟩ := binding.root
  have step := List.all_eq_true.mp (show st.roots.all _ = true from history) (x, ver) member
  simpa only [binding.place, Option.all_some, seen, Bool.false_or, binding.holds, binding.reference,
    safe, live, Bool.not_false, Bool.and_self, beq_iff_eq] using step

/-- A physical edit and a scope exit may end references. A fresh
declaration must be checked as a write as well. -/
def SparesBinding (st : State σ) (a b : ArrivalAt σ) (v : SValuation)
    (x : String) (q : Place) (h : Held) : Act σ → Prop
  | .write root path wk _ => ∀ p, placeUnder σ st v root path = some p →
      q ≠ p ∧ h.endedBy (wk.event p) = false
  | .through ref path wk _ => ∀ t ∈ st.targetsOf st.nodes.length ref,
      t.selected v (evalAll σ v st) = true → ∀ p, throughPlace σ st v a.store ref t path = some p →
      q ≠ p ∧ h.endedBy (wk.event p) = false
  | .declare _ root _ _ => ∀ p, b.place root = some p → q ≠ p ∧ h.endedBy (.write p) = false
  | .leave root => x ≠ root ∧ h.endedBy (.scopeEnd (a.leaving root)) = false
  | _ => True

theorem BindingAt.step (binding : BindingAt st a x q h) (taken : ActTaken σ st v a b act)
    (safe : SparesBinding st a b v x q h act) (live : σ.refValid a.history q.root = true) :
    σ.refValid b.history q.root = true := by
  cases act with
  | write =>
    obtain ⟨p, _, _, place, _, _, _, _, _, _, hist, _⟩ := taken
    obtain ⟨ne, ok⟩ := safe p place
    exact binding.after (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ne) ok live
  | through =>
    obtain ⟨t, p, _, mem, chosen, _, _, place, _, _, _, _, _, _, hist, _⟩ := taken
    obtain ⟨ne, ok⟩ := safe t mem chosen p place
    exact binding.after (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ne) ok live
  | declare =>
    obtain ⟨p, place, _, _, _, _, _, _, _, hist, _⟩ := taken
    obtain ⟨ne, ok⟩ := safe p place
    exact binding.after (Bool.and_eq_true_iff.mp hist).1 (beq_eq_false_iff_ne.mpr ne) ok live
  | leave =>
    exact binding.after taken.2.2 (beq_eq_false_iff_ne.mpr safe.1) safe.2 live
  | atomic =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hist, _⟩ := taken
    obtain ⟨ver, member⟩ := binding.root
    have step := List.all_eq_true.mp (show st.roots.all _ = true from hist) (x, ver) member
    simpa only [binding.place, Option.all_some, binding.holds, binding.reference, Bool.false_or,
      live, beq_iff_eq] using step
  | branch => rw [taken.2.2]; exact live
  | _ => rw [taken.1]; exact live

/-- No future act or machine event is a premise. At each earlier cut,
only the selected edit or scope end is tested for invalidation. -/
theorem valid_prefix {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out)
    (possible : ∃ w, out w ∧ CoversUnder σ (st.applyAll acts) b w)
    (live : σ.refValid a.history q.root = true)
    (safe : ∀ pre act post, acts = pre ++ act :: post →
      ∀ c d inputs, ActsTaken σ st pre a c prior inputs →
      ∀ u, inputs u → CoversUnder σ (st.applyAll pre) c u →
      ∀ batch : List (String × Option Held), (∀ n ∈ (st.applyAll pre).nodes, batch.lookup n.name = none) →
      ActTaken σ (st.applyAll pre) (u.supply batch) c d act →
      ∃ x h, BindingAt (st.applyAll pre) c x q h ∧
        SparesBinding (st.applyAll pre) c d (u.supply batch) x q h act) :
    σ.refValid b.history q.root = true := by
  induction taken with
  | nil => exact live
  | cons st act acts a b c prior out here rest ih =>
    obtain ⟨w, from_, _⟩ := (acts_back rest possible).1
    obtain ⟨u, batch, hu, cover, fresh, one, _⟩ := from_
    obtain ⟨_, _, binding, spared⟩ := safe [] act acts rfl a b prior (.nil st a prior) u hu cover batch fresh one
    refine ih possible (binding.step one spared live) ?_
    intro pre next post eq d e inputs earlier
    exact safe (act :: pre) next post (congrArg (List.cons act) eq) d e inputs
      (.cons st act pre a b d prior inputs here earlier)
  | known st act acts a b c prior y g out val here rest ih =>
    obtain ⟨w, from_, _⟩ := (acts_back rest possible).1
    obtain ⟨u, batch, hu, cover, fresh, one, _⟩ := from_.1
    obtain ⟨_, _, binding, spared⟩ := safe [] act acts rfl a b prior (.nil st a prior) u hu cover batch fresh one
    refine ih possible (binding.step one spared live) ?_
    intro pre next post eq d e inputs earlier
    exact safe (act :: pre) next post (congrArg (List.cons act) eq) d e inputs
      (.known st act pre a b d prior y g inputs val here earlier)

end Kernel.ReferentVersions
