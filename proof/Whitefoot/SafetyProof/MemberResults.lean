module

public import Whitefoot.DescribeProof.MemberRoles
public import Whitefoot.DescribeProof.SiteResume

/-! # The result policy of a call member on a mixed stack

The launch starts new members at phase zero. Only the call control
can install the member's return phase, and it tests the discarded
result at that statement. Keep this fact also below a waiting frame. -/

@[expose] public section

namespace Kernel.DescribeProof.MemberStacks

open RowReasons SourceJoins

variable {c : SiteCode} {b : Started SiteCode} {env : Env} {f : Frame SourcePt}

def ResultKept (c : SiteCode) (p : SourcePt) : Prop :=
  ∀ a, p.callAct? = some a → p.phase = memberReturnPhase →
    ∃ k, c.MemberCallee p k ∧ c.base.params.discarded { fn := p.fn, pos := p.pos } k = none

private def Results (c : SiteCode) : Standing := fun g _ => ResultKept c g.point

private theorem uncalled {q : SourcePt} (free : q.callAct? = none) : ResultKept c q := by
  intro a role
  rw [free] at role
  cases role

private theorem ordered {o : StrandId} {fs : List (Frame SourcePt)} (stack : Stacked (Results c) fs)
    (d : Nat) (es : List (SourcePt × List (String × Held)))
    (each : ∀ e ∈ es, ResultKept c e.1) :
    Stacked (Results c) (ReplayEffects.orderedFrames o d es ++ fs) := by
  induction es generalizing d with
  | nil => exact stack
  | cons e es ih =>
    obtain ⟨q, args⟩ := e
    exact ⟨each _ List.mem_cons_self, ih (d + 1) (fun x hx => each x (List.mem_cons_of_mem _ hx))⟩

private def AtSite (c : SiteCode) : Control SourcePt → Prop
  | .goto q => ResultKept c q
  | .overlap ms _ q => ResultKept c q ∧ ∀ e ∈ ms, ResultKept c e.1
  | _ => False

private theorem site_results {site : SourceSite} :
    RowFinishes (AtSite c) (siteRow c.base.params c.base.source site f.point f.act) := by
  unfold siteRow
  split
  · exact .outside _
  split
  · split
    rotate_left
    · refine readRefs_finishes _ (fun _ => .finish _ ?_) _ _
      exact uncalled rfl
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ ⟨uncalled (back_inside _ rfl).2, fun e he => ?_⟩
    obtain ⟨_, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    intro a role phase
    rw [(member_begins made).2.2.2] at phase
    cases phase
  · split
    · refine .finish _ ⟨uncalled (back_inside _ rfl).2, fun e he => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact uncalled (MemberAt.next_called _ _)
    · exact .outside _

private theorem result_keeps {ty : SourceTyping} {last : Machine SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    Keeps (Results b.code) b env last where
  same := by
    intro g g' below _ point h
    show ResultKept b.code g'.point
    rw [point]
    exact h
  entry := by
    intro g below point
    show ResultKept b.code g.point
    rw [point]
    exact uncalled (uncalled_of_plain b.code.entry_caller)
  rows := by
    intro m s st g callers store events ctl _ running _ _ _ row
    have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
    have good : b.code.Good g.point := by
      obtain ⟨reach, _, found, _, _, _, frames⟩ := running
      exact (SourceStops.settled settle reach st (List.mem_of_find?_eq_some found)).1 g
        (by rw [frames]; exact List.mem_cons_self)
    have begin_ : ∀ q, ResultKept b.code q → BeginsAny (Results b.code) q := by
      intro q ok x below eq
      show ResultKept b.code x.point
      rw [eq]
      exact ok
    have resume_ : ∀ q, ResultKept b.code q → ResumesOn (Results b.code) (g :: callers) q :=
      fun q ok _ below _ x _ eq => begin_ q ok x below eq
    cases site : b.code.siteAt g.point with
    | some u =>
      have eq : (Code.rowAt b g.point g.act : Row SourcePt) =
          siteRow b.code.base.params b.code.base.source u g.point g.act := by
        show b.code.rowAt g.point g.act = _
        simp only [SiteCode.rowAt, site]
      rw [eq] at row
      have ok := own_execRow_finishes st.reach (site_results (c := b.code) (f := g) (site := u)) row
      cases ctl <;> try exact False.elim ok
      case goto q => exact .inl (resume_ q ok)
      case overlap ms cells q =>
        refine .inr ⟨ms, cells, q, rfl, resume_ q ok.1, fun d x _ point rest => ?_⟩
        exact ordered (fs := x :: callers) ⟨begin_ q ok.1 x callers point, rest⟩ d ms ok.2
    | none =>
      cases role : g.point.callAct? with
      | none =>
        have leads := nonSiteMembers (b := b) (f := g) accepts texts once good site row
          ((settle.rows g.point g.act good).exec row)
        exact .inl (leads_mono (fun q h => begin_ q (uncalled (free_parts h).1))
          (fun q h => resume_ q (uncalled (h.2.1.trans role))) leads)
      | some a =>
        rcases call_row (c := b.code) (ty := ty) accepts texts once good (called_role role) row with
          rfl | ⟨entry, args, k, rfl, plain, callee⟩
        · exact .inl True.intro
        refine .inl ⟨begin_ _ (uncalled (uncalled_of_plain plain)), resume_ _ ?_⟩
        intro _ _ phase
        refine ⟨k, callee, ?_⟩
        change (if (b.code.base.params.discarded { fn := g.point.fn, pos := g.point.pos } k).isSome = true
          then discardPhase else memberReturnPhase) = memberReturnPhase at phase
        split at phase
        · cases phase
        · rename_i no
          exact Option.not_isSome_iff_eq_none.mp no

theorem result_kept {ty : SourceTyping} {m : Machine SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m)
    {st : Strand SourcePt} (mem : st ∈ m.strands) {fs} (frames : st.frames = f :: fs) :
    ResultKept b.code f.point := by
  have ok := goodFor (result_keeps (b := b) accepts formed texts once) reach (.refl _) none_
  have stack := (ok.stands st mem).stack
  rw [frames] at stack
  exact stack.1

#print axioms result_kept

end Kernel.DescribeProof.MemberStacks
