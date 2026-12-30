import Whitefoot.DescribeProof.MemberLoopCopies
import Whitefoot.DescribeProof.MemberLaunchTargets

/-!
# Which controls can put saved references in a frame?

Only a direct transfer after reading the referenced slots can do so.
In particular neither a return address nor an entry can have saved copies.
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs RowReasons SourceJoins

def EmptyRefs (q : SourcePt) : Prop := q.refs = []

def Saves (s : Store) (a : ActId) (ctl : Control SourcePt) : Prop :=
  ctl.Settled EmptyRefs ∨ ∃ q, ctl = .goto q ∧ Saved s (homeIn q.inside a) q.refs

variable {pt : SourcePt} {c : SiteCode} {a : ActId} {r : StrandReach} {t u : Store}
  {es : List RowEvent} {ctl : Control SourcePt}

private theorem emptyNext (w : MemberAt) (plain : pt.caller = none) : EmptyRefs (w.next pt) := by
  unfold EmptyRefs MemberAt.next
  rw [plain]
  split <;> rfl

private theorem emptyBack (inside : Option MemberAt) (plain : pt.caller = none) :
    EmptyRefs (backTo inside pt) := by
  cases inside with
  | none => simp [EmptyRefs, backTo, SourcePt.refs, plain]
  | some w => exact emptyNext w plain

private theorem movedEmpty (w : MemberAt) (a : ActId) (d : Control SourcePt)
    (h : d.Settled (fun q => q.caller = none)) : (w.control a d).Settled EmptyRefs := by
  have free : ∀ q : SourcePt, q.caller = none → EmptyRefs q := by
    intro q eq
    simp [EmptyRefs, SourcePt.refs, eq]
  cases d <;> simp only [MemberAt.control, Control.Settled] at h ⊢
  case atomicBegin _ header _ =>
    obtain ⟨⟨words, tests⟩, after⟩ := h
    refine ⟨⟨by simp [MemberAt.atomic, words], ?_⟩, emptyNext w after⟩
    have fine : ∀ t : Test, t.Fine → (w.test a t).Fine := by
      intro t
      induction t with
      | read _ _ ih => exact fun h v => ih v (h v)
      | result _ => exact fun _ => True.intro
      | outside _ => exact fun h => h
    exact fun vs => fine _ (tests vs)
  case overlap =>
    refine ⟨?_, emptyNext w h.2⟩
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact emptyNext w (h.1 p hp)
  all_goals first
    | exact h
    | exact emptyNext w h
    | exact free _ h
    | exact ⟨free _ h.1, emptyNext w h.2⟩
    | exact ⟨h.1, emptyNext w h.2⟩

private theorem headerSaves {fn : SourceFn} {inside : Option MemberAt}
    (plain : r.redirect = []) (bare : pt.caller = none)
    (ran : execRow r (Loop.withinFrame inside a (loopHeaderRow fn pt a)) t [] = .ok u es ctl) :
    Saves u a ctl := by
  unfold loopHeaderRow at ran
  split at ran
  · cases inside <;> cases ran
  rw [Loop.readIn] at ran
  obtain ⟨_, _, _, more⟩ := Loop.read_ok ran
  rw [Loop.readIn] at more
  obtain ⟨_, _, _, last⟩ := Loop.read_ok more
  split at last
  · rename_i lo hi _ _
    split at last
    · rw [Loop.refsIn] at last
      obtain ⟨rfl, refs, rfl, _, values⟩ := Loop.prepared (k := fun refs =>
        backTo inside {pt with phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none)}) last
      rw [plain] at values
      refine .inr ⟨_, rfl, backSaved (inside := inside) (a := a) (refs := refs)
        (bounds := some (lo, hi)) ?_ {pt with phase := loopLaunchPhase}⟩
      exact fun x hx => (values x hx).resolve_left List.not_mem_nil
    · rw [Loop.gotoIn] at last
      simp only [execRow] at last
      cases last
      exact .inl (emptyBack inside (pt := {pt with phase := leavePhase 1}) bare)
  · cases inside <;> cases last

private theorem plainSaves {inside : Option MemberAt} (texts : ReaderTexts c.base.params c.base.source)
    (bare : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s)
    (plain : r.redirect = [])
    (ran : execRow r (Loop.withinFrame inside a (c.plainRow pt a)) t [] = .ok u es ctl) :
    Saves u a ctl := by
  let K := Control.Settled (fun q : SourcePt => q.caller = none)
  have ordinary : ∀ row, RowEnds K RowFine row →
      execRow r (Loop.withinFrame inside a row) t [] = .ok u es ctl → Saves u a ctl := by
    intro row ends run
    left
    cases inside with
    | none =>
      have empty : ∀ q : SourcePt, q.caller = none → EmptyRefs q := by
        intro q eq
        simp [EmptyRefs, SourcePt.refs, eq]
      have h := ends.exec run
      cases ctl <;> simp only [K, Control.Settled] at h ⊢
      case overlap => exact ⟨fun e he => empty _ (h.1 e he), empty _ h.2⟩
      all_goals first | exact h | exact empty _ h | exact ⟨empty _ h.1, empty _ h.2⟩ | exact ⟨h.1, empty _ h.2⟩
    | some w =>
      exact (w.row_ends a (K' := Control.Settled EmptyRefs) (movedEmpty w a) (by decide +kernel) ends).exec run
  have source : RowEnds K RowFine (sourceRowOf c.base.params c.base.source posInfo pt a) :=
    sourceRowWith_ends (G := fun q : SourcePt => q.caller = none) (mk := fun q _ => q) texts (fun _ _ h => h) posInfo bare (stands _ _ _) a
  unfold SiteCode.plainRow at ran
  split at ran
  · exact ordinary _ source ran
  split at ran
  · exact headerSaves plain bare ran
  split at ran
  · refine ordinary _ ?_ ran
    unfold loopEndRow
    split
    · exact .outside _ (by decide +kernel)
    · refine .read _ _ fun _ => ?_
      split
      · exact .write _ _ _ (.finish _ bare)
      · exact .outside _ (by decide +kernel)
  split at ran
  · refine ordinary _ ?_ ran
    unfold edge
    repeat' first
      | exact .outside _ (by decide +kernel)
      | exact .finish _ rfl
      | dsimp only
      | split
  · exact ordinary _ source ran

private theorem siteSaves {site : SourceSite} {prm : RowParams} {src : Source}
    (plain : r.redirect = [])
    (ran : execRow r (siteRow prm src site pt a) t [] = .ok u es ctl) : Saves u a ctl := by
  unfold siteRow at ran
  split at ran
  · cases ran
  split at ran
  · split at ran
    rotate_left
    · obtain ⟨rfl, refs, rfl, _, values⟩ := Loop.prepared
        (k := fun refs => {pt with caller := some (.launch none refs pt.inside)}) ran
      rw [plain] at values
      have saved : Saved u (homeIn pt.inside a) refs :=
        fun x hx => (values x hx).resolve_left List.not_mem_nil
      exact .inr ⟨_, rfl, saved.launch pt none pt.inside⟩
    split at ran
    · cases ran
    rename_i ms ok
    split at ran
    · cases ran
    simp only [execRow] at ran
    cases ran
    left
    refine ⟨?_, emptyBack _ rfl⟩
    intro e he
    obtain ⟨pos, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    unfold siteMember at made
    repeat' split at made
    all_goals first | (cases made; done) | (cases made; rfl) | (cases made; exact emptyNext _ rfl)
  · split at ran
    · simp only [execRow] at ran
      cases ran
      left
      refine ⟨?_, emptyBack _ rfl⟩
      intro e he
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact emptyNext _ rfl
    · cases ran

theorem saves {b : Started SiteCode} {ty : SourceTyping}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (good : b.code.Good pt) (plain : r.redirect = [])
    (ran : execRow r (Code.rowAt b pt a) t [] = .ok u es ctl) : Saves u a ctl := by
  change execRow r (b.code.rowAt pt a) t [] = _ at ran
  cases site : b.code.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site] at ran
    exact siteSaves plain ran
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role] at ran
      exact plainSaves (inside := none) texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) plain ran
    | some who =>
      cases who with
      | call =>
        rcases call_row accepts texts once good role ran with rfl | ⟨_, _, _, rfl, bare, _⟩
        · exact .inl True.intro
        · exact .inl ⟨by simp [EmptyRefs, SourcePt.refs, bare], rfl⟩
      | launch => simp [SiteCode.Good, role, site] at good
      | member w =>
        have placed := good.placed
        simp only [SiteCode.Placed, role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte] at ran
        split at ran
        · obtain ⟨rfl, _⟩ := Loop.handBack plain ran
          exact .inl True.intro
        · rename_i phase
          exact plainSaves (c := b.code.marking) (inside := some w) (marking_texts texts) rfl
            (fun fn pi s found info rows => marking_stands
              (good_stands (pt := pt) accepts texts once good
                (.inr ⟨⟨w, role⟩, by simpa using phase⟩) fn pi s found info rows)) plain ran

#print axioms saves

end Kernel.DescribeProof.MemberStacks
