module

public import Whitefoot.DescribeProof.MemberLoopCopies
public import Whitefoot.DescribeProof.MemberLaunchTargets

/-!
# Which controls can put saved references in a frame?

Only a direct transfer after reading the referenced slots can do so.
In particular neither a return address nor an entry can have saved copies.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs RowReasons SourceJoins

/-- Keep the unfiltered list of a run until installation. An empty list
still distinguishes a preparation from an ordinary continuation. -/
def bundle (q : SourcePt) : Option (List (String × Held)) :=
  match q.caller with
  | some (.launch none refs _) => some refs
  | some (.launch (some _) _ _) => some q.refs
  | _ => none

def EmptyRefs (q : SourcePt) : Prop := bundle q = none

def Recorded (c : SiteCode) (q : SourcePt) : Prop :=
  ∀ refs inside, q.caller = some (.launch none refs inside) →
    ∀ site, c.siteAt q = some site → ∀ fn, c.base.source.fn? site.fn = some fn →
      refs.map Prod.fst = usedRefs fn site.positions

/-- What a frame carries to a launch has names its site, or loop, read. -/
def Listed (c : SiteCode) (q : SourcePt) : Prop :=
  ∀ x ∈ (bundle q).getD [], ∃ f ∈ c.base.source.fns, ∃ ps, x.1 ∈ usedRefs f ps

theorem EmptyRefs.listed {q : SourcePt} (h : EmptyRefs q) (c : SiteCode) : Listed c q := by
  intro x hx
  rw [show bundle q = none from h] at hx
  cases hx

theorem EmptyRefs.recorded {q : SourcePt} (h : EmptyRefs q) (c : SiteCode) : Recorded c q := by
  intro refs inside role
  simp [EmptyRefs, bundle, role] at h

theorem bundle_filtered (q : SourcePt) : q.refs ⊆ (bundle q).getD [] := by
  intro x hx
  unfold bundle
  cases role : q.caller with
  | none => simp [SourcePt.refs, role] at hx
  | some who =>
    cases who with
    | member | call => simp [SourcePt.refs, role] at hx
    | launch bounds refs inside =>
      cases bounds with
      | some => exact hx
      | none =>
        unfold SourcePt.refs at hx
        rw [role] at hx
        exact (List.mem_filter.mp hx).1

def Saves (code : SiteCode) (s : Store) (a : ActId) (ctl : Control SourcePt) : Prop :=
  ctl.Settled EmptyRefs ∨ ∃ q, ctl = .goto q ∧ (Recorded code q ∧ Listed code q) ∧
    SavedRefs s (homeIn q.inside a) ((bundle q).getD [])

variable {pt : SourcePt} {c : SiteCode} {a : ActId} {r : StrandReach} {t u : Store}
  {es : List RowEvent} {ctl : Control SourcePt}

private theorem emptyNext (w : MemberAt) (plain : pt.caller = none) : EmptyRefs (w.next pt) := by
  unfold MemberAt.next
  rw [plain]
  split <;> rfl

private theorem emptyBack (inside : Option MemberAt) (plain : pt.caller = none) :
    EmptyRefs (backTo inside pt) := by
  cases inside with
  | none => simp [EmptyRefs, backTo, bundle, plain]
  | some w => exact emptyNext w plain

private theorem movedEmpty (w : MemberAt) (a : ActId) (d : Control SourcePt)
    (h : d.Settled (fun q => q.caller = none)) : (w.control a d).Settled EmptyRefs := by
  have free : ∀ q : SourcePt, q.caller = none → EmptyRefs q := by
    intro q eq
    simp [EmptyRefs, bundle, eq]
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

private theorem headerSaves {code : SiteCode} {fn : SourceFn} {inside : Option MemberAt}
    (plain : r.redirect = []) (bare : pt.caller = none) (of : fn ∈ code.base.source.fns)
    (ran : execRow r (Loop.withinFrame inside a (loopHeaderRow fn pt a)) t [] = .ok u es ctl) :
    Saves code u a ctl := by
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
      obtain ⟨rfl, refs, rfl, names, values⟩ := Loop.prepared (k := fun refs =>
        backTo inside {pt with phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none)}) last
      rw [plain] at values
      have saved : SavedRefs u (homeIn inside a) refs :=
        fun x hx => (values x hx).resolve_left List.not_mem_nil
      have filtered := backSaved (inside := inside) (a := a) (bounds := some (lo, hi))
        saved {pt with phase := loopLaunchPhase}
      refine .inr ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
      · intro rs w role
        cases inside with
        | none => cases role
        | some w =>
          simp only [backTo, MemberAt.next] at role
          split at role <;> cases role
      · intro x hx
        refine ⟨fn, of, [pt.pos], ?_⟩
        have given : x ∈ refs := by
          cases inside with
          | none => exact (List.mem_filter.mp hx).1
          | some w =>
            simp only [backTo, MemberAt.next] at hx
            split at hx
            · exact (List.mem_filter.mp hx).1
            · cases hx
        have mem := List.mem_map_of_mem (f := Prod.fst) given
        rw [names] at mem
        exact mem
      · let q := backTo inside {pt with phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none)}
        have eq : (bundle q).getD [] = q.refs := by
          unfold q
          cases inside with
          | none => rfl
          | some w =>
            simp only [backTo, MemberAt.next]
            split <;> rfl
        rw [eq]
        exact filtered
    · rw [Loop.gotoIn] at last
      simp only [execRow] at last
      cases last
      exact .inl (emptyBack inside (pt := {pt with phase := leavePhase 1}) bare)
  · cases inside <;> cases last

private theorem plainSaves {code : SiteCode} {inside : Option MemberAt} (one : c.base.source = code.base.source)
    (texts : ReaderTexts c.base.params c.base.source)
    (bare : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s)
    (plain : r.redirect = [])
    (ran : execRow r (Loop.withinFrame inside a (c.plainRow pt a)) t [] = .ok u es ctl) :
    Saves code u a ctl := by
  let K := Control.Settled (fun q : SourcePt => q.caller = none)
  have ordinary : ∀ row, RowEnds K RowFine row →
      execRow r (Loop.withinFrame inside a row) t [] = .ok u es ctl → Saves code u a ctl := by
    intro row ends run
    left
    cases inside with
    | none =>
      have empty : ∀ q : SourcePt, q.caller = none → EmptyRefs q := by
        intro q eq
        simp [EmptyRefs, bundle, eq]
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
  rename_i found
  split at ran
  · exact headerSaves plain bare (one ▸ List.mem_of_find?_eq_some found) ran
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

/-- When the site is found inside a member, the region test already
succeeds for every run starting at this same position. -/
private theorem sameSite {site : SourceSite} (good : c.Good pt)
    (at_ : c.siteAt pt = some site) (form : site.form = .run) (refs : List (String × Held)) :
    c.siteAt {pt with caller := some (.launch none refs pt.inside)} = some site := by
  have strict := run_strict at_ good form
  have listed := List.find?_some at_
  rw [← at_]
  unfold SiteCode.siteAt
  congr 1
  funext z
  cases role : pt.caller with
  | none => cases z.form <;> rfl
  | some r =>
    cases r with
    | call => simp [form, role] at listed
    | launch bounds _ _ =>
      cases bounds with
      | none => cases z.form <;> rfl
      | some => simp [form, role] at listed
    | member w =>
      have ne := strict w (by simp [SourcePt.inside, role])
      by_cases same : z.first = pt.pos
      · cases z.form <;> try rfl
        simp [same, bne_iff_ne.mpr ne]
      · simp only [beq_eq_false_iff_ne.mpr same, Bool.and_false, Bool.false_and]

private theorem siteSaves {site : SourceSite} (good : c.Good pt) (at_ : c.siteAt pt = some site)
    (plain : r.redirect = [])
    (ran : execRow r (siteRow c.base.params c.base.source site pt a) t [] = .ok u es ctl) :
    Saves c u a ctl := by
  unfold siteRow at ran
  split at ran
  · cases ran
  rename_i fn body
  split at ran
  · rename_i form
    split at ran
    rotate_left
    · obtain ⟨rfl, refs, rfl, names, values⟩ := Loop.prepared
        (k := fun refs => {pt with caller := some (.launch none refs pt.inside)}) ran
      rw [plain] at values
      have saved : SavedRefs u (homeIn pt.inside a) refs :=
        fun x hx => (values x hx).resolve_left List.not_mem_nil
      refine .inr ⟨_, rfl, ⟨?_, fun x hx => ⟨fn, List.mem_of_find?_eq_some body, site.positions, ?_⟩⟩, saved⟩
      rotate_left
      · have mem := List.mem_map_of_mem (f := Prod.fst) (show x ∈ refs from hx)
        rw [names] at mem
        exact mem
      intro rs w role z hit f found
      rw [sameSite good at_ form refs] at hit
      cases hit
      rw [body] at found
      cases found
      cases role
      exact names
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
    (ran : execRow r (Code.rowAt b pt a) t [] = .ok u es ctl) : Saves b.code u a ctl := by
  change execRow r (b.code.rowAt pt a) t [] = _ at ran
  cases site : b.code.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site] at ran
    exact siteSaves good site plain ran
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role] at ran
      exact plainSaves (inside := none) rfl texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) plain ran
    | some who =>
      cases who with
      | call =>
        rcases call_row accepts texts once good role ran with rfl | ⟨_, _, _, rfl, bare, _⟩
        · exact .inl True.intro
        · exact .inl ⟨by simp [EmptyRefs, bundle, bare], rfl⟩
      | launch => simp [SiteCode.Good, role, site] at good
      | member w =>
        have placed := good.placed
        simp only [SiteCode.Placed, role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte] at ran
        split at ran
        · obtain ⟨rfl, _⟩ := Loop.handBack plain ran
          exact .inl True.intro
        · rename_i phase
          exact plainSaves (c := b.code.marking) (inside := some w) rfl (marking_texts texts) rfl
            (fun fn pi s found info rows => marking_stands
              (good_stands (pt := pt) accepts texts once good
                (.inr ⟨⟨w, role⟩, by simpa using phase⟩) fn pi s found info rows)) plain ran

#print axioms saves

end Kernel.DescribeProof.MemberStacks
