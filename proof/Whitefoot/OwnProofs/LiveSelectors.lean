import Whitefoot.OwnProofs.LiveTargets

/-!
# Part L4, block E (#1070): valid references depend on live key sets

Each key set a reference the analysis holds valid depends on is rooted at a
binding the state holds live [PRE-1, REF-2, OWN-17], as each of its locations
is (`LiveTargets`). A consumption of the set's owner and a scope exit end
every reference that depends on a set they kill. A formation depends on the
sets its operands' holders depend on and on the set it reads, whose root the
access finds live. A join keeps a reference valid only where every incoming
edge does, over one liveness, and a loop head holds invalid a reference whose
summary depends on a set not live there [REF-1].
-/

namespace Kernel
namespace LiveSelectors

open Joins LiveTargets

variable {Ty : Type}

/-- Every key set every valid holder depends on has a live root. -/
def SelectorsLive (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ d ∈ h.dependencies, LiveRoot a.live d.selector.root

theorem SelectorsLive.same {a b : AState Ty} (ha : SelectorsLive a) (hh : b.holders = a.holders)
    (hl : ∀ y ∈ a.live, y ∈ b.live) : SelectorsLive b := by
  intro h hm hv d hd y hy
  exact hl y (ha h (hh ▸ hm) hv d hd y hy)

theorem SelectorsLive.bind {a : AState Ty} (ha : SelectorsLive a) (x : String) :
    SelectorsLive (a.bind x) := by
  refine SelectorsLive.same (b := a.bind x) ha rfl ?_
  intro y hy
  simp only [AState.bind]
  split
  · exact hy
  · exact List.mem_append_left _ hy

/-- The key sets of what is bound matter only where the body may read
through it. -/
theorem SelectorsLive.bindSelected {a : AState Ty} (ha : SelectorsLive a) (x : String) (ls : List (Loc Ty))
    (subjects : RefSubjects Ty) {capturedRange unread : Bool} {deps : List (SelectionDep Ty)}
    (hd : unread = false → ∀ d ∈ deps, LiveRoot a.live d.selector.root) :
    SelectorsLive (a.bindRef x ls subjects capturedRange deps unread) := by
  intro h hm hv d hd'
  simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
  rcases hm with ⟨hm, _⟩ | rfl
  · exact ha h hm hv d hd'
  · cases unread
    · exact hd rfl d hd'
    · cases hv

theorem SelectorsLive.bindRef {a : AState Ty} (ha : SelectorsLive a) (x : String) (ls : List (Loc Ty))
    (subjects : RefSubjects Ty) {capturedRange unread : Bool} {deps : List (SelectionDep Ty)}
    (hd : ∀ d ∈ deps, LiveRoot a.live d.selector.root) :
    SelectorsLive (a.bindRef x ls subjects capturedRange deps unread) :=
  ha.bindSelected x ls subjects fun _ => hd

/-- A place extended by steps that do not begin with a referent step
starts at a referent exactly where the place does. -/
theorem extend_steps (p : RPlace Ty) (ss : List (StepR Ty)) (hs : ∀ rest, ss ≠ .deref :: rest) :
    ∀ r rest, (p.extend ss).root = .binding r → (p.extend ss).steps = .deref :: rest →
      ∃ tail, p.steps = .deref :: tail := by
  intro r rest _ he
  cases hp : p.steps with
  | nil =>
    have hss : ss = .deref :: rest := by simpa [RPlace.extend, hp] using he
    exact absurd hss (hs rest)
  | cons s tail =>
    have hst : s = .deref ∧ tail ++ ss = rest := by simpa [RPlace.extend, hp] using he
    exact ⟨tail, by rw [hst.1]⟩

section
variable [DecidableEq Ty]

/-! ## Invalidations -/

theorem mem_invalidate_selectors {a : AState Ty} {c : Ctx Ty} {e : InvEv (Loc Ty) String} {why : String}
    {h : Holder Ty} (hm : h ∈ (a.invalidate c e why).holders) (hv : h.invalid = none) :
    h ∈ a.holders ∧ ∀ d ∈ h.dependencies,
      invalidates { staticRel c with properPrefix := (staticRel c).prefixOrSelf } e d.selector = false := by
  simp only [AState.invalidate, List.mem_map] at hm
  obtain ⟨g, hg, he⟩ := hm
  split at he
  · subst he
    simp at hv
  · rename_i hc
    subst he
    refine ⟨hg, fun d hd => ?_⟩
    have hn : g.refused = false := by simp [Holder.refused, hv]
    rw [hn, Bool.not_false, Bool.true_and] at hc
    cases hb : invalidates { staticRel c with properPrefix := (staticRel c).prefixOrSelf } e d.selector
    · rfl
    · have hit : g.endedBy c e = true := by
        simp only [Holder.endedBy, Bool.or_eq_true]
        exact .inr (List.any_eq_true.mpr ⟨d, hd, hb⟩)
      exact absurd hit hc

theorem SelectorsLive.invalidate {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty)
    (e : InvEv (Loc Ty) String) (why : String) : SelectorsLive (a.invalidate c e why) := by
  intro h hm hv d hd
  exact ha h (mem_invalidate_selectors hm hv).1 hv d hd

theorem SelectorsLive.consume {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (p : RPlace Ty) :
    SelectorsLive (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · rename_i x _
    intro h hm hv d hd y hy
    obtain ⟨hin, hno⟩ := mem_invalidate_selectors (a := a) (c := c) (e := .consume (.path (wholeOf x))) hm hv
    have hlive := ha h hin hv d hd y hy
    have hne : y ≠ x := by
      rintro rfl
      have hit := whole_hits c y hy
      have same : invalidates (staticRel c) (.consume (.path (wholeOf y))) d.selector = false := hno d hd
      rw [hit] at same
      cases same
    exact (List.mem_erase_of_ne hne).mpr hlive
  · exact fold_inv SelectorsLive ha (fun _ h _ _ => h.invalidate _ _ _)

theorem SelectorsLive.scopeExit {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (names : List String)
    (why : String) : SelectorsLive ((a.invalidate c (.scopeEnd names) why).exit names) := by
  intro h hm hv d hd y hy
  simp only [AState.exit, List.mem_filter] at hm
  obtain ⟨hin, _⟩ := hm
  obtain ⟨hin', hno⟩ := mem_invalidate_selectors hin hv
  have hlive := ha h hin' hv d hd y hy
  simp only [AState.exit]
  refine List.mem_filter.mpr ⟨hlive, ?_⟩
  cases hc : names.contains y with
  | false => rfl
  | true =>
    exfalso
    have h1 := List.any_eq_false.mp (hno d hd) y (List.contains_iff_mem.mp hc)
    simp [staticRel, hy] at h1

theorem SelectorsLive.write {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (p : RPlace Ty) :
    SelectorsLive (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv SelectorsLive ha (fun _ h _ _ => h.invalidate _ _ _)

theorem SelectorsLive.window {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : SelectorsLive (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  exact fold_inv SelectorsLive ha (fun _ h _ _ => h.invalidate _ _ _)

theorem SelectorsLive.leaf {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (l : Leaf Ty) :
    SelectorsLive (useLeaf c a l).1 := by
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

theorem SelectorsLive.leaves {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    SelectorsLive (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => SelectorsLive pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact SelectorsLive.leaf hs c l

theorem SelectorsLive.call {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (d : List String) : SelectorsLive (callStep c a args ws d).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : SelectorsLive z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => SelectorsLive pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact SelectorsLive.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : SelectorsLive (ws.foldl (writeEffect c) s) :=
      fold_inv SelectorsLive (show SelectorsLive s from hz) (fun _ h _ _ => h.write _ _)
    simp only
    exact fold_inv SelectorsLive (fold_inv SelectorsLive hw (fun _ h _ _ => h.window _ _ _ _))
      (fun _ h _ _ => (h.write _ _).bind _)

theorem SelectorsLive.pop {a : AState Ty} (ha : SelectorsLive a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    SelectorsLive (popStep c a p x).1 := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : SelectorsLive (a.recordWrite (resolve a p)) := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _

/-! ## What a formation depends on -/

theorem access_of_formation {a : AState Ty} {c : Ctx Ty} {p : RPlace Ty}
    (hok : formationRejection c a p = none) (read : a.unreadAt c p = false) : accessRejection c a p = none := by
  refine selection_access ?_ read
  have hrr : refToRefRejection c p = none := by
    cases h : refToRefRejection c p with
    | none => rfl
    | some r => simp [formationRejection, h] at hok
  cases h : selectionRejection c a p with
  | none => rfl
  | some r => simp [formationRejection, hrr, h] at hok

/-- A place read through a valid reference depends on the key sets its
holder depends on, a place that extends it as well. -/
theorem dependencies_live {a : AState Ty} (ha : SelectorsLive a) {c : Ctx Ty} {p q : RPlace Ty}
    (hok : accessRejection c a p = none) (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hroot : q.root = p.root)
    (hsteps : ∀ r rest, q.root = .binding r → q.steps = .deref :: rest →
      ∃ tail, p.steps = .deref :: tail) :
    ∀ d ∈ dependenciesOf a q, LiveRoot a.live d.selector.root := by
  have hnp : namesPart p = false := by
    cases h : namesPart p with
    | false => rfl
    | true => simp [accessRejection, placeRejection, h] at hok
  intro d hmem
  unfold dependenciesOf at hmem
  split at hmem
  · rename_i r rest hr he
    obtain ⟨tail, htail⟩ := hsteps r rest hr he
    have hpr : p.root = .binding r := by rw [← hroot]; exact hr
    split at hmem
    · rename_i g hg
      by_cases hrf : c.body.isRef r = true
      · have hh : holderOf c p = some r := by simp [holderOf, hpr, htail, hrf]
        have hv : g.invalid = none := by
          cases hgi : g.invalid with
          | none => rfl
          | some w => cases w <;> simp [accessRejection, placeRejection, hnp, hh, hg, hgi] at hok
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hmem
        exact ha g (List.mem_of_find?_eq_some hg) hv d' hd'
      · have hh : holderOf c p = none := by simp [holderOf, hpr, htail, hrf]
        simp [writtenSteps, hh, htail] at hd
    · simp at hmem
  · simp at hmem

theorem SelectorsLive.form {a : AState Ty} (ha : SelectorsLive a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (hd : (!(writtenSteps c p).2.contains .deref) = true) :
    SelectorsLive (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · rename_i hok
    exact ha.bindSelected x _ _ fun read =>
      dependencies_live (q := p) ha (access_of_formation hok read) hd rfl (fun _ rest _ h => ⟨rest, h⟩)

theorem SelectorsLive.range {a : AState Ty} (ha : SelectorsLive a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (lo hi : Sym) (hd : (!(writtenSteps c p).2.contains .deref) = true) :
    SelectorsLive (formRange c a x p lo hi).1 := by
  unfold formRange
  split
  · exact ha
  · rename_i t ht
    refine ha.form (p := p.extend [.range t lo hi]) x ?_
    cases p with
    | mk root steps =>
      cases steps with
      | nil => cases root <;> simp [writtenSteps, holderOf, RPlace.extend]
      | cons first rest =>
        have he : holderOf c (RPlace.extend ⟨root, first :: rest⟩ [.range t lo hi]) =
            holderOf c ⟨root, first :: rest⟩ := by cases root <;> cases first <;> rfl
        unfold writtenSteps at hd ⊢
        rw [he]
        cases hh : holderOf c ⟨root, first :: rest⟩ <;>
          simpa [hh, RPlace.extend, List.contains_append] using hd

/-- An entries reference depends on the sets its map's holder depends on,
on the set it reads and on those the set's own holder depends on [PRE-1]. -/
theorem SelectorsLive.entries {a : AState Ty} (ha : SelectorsLive a) (ht : TargetsLive a) {c : Ctx Ty}
    {m keys : RPlace Ty} (x : String) (i : Sym)
    (hm : formationRejection c a m = none) (hk : formationRejection c a keys = none)
    (hdm : (!(writtenSteps c m).2.contains .deref) = true)
    (hdk : (!(writtenSteps c keys).2.contains .deref) = true)
    (hdecl : ∀ y, keys.root = .binding y → c.body.isOwn y = true ∨
      (c.body.isRef y = true ∧ (keys.steps ≠ [] → keys.steps.head? = some .deref))) :
    SelectorsLive (a.bindEntries c x m keys i) := by
  unfold AState.bindEntries
  refine ha.bindSelected x _ _ ?_
  intro read d hd
  obtain ⟨readMap, readKeys⟩ := Bool.or_eq_false_iff.mp read
  rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with inherited | fresh
  · exact dependencies_live (q := m.extend [.keys i]) ha (access_of_formation hm readMap) hdm rfl
      (extend_steps m _ (by intro rest h; cases h)) d inherited
  · obtain ⟨t, _, hfresh⟩ := List.mem_flatMap.mp fresh
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hfresh
    rcases List.mem_append.mp hk' with direct | via
    · have root := formed_live (track := fun _ => True) ht.tracked hk readKeys hdk (fun y hy _ => hdecl y hy) k direct
      intro y hy
      exact root y hy trivial
    · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp via
      exact dependencies_live (q := keys) ha (access_of_formation hk readKeys) hdk rfl
        (fun _ rest _ h => ⟨rest, h⟩) d' hd'

/-! ## Every event -/

theorem SelectorsLive.event {a : AState Ty} (ha : SelectorsLive a) (ht : TargetsLive a) (c : Ctx Ty)
    {prog : OwnProgram Ty} {fn : Nat} (e : Ev Ty) (hf : EvFormed c prog fn e) :
    SelectorsLive (evStep c a e).1 := by
  cases e with
  | init => exact ((ha.leaves _ _).write _ _).bind _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws []
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | test | storeRef | branch | transfer => exact ha
  | formRef x p => exact ha.form x hf.referent
  | formRange x p lo hi => exact ha.range x lo hi hf.referent
  | formEntries x m keys i =>
    have hdm := (Bool.and_eq_true_iff.mp hf.referent).1
    have hdk := (Bool.and_eq_true_iff.mp hf.referent).2
    have hkt : ∃ tk, c.body.placeTy c.tc keys = some tk := by
      have typed := hf.typed
      simp only [evTyped] at typed
      split at typed
      · rename_i t tm tk _ _ hk
        exact ⟨tk, hk⟩
      · contradiction
    have hdecl : ∀ y, keys.root = .binding y → c.body.isOwn y = true ∨
        (c.body.isRef y = true ∧ (keys.steps ≠ [] → keys.steps.head? = some .deref)) := by
      intro y hy
      obtain ⟨tk, hkt⟩ := hkt
      rcases declared_of_placeTy hkt hy with h | h
      · exact .inl h
      · refine .inr ⟨h, fun hs => ?_⟩
        have hp := hf.projections
        cases hst : keys.steps with
        | nil => exact absurd hst hs
        | cons s rest =>
          have hm := List.all_eq_true.mp hp keys (by simp [Ev.places])
          simpa [hy, h, hst] using hm
    simp only [evStep]
    split
    · rename_i hm hk
      exact ha.entries ht x i hm hk hdm hdk hdecl
    all_goals exact ha
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · rename_i hok
      unfold selectRef
      apply fold_inv (fun s : AState Ty => SelectorsLive s ∧ s.live = a.live) ⟨ha, rfl⟩ ?_ |>.1
      rintro s ⟨hs, he⟩ ⟨x, i⟩ _
      refine ⟨hs.bindRef x _ _ ?_, he⟩
      intro d hd
      rw [he]
      exact dependencies_live (q := p.extend [.payload v i]) ha hok hf.referent rfl
        (extend_steps p _ (by intro rest h; cases h)) d hd
  | select | destructure =>
    simp only [evStep]
    apply fold_inv SelectorsLive (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c (s.flatMap Src.leaves)
  | pop => exact ha.pop _ _ _
  | share => exact ((ha.leaves _ _).write _ _).bind _
  | scopeExit => exact ha.scopeExit _ _ _
  | start => exact ha.leaves _ _
  | join => exact ha
  | joinOne | input | handle => exact (ha.write _ _).bind _
  | atomicBegin x h g => exact ha.bindRef x _ _ (fun d hd => by simp at hd)
  | atomicEnd => exact ha.invalidate _ _ _

theorem SelectorsLive.events {a : AState Ty} (ha : SelectorsLive a) (ht : TargetsLive a) (c : Ctx Ty)
    {prog : OwnProgram Ty} {fn : Nat} (es : List (Ev Ty)) (hf : ∀ e ∈ es, EvFormed c prog fn e) :
    SelectorsLive (es.foldl (fun s e => (evStep c s e).1) a) := by
  have both : SelectorsLive (es.foldl (fun s e => (evStep c s e).1) a) ∧
      TargetsLive (es.foldl (fun s e => (evStep c s e).1) a) :=
    fold_inv (fun s : AState Ty => SelectorsLive s ∧ TargetsLive s) ⟨ha, ht⟩
      (fun s h e he => ⟨SelectorsLive.event h.1 h.2 c e (hf e he), TargetsLive.event h.2 c e (hf e he)⟩)
  exact both.1

end

/-! ## Joins and loop heads -/

/-- Every key set every valid holder of a list depends on meets `P`. -/
def ValidSelectors (P : Loc Ty → Prop) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, x.invalid = none → ∀ d ∈ x.dependencies, P d.selector

section
variable [DecidableEq Ty] {P : Loc Ty → Prop} {xs ys : List (Holder Ty)}

theorem ValidSelectors.join (hx : ValidSelectors P xs) (hy : ValidSelectors P ys) :
    ValidSelectors P (joinHolders xs ys) := by
  intro g hm hv d hd
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    cases hf : ys.find? (·.name == a.name) with
    | none =>
      simp only [hf] at he
      subst g
      exact (unbound_invalid a hv).elim
    | some b =>
      simp only [hf] at he
      subst g
      have hv' : a.invalid = none ∧ b.invalid = none := Ended.joined_none.mp hv
      change d ∈ (a.dependencies ++ b.dependencies).eraseDups at hd
      rcases List.mem_append.mp (List.mem_eraseDups.mp hd) with h | h
      · exact hx a ha hv'.1 d h
      · exact hy b (List.mem_of_find?_eq_some hf) hv'.2 d h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact (unbound_invalid a hv).elim

theorem ValidSelectors.edges {es : List (List (Holder Ty))} (h : ∀ xs ∈ es, ValidSelectors P xs) :
    ValidSelectors P (joinEdges es) := by
  cases es with
  | nil => intro x hx; simp [joinEdges] at hx
  | cons xs es =>
    exact fold_inv (ValidSelectors P) (h xs List.mem_cons_self)
      (fun _ g ys hy => g.join (h ys (List.mem_cons_of_mem _ hy)))

theorem summarizePart_root (t : Nat × String) (xs : List (Loc Ty)) (l : Loc Ty) :
    (summarizePart t xs l).root = l.root := by
  unfold summarizePart
  split
  · cases l <;> rfl
  · split <;> rfl

/-- A dependency a contribution leaves was in the description or has the
selector root of the incoming one. -/
theorem contributeDep_root (k : Nat) (name : String) (cur : List (SelectionDep Ty)) (d : SelectionDep Ty) :
    ∀ z ∈ contributeDep k name cur d, z ∈ cur ∨ z.selector.root = d.selector.root := by
  intro z hz
  unfold contributeDep at hz
  split at hz
  · exact .inl hz
  dsimp only at hz
  split at hz
  · exact .inl hz
  · rcases List.mem_append.mp hz with h | h
    · exact .inl (List.mem_filter.mp h).1
    · rw [List.mem_singleton.mp h]
      simp only [SelectionDep.summary]
      exact .inr (summarizePart_root _ _ _)

theorem fold_dep_root (k : Nat) (name : String) (rs : List (SelectionDep Ty)) :
    ∀ (ls : List (SelectionDep Ty)) (z : SelectionDep Ty), z ∈ rs.foldl (contributeDep k name) ls →
      z ∈ ls ∨ ∃ d ∈ rs, z.selector.root = d.selector.root := by
  induction rs with
  | nil => exact fun _ _ hz => .inl hz
  | cons r rs ih =>
    intro ls z hz
    rcases ih _ z hz with h | ⟨d, hd, he⟩
    · rcases contributeDep_root k name ls r z h with h' | h'
      · exact .inl h'
      · exact .inr ⟨r, List.mem_cons_self, h'⟩
    · exact .inr ⟨d, List.mem_cons_of_mem _ hd, he⟩

/-- A key set a loop head's conversion holds of a holder has the root of one
the holder held (`Holder.atHeader`). -/
theorem atHeader_selector_mem {k : Nat} {rb : List String} {x : Holder Ty} {d : SelectionDep Ty}
    (hd : d ∈ (x.atHeader k rb).dependencies) :
    ∃ u ∈ x.dependencies, d.selector.root = u.selector.root := by
  unfold Holder.atHeader at hd
  split at hd
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
    exact ⟨u, hu, root_atHeader _ _ _⟩
  · exact ⟨d, hd, rfl⟩

theorem ValidSelectors.atHeader {Q : SRoot → Prop} (hx : ValidSelectors (fun z => Q z.root) xs) (k : Nat)
    (rb : List String) : ValidSelectors (fun z => Q z.root) (xs.map (Holder.atHeader k rb)) := by
  intro x hm hv d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  rw [Holder.atHeader_invalid] at hv
  obtain ⟨u, hu, hr⟩ := atHeader_selector_mem hd
  show Q d.selector.root
  rw [hr]
  exact hx e he hv u hu

theorem ValidSelectors.entering {Q : SRoot → Prop} (hx : ValidSelectors (fun z => Q z.root) xs) (k : Nat)
    (rb : List String) : ValidSelectors (fun z => Q z.root) (xs.map (Holder.joinEntering k rb)) := by
  intro x hm hv d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinEntering_invalid] at hv
  rw [Holder.joinEntering_dependencies] at hd
  exact hx e he hv d hd

/-- A key set a head's joined description holds has the root of one it was
joined from (`Holder.joinKeySets`). -/
theorem joinKeySets_selector_mem {k : Nat} {rb : List String} {x : Holder Ty} {d : SelectionDep Ty}
    (hd : d ∈ (x.joinKeySets k rb).dependencies) :
    ∃ u ∈ x.dependencies, d.selector.root = u.selector.root := by
  unfold Holder.joinKeySets at hd
  split at hd
  · obtain ⟨_, u, hu, _, hr⟩ := joinSelectors_mem hd
    exact ⟨u, hu, hr⟩
  · exact ⟨d, hd, rfl⟩

/-- A holder valid on entry to a loop head depends on what the entering
edges give it, or on sets its summary contributes, whose roots the header
holds live [REF-1, PRE-1]. -/
theorem enter_selectors {j : Nat} {live : List String} {x : Holder Ty}
    (hm : x ∈ enterHolders j live xs ys) (hv : x.invalid = none) :
    ∃ e ∈ xs, e.invalid = none ∧
      ∀ z ∈ x.dependencies, z ∈ e.dependencies ∨ LiveRoot live z.selector.root := by
  simp only [enterHolders, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  refine ⟨e, he, ?_⟩
  cases hg : ys.find? (·.name == e.name) with
  | none =>
    simp only [hg] at hv ⊢
    exact ⟨hv, fun z hz => .inl hz⟩
  | some g =>
    simp only [hg] at hv ⊢
    obtain ⟨both, live'⟩ := Ended.joined_none.mp hv
    cases hk : namesDeadLocal live (g.dependencies.map (·.selector)) with
    | true => cases hn : namesDeadLocal live g.targets <;> simp [hn, hk] at live'
    | false =>
      refine ⟨(Ended.joined_none.mp both).1, fun z hz => ?_⟩
      rcases fold_dep_root j e.name g.dependencies e.dependencies z hz with h | ⟨d, hd, hr⟩
      · exact .inl h
      · right
        rw [hr]
        exact live_of_names hk (List.mem_map.mpr ⟨d, hd, rfl⟩)

end

/-! ## The settled pass -/

section
variable [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
  {po : PassOut Ty} {extra : Summaries Ty}

omit [DecidableEq Ty] in
theorem entry_selectors : ∀ h ∈ (entryState b).holders, h.dependencies = [] := by
  unfold entryState
  apply fold_inv (fun s : AState Ty => ∀ h ∈ s.holders, h.dependencies = [])
  · simp
  · rintro s hs ⟨x, t, m⟩ _
    cases m with
    | own => exact hs
    | ref =>
      intro h hm
      simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
      rcases hm with ⟨hm, _⟩ | rfl
      · exact hs h hm
      · rfl

theorem entry_input_selectors (c : Ctx Ty) (ps : List (AState Ty)) (summary : List (Holder Ty))
    (hc0 : c.node = 0) : SelectorsLive (passInput c ps summary).1 := by
  unfold passInput
  split
  · intro h hm hv z' hz' y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    rw [Holder.joinKeySets_invalid] at hv
    obtain ⟨z, hz, hr⟩ := joinKeySets_selector_mem hz'
    rw [hr] at hy
    obtain ⟨e, he, _, hd⟩ := enter_selectors hg hv
    rcases hd z hz with h1 | h1
    · obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
      rw [Holder.joinEntering_dependencies] at h1
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he1
      obtain ⟨u, hu, _⟩ := atHeader_selector_mem h1
      rw [entry_selectors e0 he0] at hu
      cases hu
    · exact h1 y hy
  · rename_i hne
    simp [hc0] at hne

theorem input_selectors (c : Ctx Ty) {ps : List (AState Ty)} (summary : List (Holder Ty)) (hc0 : c.node ≠ 0)
    (hjoin : ValidSelectors (fun z => LiveRoot (joinLive c ps).1.live z.root) (joinEdges (ps.map (·.holders)))) :
    SelectorsLive (passInput c ps summary).1 := by
  unfold passInput
  split
  · rename_i h0
    simp [hc0] at h0
  · dsimp only
    split
    · intro h hm hv z' hz' y hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [Holder.joinKeySets_invalid] at hv
      obtain ⟨z, hz, hr⟩ := joinKeySets_selector_mem hz'
      rw [hr] at hy
      obtain ⟨e, he, hev, hd⟩ := enter_selectors hg hv
      rcases hd z hz with h1 | h1
      · exact ((hjoin.atHeader c.node (reboundAt c.body c.node)).entering c.node (reboundAt c.body c.node))
          e he hev z h1 y hy
      · exact h1 y hy
    · exact hjoin

/-- The settled pass keeps each key set a valid reference depends on live
on entry to and after each node. -/
theorem pass_selectors_live {prog : OwnProgram Ty} {fn : Nat} {ask : Nat → Nat → Query Ty → Bool}
    (hp : FinalPass (fun _ => True) tc (ask fn) b (analyzeBody tc (ask fn) b).pass extra)
    (hform : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    (hn : NodesFormed tc (ask fn) prog fn b) (j : Nat) (hj : j < b.nodes.length) :
    SelectorsLive (input tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 ∧
      SelectorsLive (output tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hrec := hp.atNode hj
    have hi : SelectorsLive (input tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
      by_cases hz : j = 0
      · subst hz
        exact entry_input_selectors (ctxAt tc (ask fn) b 0) _ _ rfl
      · have hc0 : (ctxAt tc (ask fn) b j).node ≠ 0 := hz
        have hgood : ∀ s ∈ incoming b (analyzeBody tc (ask fn) b).pass j, Joins.Good (fun _ => True) s := by
          intro s hmem
          obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hmem
          exact hp.outGood (Nat.lt_trans (earlier hi) hj) he
        have hlive : ∀ s ∈ incoming b (analyzeBody tc (ask fn) b).pass j, SelectorsLive s := by
          intro s hmem
          obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hmem
          have lt := earlier hi
          have hle := Nat.lt_trans lt hj
          rw [(hp.atNode hle).after] at he
          have eq : (output tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass i).1 = s := Option.some.inj he
          rw [← eq]
          exact (ih i lt hle).2
        have hclean := input_clean hc0 (hrec.clean hp.clean)
        have hclosed := closed_at hform hb hj hrec.before
        have heq := join_live (ctxAt tc (ask fn) b j) hgood hclosed.1 hclean
        apply input_selectors (ctxAt tc (ask fn) b j) _ hc0
        apply ValidSelectors.edges
        intro xs hxs
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hxs
        intro x hx hv z hz y hy
        exact (heq s hs y).mp (hlive s hs x hx hv z hz y hy)
    refine ⟨hi, ?_⟩
    unfold output
    rw [passEvents_fst]
    have targets := (pass_live hp hform hb hn j hj).1
    exact hi.events targets _ _ (hn j hj)

end

end LiveSelectors
end Kernel
