import Whitefoot.OwnProofs.Joins

/-!
# Part L4, block D, part 4b (#1013): valid references name live local roots

Every location of a reference the analysis holds valid that is rooted at an
own-mode binding names a binding the state holds live [REF-1, REF-2, OWN-17].
With typed formations the proof covers every local root. The same induction
tracks either set of names, using declarations only at formation.
A formation reads a live root or a valid reference's locations; a
consumption of an owner and a scope exit end every reference into the
bindings they kill; a join keeps a reference valid only where every
incoming edge does, over one liveness; and a loop head holds invalid a
reference whose summary names a binding not live there [REF-1].
-/

namespace Kernel
namespace LiveTargets

open Joins

variable {Ty : Type}

/-- A root that is a local binding names one `live` holds. -/
def LiveRoot (live : List String) (r : SRoot) : Prop := ∀ y, r = .binding y → y ∈ live

/-- Every location of every valid holder has a live root. -/
def TargetsLive (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ l ∈ h.targets, LiveRoot a.live l.root

variable {track : String → Prop}

/-- Restrict the liveness obligation to the binding names being tracked. -/
def TrackedRoot (track : String → Prop) (live : List String) (r : SRoot) : Prop :=
  Allowed (fun x => track x → x ∈ live) r

def TrackedLive (track : String → Prop) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ l ∈ h.targets, TrackedRoot track a.live l.root

theorem TargetsLive.tracked {a : AState Ty} (ha : TargetsLive a) : TrackedLive track a :=
  fun h hm hv l hl y hy _ => ha h hm hv l hl y hy

theorem TrackedLive.all {a : AState Ty} (ha : TrackedLive (fun _ => True) a) : TargetsLive a :=
  fun h hm hv l hl y hy => ha h hm hv l hl y hy trivial

theorem root_extend (l : Loc Ty) (ss : List (StepR Ty)) : (l.extend ss).root = l.root := by
  cases l <;> rfl

theorem TrackedLive.same {a b : AState Ty} (ha : TrackedLive track a) (hh : b.holders = a.holders)
    (hl : ∀ y ∈ a.live, y ∈ b.live) : TrackedLive track b := by
  intro h hm hv l hl' y hy ht
  exact hl y (ha h (hh ▸ hm) hv l hl' y hy ht)

theorem TrackedLive.bind {a : AState Ty} (ha : TrackedLive track a) (x : String) : TrackedLive track (a.bind x) := by
  refine TrackedLive.same (b := a.bind x) ha rfl ?_
  intro y hy
  simp only [AState.bind]
  split
  · exact hy
  · exact List.mem_append_left _ hy

theorem TrackedLive.bindRef {a : AState Ty} (ha : TrackedLive track a) (x : String) {ls : List (Loc Ty)}
    (hl : ∀ l ∈ ls, TrackedRoot track a.live l.root) (subjects : RefSubjects Ty := {})
    {capturedRange : Bool} {deps : List (SelectionDep Ty)} : TrackedLive track (a.bindRef x ls subjects capturedRange deps) := by
  intro h hm hv l hl'
  simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
  rcases hm with ⟨hm, _⟩ | rfl
  · exact ha h hm hv l hl'
  · exact hl l hl'

/-! ## Contributions keep the roots of what they join -/

section
variable [DecidableEq Ty]

theorem contribute_root (t : Nat × String) (cur : List (Loc Ty)) (l : Loc Ty) :
    ∀ z ∈ contribute t cur l, z ∈ cur ∨ z.root = l.root := by
  intro z hz
  unfold contribute at hz
  split at hz
  · exact .inl hz
  let same := cur.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
  change z ∈ (if same.isEmpty then cur ++ [l.asOwn t] else
    if same == [cov] then cur else cur.filter (·.root != l.root) ++ [cov]) at hz
  split at hz
  · rcases List.mem_append.mp hz with h | h
    · exact .inl h
    · exact .inr (by rw [List.mem_singleton.mp h]; cases l <;> rfl)
  split at hz
  · exact .inl hz
  · rcases List.mem_append.mp hz with h | h
    · exact .inl (List.mem_filter.mp h).1
    · rw [List.mem_singleton.mp h]
      exact .inr rfl

theorem fold_root (t : Nat × String) (rs : List (Loc Ty)) :
    ∀ (ls : List (Loc Ty)) (z : Loc Ty), z ∈ rs.foldl (contribute t) ls → z ∈ ls ∨ ∃ l ∈ rs, z.root = l.root := by
  induction rs with
  | nil => exact fun _ _ hz => .inl hz
  | cons r rs ih =>
    intro ls z hz
    rcases ih _ z hz with h | ⟨l, hl, he⟩
    · rcases contribute_root t ls r z h with h' | h'
      · exact .inl h'
      · exact .inr ⟨r, List.mem_cons_self, h'⟩
    · exact .inr ⟨l, List.mem_cons_of_mem _ hl, he⟩

omit [DecidableEq Ty] in
theorem live_of_names {live : List String} {ls : List (Loc Ty)} (h : namesDeadLocal live ls = false)
    {l : Loc Ty} (hl : l ∈ ls) : LiveRoot live l.root := by
  intro y hy
  simpa [hy] using List.any_eq_false.mp h l hl

/-! ## Invalidations -/

theorem mem_invalidate {a : AState Ty} {c : Ctx Ty} {e : InvEv (Loc Ty) String} {why : String}
    {h : Holder Ty} (hm : h ∈ (a.invalidate c e why).holders) (hv : h.invalid = none) :
    h ∈ a.holders ∧ ∀ t ∈ h.targets, invalidates (staticRel c) e t = false := by
  simp only [AState.invalidate, List.mem_map] at hm
  obtain ⟨g, hg, he⟩ := hm
  split at he
  · subst he
    simp at hv
  · rename_i hc
    subst he
    refine ⟨hg, fun t ht => ?_⟩
    have hn : g.invalid.isNone = true := by simp [hv]
    rw [hn, Bool.true_and] at hc
    cases hb : invalidates (staticRel c) e t
    · rfl
    · have hit : g.endedBy c e = true := by
        simp only [Holder.endedBy, Bool.or_eq_true]
        exact .inl (List.any_eq_true.mpr ⟨t, ht, hb⟩)
      exact absurd hit hc

theorem TrackedLive.invalidate {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty)
    (e : InvEv (Loc Ty) String) (why : String) : TrackedLive track (a.invalidate c e why) := by
  intro h hm hv l hl
  exact ha h (mem_invalidate hm hv).1 hv l hl

/-- A consumption of a whole binding may be a prefix of every location
rooted at it, a cover's included. -/
theorem whole_hits (c : Ctx Ty) (x : String) {t : Loc Ty} (ht : t.root = .binding x) :
    invalidates (staticRel c) (.consume (.path (wholeOf x))) t = true := by
  cases t with
  | path q =>
    obtain ⟨r, ss⟩ := q
    change r = _ at ht
    subst r
    have hj : ∀ s : List (StepR Ty),
        judge c.tc c.proves (⟨.binding x, []⟩ : RPlace Ty) ⟨.binding x, s⟩ ≠ .disjoint := by
      intro s
      cases s <;> simp [judge, judgeSteps]
    have hz : levelsOf ([] : List (StepR Ty)) = 0 := rfl
    simp only [invalidates, staticRel, mayPrefixOrSelf, wholeOf, depthsUnknown_self, Bool.false_eq_true,
      ↓reduceIte, hz, Nat.zero_le, decide_true, Bool.true_or, Bool.true_and, bne_iff_ne, ne_eq]
    exact hj _
  | cover a tgt s =>
    change a.root = _ at ht
    simp [invalidates, staticRel, mayPrefixOrSelf, judgeLoc, separatedBefore, wholeOf, RPlace.take,
      judge, ht, judgeSteps]

theorem TrackedLive.consume {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (p : RPlace Ty) :
    TrackedLive track (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · rename_i x _
    intro h hm hv l hl y hy ht
    obtain ⟨hin, hno⟩ := mem_invalidate (a := a) (c := c) (e := .consume (.path (wholeOf x))) hm hv
    have hlive := ha h hin hv l hl y hy ht
    have hne : y ≠ x := by
      rintro rfl
      have hit := whole_hits c y hy
      rw [hno l hl] at hit
      cases hit
    exact (List.mem_erase_of_ne hne).mpr hlive
  · exact fold_inv (TrackedLive track) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem TrackedLive.scopeExit {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (names : List String)
    (why : String) : TrackedLive track ((a.invalidate c (.scopeEnd names) why).exit names) := by
  intro h hm hv l hl y hy ht
  simp only [AState.exit, List.mem_filter] at hm
  obtain ⟨hin, _⟩ := hm
  obtain ⟨hin', hno⟩ := mem_invalidate hin hv
  have hlive := ha h hin' hv l hl y hy ht
  simp only [AState.exit]
  refine List.mem_filter.mpr ⟨hlive, ?_⟩
  cases hc : names.contains y with
  | false => rfl
  | true =>
    exfalso
    have h1 := List.any_eq_false.mp (hno l hl) y (List.contains_iff_mem.mp hc)
    simp [staticRel, hy] at h1

theorem TrackedLive.write {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (p : RPlace Ty) :
    TrackedLive track (writeEffect c a p) := by
  unfold writeEffect
  split
  · exact ha
  · exact fold_inv (TrackedLive track) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem TrackedLive.window {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : TrackedLive track (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  exact fold_inv (TrackedLive track) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem TrackedLive.leaf {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (l : Leaf Ty) :
    TrackedLive track (useLeaf c a l).1 := by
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

theorem TrackedLive.leaves {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    TrackedLive track (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => TrackedLive track pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact TrackedLive.leaf hs c l

theorem TrackedLive.call {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (args : List (Arg Ty))
    (ws : List (RPlace Ty)) (d : Option String) : TrackedLive track (callStep c a args ws d).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : TrackedLive track z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => TrackedLive track pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact TrackedLive.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : TrackedLive track (ws.foldl (writeEffect c) s) :=
      fold_inv (TrackedLive track) (show TrackedLive track s from hz) (fun _ h _ _ => h.write _ _)
    cases d <;> simp only
    · exact fold_inv (TrackedLive track) hw (fun _ h _ _ => h.window _ _ _ _)
    · apply TrackedLive.bind
      apply TrackedLive.write
      exact fold_inv (TrackedLive track) hw (fun _ h _ _ => h.window _ _ _ _)

theorem TrackedLive.pop {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    TrackedLive track (popStep c a p x).1 := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · have noted : TrackedLive track (a.recordWrite (resolve a p)) := ha
      exact ((noted.invalidate _ _ _).write _ _).bind _

/-! ## What a formation binds -/

/-- Resolution through a valid reference inherits its locations' roots.
A tracked direct root is an own-mode binding the access finds live. -/
theorem resolve_live {a : AState Ty} (ha : TrackedLive track a) {c : Ctx Ty} {p : RPlace Ty}
    (hok : accessRejection c a p = none) (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hroot : ∀ y, p.root = .binding y → track y → c.body.isOwn y = true ∨ p.steps.head? = some .deref) :
    ∀ l ∈ Kernel.resolve a p, TrackedRoot track a.live l.root := by
  have hnp : namesPart p = false := by
    cases h : namesPart p with
    | false => rfl
    | true => simp [accessRejection, placeRejection, h] at hok
  unfold Kernel.resolve
  split
  · rename_i r rest hr he
    by_cases hrf : c.body.isRef r = true
    · have hh : holderOf c p = some r := by simp [holderOf, hr, he, hrf]
      split
      · rename_i g hg
        have hv : g.invalid = none := by
          cases hgi : g.invalid with
          | none => rfl
          | some w => simp [accessRejection, placeRejection, hnp, hh, hg, hgi] at hok
        intro l hl
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
        rw [root_extend]
        exact ha g (List.mem_of_find?_eq_some hg) hv t ht
      · rename_i hg
        simp [accessRejection, placeRejection, hnp, hh, hg] at hok
    · have hh : holderOf c p = none := by simp [holderOf, hr, he, hrf]
      simp [writtenSteps, hh, he] at hd
  · rename_i other
    intro l hl y hy ht
    rw [List.mem_singleton.mp hl] at hy
    change p.root = .binding y at hy
    have hh : holderOf c p = none := by
      unfold holderOf
      split
      · exact False.elim (other _ _ ‹p.root = _› ‹p.steps = _›)
      · rfl
    rcases hroot y hy ht with hown | hhead
    · have hnd : p.steps.contains .deref = false := by
        simpa [writtenSteps, hh] using hd
      have hnm : StepR.deref ∉ p.steps := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnd
        cases hnd
      have ho : ownRoot c p = some y := by simp [ownRoot, hy, hown, hnm]
      simpa [placeRejection, hnp, hh, deadUseRejection, ho] using access_placed hok
    · exfalso
      cases hs : p.steps with
      | nil => simp [hs] at hhead
      | cons s rest =>
        simp only [hs, List.head?_cons, Option.some.injEq] at hhead
        exact other y rest hy (by rw [hs, hhead])

/-- A formed place: through a reference variable it starts at the
referent, and a reference variable itself is formed to only as REF-1's
rejection. -/
theorem formed_live {a : AState Ty} (ha : TrackedLive track a) {c : Ctx Ty} {p : RPlace Ty}
    (hok : formationRejection c a p = none)
    (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hdecl : ∀ y, p.root = .binding y → track y → c.body.isOwn y = true ∨
      (c.body.isRef y = true ∧ (p.steps ≠ [] → p.steps.head? = some .deref))) :
    ∀ l ∈ Kernel.resolve a p, TrackedRoot track a.live l.root := by
  have hrr : refToRefRejection c p = none := by
    cases h : refToRefRejection c p with
    | none => rfl
    | some r => simp [formationRejection, h] at hok
  have hacc : accessRejection c a p = none := by
    cases h : accessRejection c a p with
    | none => rfl
    | some r => simp [formationRejection, hrr, h] at hok
  apply resolve_live ha hacc hd
  intro y hy ht
  rcases hdecl y hy ht with h | ⟨hr, hs⟩
  · exact .inl h
  · right
    apply hs
    intro he
    simp [refToRefRejection, hy, he, hr] at hrr

theorem TrackedLive.form {a : AState Ty} (ha : TrackedLive track a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hdecl : ∀ y, p.root = .binding y → track y → c.body.isOwn y = true ∨
      (c.body.isRef y = true ∧ (p.steps ≠ [] → p.steps.head? = some .deref))) :
    TrackedLive track (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · rename_i hok
    exact ha.bindRef x (formed_live ha hok hd hdecl) _

/-- An entry set's locations extend its map's, which are formed like a
reference's [PRE-1]. -/
theorem TrackedLive.entries {a : AState Ty} (ha : TrackedLive track a) {c : Ctx Ty} {m keys : RPlace Ty}
    (x : String) (i : Sym) (hok : formationRejection c a m = none)
    (hd : (!(writtenSteps c m).2.contains .deref) = true)
    (hdecl : ∀ y, m.root = .binding y → track y → c.body.isOwn y = true ∨
      (c.body.isRef y = true ∧ (m.steps ≠ [] → m.steps.head? = some .deref))) :
    TrackedLive track (a.bindEntries c x m keys i) := by
  unfold AState.bindEntries
  refine ha.bindRef x ?_ _
  intro l hl
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
  rw [root_extend]
  exact formed_live ha hok hd hdecl z hz

theorem TrackedLive.range {a : AState Ty} (ha : TrackedLive track a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (lo hi : Sym) (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hdecl : ∀ y, p.root = .binding y → track y → c.body.isOwn y = true ∨
      (c.body.isRef y = true ∧ p.steps.head? = some .deref)) :
    TrackedLive track (formRange c a x p lo hi).1 := by
  unfold formRange
  split
  · exact ha
  · rename_i t ht
    refine ha.form (p := p.extend [.range t lo hi]) x ?_ ?_
    · cases p with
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
    · intro y hy ht
      rcases hdecl y hy ht with h | ⟨hr, hs⟩
      · exact .inl h
      · refine .inr ⟨hr, fun _ => ?_⟩
        cases p with
        | mk root steps =>
          cases steps with
          | nil => simp at hs
          | cons first rest => simpa [RPlace.extend] using hs

/-! ## Every event -/

omit [DecidableEq Ty] in
theorem declared_of_placeTy {b : Body Ty} {tc : TypeCells Ty} {p : RPlace Ty} {t : Ty} {y : String}
    (ht : b.placeTy tc p = some t) (hy : p.root = .binding y) : b.isOwn y = true ∨ b.isRef y = true := by
  simp only [Body.placeTy, hy] at ht
  cases hd : b.decl? y with
  | none => simp [hd] at ht
  | some d =>
    obtain ⟨u, m⟩ := d
    cases m <;> simp [Body.isOwn, Body.isRef, hd]

/-- The event checks available when the program's places are typed. -/
structure EvFormed (c : Ctx Ty) (prog : OwnProgram Ty) (fn : Nat) (e : Ev Ty) : Prop where
  referent : e.referentFormed c = true
  projections : e.projectionsFormed c.body = true
  typed : evTyped c.tc prog fn c.body e = true

/-- A formation may introduce a tracked binding root directly only for an
owner. A projection from a reference must start at its referent. -/
def FormedFor (track : String → Prop) (c : Ctx Ty) (e : Ev Ty) : Prop :=
  e.referentFormed c = true ∧ FormationRoot (Allowed fun y =>
    track y → c.body.isOwn y = true ∨ (c.body.isRef y = true ∧ e.projectionsFormed c.body = true)) e

theorem formedFor_own {c : Ctx Ty} {e : Ev Ty} (hd : e.referentFormed c = true) :
    FormedFor (fun y => c.body.isOwn y = true) c e := by
  refine ⟨hd, ?_⟩
  cases e <;> first | exact True.intro | exact fun _ _ h => .inl h

theorem EvFormed.forAll {c : Ctx Ty} {prog : OwnProgram Ty} {fn : Nat} {e : Ev Ty}
    (hf : EvFormed c prog fn e) : FormedFor (fun _ => True) c e := by
  refine ⟨hf.referent, ?_⟩
  have decl (p : RPlace Ty) {t : Ty} (ht : c.body.placeTy c.tc p = some t) :
      Allowed (fun y => True → c.body.isOwn y = true ∨
        (c.body.isRef y = true ∧ e.projectionsFormed c.body = true)) p.root := by
    intro y hy _
    rcases declared_of_placeTy ht hy with h | h
    · exact .inl h
    · exact .inr ⟨h, hf.projections⟩
  have ht := hf.typed
  cases e with
  | formRef _ p | formRange _ p _ _ =>
    simp only [evTyped] at ht
    split at ht
    · rename_i t u _ hp
      exact decl p hp
    · contradiction
  | formEntries _ m _ _ =>
    simp only [evTyped] at ht
    split at ht
    · rename_i t tm tk _ hp _
      exact decl m hp
    · contradiction
  | selectRef p _ _ =>
    simp only [evTyped, Bool.and_eq_true] at ht
    obtain ⟨_, ht⟩ := ht
    split at ht
    · rename_i t hp
      exact decl p hp
    · contradiction
  | atomicBegin => intro y hy; cases hy
  | _ => exact True.intro

theorem TrackedLive.event {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty)
    (e : Ev Ty) (hf : FormedFor track c e) : TrackedLive track (evStep c a e).1 := by
  cases e with
  | init => exact ((ha.leaves _ _).write _ _).bind _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws none
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact (ha.write _ _).write _ _
  | read | test | storeRef | branch | transfer => exact ha
  | formRef x p =>
    apply ha.form x hf.1
    intro y hy ht
    rcases hf.2 y hy ht with h | ⟨h, hp⟩
    · exact .inl h
    · refine .inr ⟨h, fun hs => ?_⟩
      cases hst : p.steps with
      | nil => exact absurd hst hs
      | cons s rest => simpa [Ev.projectionsFormed, Ev.places, hy, h, hst] using hp
  | formRange x p lo hi =>
    apply ha.range x lo hi hf.1
    intro y hy ht
    rcases hf.2 y hy ht with h | ⟨h, hp⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      cases hst : p.steps with
      | nil => simp [Ev.projectionsFormed, Ev.places, hy, h, hst] at hp
      | cons s rest => simpa [Ev.projectionsFormed, Ev.places, hy, h, hst] using hp
  | formEntries x m keys i =>
    have hd := (Bool.and_eq_true_iff.mp hf.1).1
    have hdecl : ∀ y, m.root = .binding y → track y → c.body.isOwn y = true ∨
        (c.body.isRef y = true ∧ (m.steps ≠ [] → m.steps.head? = some .deref)) := by
      intro y hy ht
      rcases hf.2 y hy ht with h | ⟨h, hp⟩
      · exact .inl h
      · refine .inr ⟨h, fun hs => ?_⟩
        cases hst : m.steps with
        | nil => exact absurd hst hs
        | cons s rest =>
          have hm := List.all_eq_true.mp hp m (by simp [Ev.places])
          simpa [hy, h, hst] using hm
    simp only [evStep]
    split
    · rename_i hm _
      exact ha.entries x i hm hd hdecl
    all_goals exact ha
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · rename_i hok
      have hl := resolve_live ha hok hf.1 (by
        intro y hy ht
        rcases hf.2 y hy ht with h | ⟨h, hp⟩
        · exact .inl h
        · right
          cases hst : p.steps with
          | nil => simp [Ev.projectionsFormed, Ev.places, hy, h, hst] at hp
          | cons s rest => simpa [Ev.projectionsFormed, Ev.places, hy, h, hst] using hp)
      unfold selectRef
      apply fold_inv (fun s : AState Ty => TrackedLive track s ∧ s.live = a.live) ⟨ha, rfl⟩ ?_ |>.1
      rintro s ⟨hs, he⟩ ⟨x, i⟩ _
      refine ⟨hs.bindRef x ?_ (subjects := _), he⟩
      intro l hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      rw [root_extend, he]
      exact hl z hz
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (TrackedLive track) (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c ((s.map Src.leaves).getD [])
  | pop => exact ha.pop _ _ _
  | share => exact ((ha.leaves _ _).write _ _).bind _
  | scopeExit => exact ha.scopeExit _ _ _
  | start => exact ha.leaves _ _
  | join => exact ha
  | joinOne | handle => exact (ha.write _ _).bind _
  | atomicBegin x h g =>
    apply ha.bindRef x
    intro l hl y hy _
    simp only [List.mem_singleton] at hl
    subst hl
    cases hy
  | atomicEnd => exact ha.invalidate _ _ _

theorem TrackedLive.events {a : AState Ty} (ha : TrackedLive track a) (c : Ctx Ty)
    (es : List (Ev Ty)) (hf : ∀ e ∈ es, FormedFor track c e) :
    TrackedLive track (es.foldl (fun s e => (evStep c s e).1) a) :=
  fold_inv (TrackedLive track) ha (fun _ h e he => h.event c e (hf e he))

theorem TargetsLive.leaves {a : AState Ty} (ha : TargetsLive a) (c : Ctx Ty) (ls : List (Leaf Ty)) :
    TargetsLive (useLeaves c a ls).1 :=
  (ha.tracked.leaves c ls).all

theorem TargetsLive.event {a : AState Ty} (ha : TargetsLive a) (c : Ctx Ty) {prog : OwnProgram Ty} {fn : Nat}
    (e : Ev Ty) (hf : EvFormed c prog fn e) : TargetsLive (evStep c a e).1 :=
  (ha.tracked.event c e hf.forAll).all

theorem TargetsLive.events {a : AState Ty} (ha : TargetsLive a) (c : Ctx Ty) {prog : OwnProgram Ty} {fn : Nat}
    (es : List (Ev Ty)) (hf : ∀ e ∈ es, EvFormed c prog fn e) :
    TargetsLive (es.foldl (fun s e => (evStep c s e).1) a) :=
  (ha.tracked.events c es (fun e he => (hf e he).forAll)).all

end

/-! ## Joins and loop heads -/

/-- Every location of every valid holder of a list meets `P`. -/
def ValidTargets (P : Loc Ty → Prop) (xs : List (Holder Ty)) : Prop :=
  ∀ x ∈ xs, x.invalid = none → ∀ z ∈ x.targets, P z

section
variable [DecidableEq Ty] {P : Loc Ty → Prop} {xs ys : List (Holder Ty)}

theorem ValidTargets.join (hx : ValidTargets P xs) (hy : ValidTargets P ys) :
    ValidTargets P (joinHolders xs ys) := by
  intro g hm hv z hz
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
      have hv' : a.invalid = none ∧ b.invalid = none := by
        cases hi : a.invalid <;> simp [mergeHolder, hi] at hv ⊢
        exact hv
      change z ∈ (a.targets ++ b.targets).eraseDups at hz
      rcases List.mem_append.mp (List.mem_eraseDups.mp hz) with h | h
      · exact hx a ha hv'.1 z h
      · exact hy b (List.mem_of_find?_eq_some hf) hv'.2 z h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact (unbound_invalid a hv).elim

theorem ValidTargets.edges {es : List (List (Holder Ty))} (h : ∀ xs ∈ es, ValidTargets P xs) :
    ValidTargets P (joinEdges es) := by
  cases es with
  | nil => intro x hx; simp [joinEdges] at hx
  | cons xs es =>
    exact fold_inv (ValidTargets P) (h xs List.mem_cons_self)
      (fun _ g ys hy => g.join (h ys (List.mem_cons_of_mem _ hy)))

/-- A location a loop head's conversion holds of a holder has the root of one
the holder held (`Holder.atHeader`) [REF-1]. -/
theorem atHeader_root_mem {h : Nat} {rb : List String} {x : Holder Ty} {l : Loc Ty}
    (hl : l ∈ (x.atHeader h rb).targets) : ∃ u ∈ x.targets, l.root = u.root := by
  unfold Holder.atHeader at hl
  split at hl
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
    exact ⟨u, hu, root_atHeader _ _ _⟩
  · exact ⟨l, hl, rfl⟩

theorem ValidTargets.atHeader {Q : SRoot → Prop} (hx : ValidTargets (fun z => Q z.root) xs) (h : Nat)
    (rb : List String) : ValidTargets (fun z => Q z.root) (xs.map (Holder.atHeader h rb)) := by
  intro x hm hv z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  rw [Holder.atHeader_invalid] at hv
  obtain ⟨u, hu, hr⟩ := atHeader_root_mem hz
  show Q z.root
  rw [hr]
  exact hx e he hv u hu

/-- A location a variable enters a loop head with has the root of one it held
before its covers were joined (`Holder.joinCovers`) [REF-1]. -/
theorem joinCovers_root_mem {h : Nat} {rb : List String} {x : Holder Ty} {l : Loc Ty}
    (hl : l ∈ (x.joinCovers h rb).targets) : ∃ u ∈ x.targets, l.root = u.root := by
  unfold Holder.joinCovers at hl
  split at hl
  · rcases fold_root _ _ _ l hl with hm | ⟨u, hu, hr⟩
    · exact ⟨l, (List.mem_filter.mp hm).1, rfl⟩
    · exact ⟨u, (List.mem_filter.mp hu).1, hr⟩
  · exact ⟨l, hl, rfl⟩

theorem ValidTargets.covers {Q : SRoot → Prop} (hx : ValidTargets (fun z => Q z.root) xs) (h : Nat)
    (rb : List String) : ValidTargets (fun z => Q z.root) (xs.map (Holder.joinCovers h rb)) := by
  intro x hm hv z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinCovers_invalid] at hv
  obtain ⟨u, hu, hr⟩ := joinCovers_root_mem hz
  show Q z.root
  rw [hr]
  exact hx e he hv u hu

/-- A holder valid on entry to a loop head holds what the entering edges
give it, or locations its summary contributes, whose roots the header holds
live [REF-1]. -/
theorem enter_live {j : Nat} {live : List String} {x : Holder Ty}
    (hm : x ∈ enterHolders j live xs ys) (hv : x.invalid = none) :
    ∃ e ∈ xs, e.invalid = none ∧ ∀ z ∈ x.targets, z ∈ e.targets ∨ LiveRoot live z.root := by
  simp only [enterHolders, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  refine ⟨e, he, ?_⟩
  cases hg : ys.find? (·.name == e.name) with
  | none =>
    simp only [hg] at hv ⊢
    exact ⟨hv, fun z hz => .inl hz⟩
  | some g =>
    simp only [hg] at hv ⊢
    cases hei : e.invalid with
    | some w => simp [hei] at hv
    | none =>
      cases hgi : g.invalid with
      | some w => simp [hei, hgi] at hv
      | none =>
        cases hn : namesDeadLocal live g.targets with
        | true => simp [hei, hgi, hn] at hv
        | false =>
          refine ⟨rfl, fun z hz => ?_⟩
          rcases fold_root _ g.targets e.targets z hz with h | ⟨l, hl, hr⟩
          · exact .inl h
          · right
            rw [hr]
            exact live_of_names hn hl

end

/-! ## The settled pass -/

section
variable [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
  {po : PassOut Ty} {extra : Summaries Ty}

omit [DecidableEq Ty] in
theorem entry_targets : ∀ h ∈ (entryState b).holders, ∀ l ∈ h.targets, ∀ y, l.root ≠ .binding y := by
  unfold entryState
  apply fold_inv (fun s : AState Ty => ∀ h ∈ s.holders, ∀ l ∈ h.targets, ∀ y, l.root ≠ .binding y)
  · simp
  · rintro s hs ⟨x, t, m⟩ _
    cases m with
    | own => exact hs
    | ref =>
      intro h hm l hl y
      simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
      rcases hm with ⟨hm, _⟩ | rfl
      · exact hs h hm l hl y
      · rw [List.mem_singleton.mp hl]
        simp [Loc.root]

/-- The node facts the pass's preservation reads, for every node of the body. -/
def NodesFormed (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (prog : OwnProgram Ty) (fn : Nat)
    (b : Body Ty) : Prop :=
  ∀ j, j < b.nodes.length → ∀ e ∈ ((b.nodes[j]?).getD {}).evs, EvFormed (ctxAt tc pr b j) prog fn e

theorem entry_input_live (c : Ctx Ty) (ps : List (AState Ty)) (summary : List (Holder Ty))
    (hc0 : c.node = 0) : TrackedLive track (passInput c ps summary).1 := by
  unfold passInput
  split
  · intro h hm hv z hz y hy _
    obtain ⟨e, he, _, ht⟩ := enter_live hm hv
    rcases ht z hz with h1 | h1
    · obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
      obtain ⟨v, hv1, hr1⟩ := joinCovers_root_mem h1
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he1
      obtain ⟨u, hu, hr0⟩ := atHeader_root_mem hv1
      have hr := hr1.trans hr0
      exact absurd (hr.symm.trans hy) (entry_targets e0 he0 u hu y)
    · exact h1 y hy
  · rename_i hne
    simp [hc0] at hne

theorem input_clean {c : Ctx Ty} {ps : List (AState Ty)} {summary : List (Holder Ty)}
    (hc0 : c.node ≠ 0) (h : (passInput c ps summary).2 = []) : (joinLive c ps).2 = [] := by
  unfold passInput at h
  split at h
  · rename_i h0
    simp [hc0] at h0
  · exact h

theorem input_live (c : Ctx Ty) {ps : List (AState Ty)} (summary : List (Holder Ty)) (hc0 : c.node ≠ 0)
    (hjoin : ValidTargets (fun z => TrackedRoot track (joinLive c ps).1.live z.root) (joinEdges (ps.map (·.holders)))) :
    TrackedLive track (passInput c ps summary).1 := by
  unfold passInput
  split
  · rename_i h0
    simp [hc0] at h0
  · dsimp only
    split
    · intro h hm hv z hz y hy htrack
      obtain ⟨e, he, hev, ht⟩ := enter_live hm hv
      rcases ht z hz with h1 | h1
      · exact ((hjoin.atHeader c.node (reboundAt c.body c.node)).covers c.node (reboundAt c.body c.node))
          e he hev z h1 y hy htrack
      · exact h1 y hy
    · exact hjoin

/-- The settled pass keeps the tracked roots live on entry to and after
each node. Only the event steps need the formation checks. -/
theorem pass_live_for {prog : OwnProgram Ty} {fn : Nat} {ask : Nat → Nat → Query Ty → Bool}
    (hp : FinalPass (fun _ => True) tc (ask fn) b (analyzeBody tc (ask fn) b).pass extra)
    (hform : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    (hn : ∀ j, j < b.nodes.length → ∀ e ∈ ((b.nodes[j]?).getD {}).evs,
      FormedFor track (ctxAt tc (ask fn) b j) e) (j : Nat) (hj : j < b.nodes.length) :
    TrackedLive track (input tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 ∧
      TrackedLive track (output tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hrec := hp.atNode hj
    have hi : TrackedLive track (input tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
      by_cases hz : j = 0
      · subst hz
        exact entry_input_live (ctxAt tc (ask fn) b 0) _ _ rfl
      · have hc0 : (ctxAt tc (ask fn) b j).node ≠ 0 := hz
        have hgood : ∀ s ∈ incoming b (analyzeBody tc (ask fn) b).pass j, Joins.Good (fun _ => True) s := by
          intro s hmem
          obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hmem
          exact hp.outGood (Nat.lt_trans (earlier hi) hj) he
        have hlive : ∀ s ∈ incoming b (analyzeBody tc (ask fn) b).pass j, TrackedLive track s := by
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
        apply input_live (ctxAt tc (ask fn) b j) _ hc0
        apply ValidTargets.edges
        intro xs hxs
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hxs
        intro x hx hv z hz y hy htrack
        exact (heq s hs y).mp (hlive s hs x hx hv z hz y hy htrack)
    refine ⟨hi, ?_⟩
    unfold output
    rw [passEvents_fst]
    exact hi.events _ _ (hn j hj)

/-- With typed formations every binding root of a valid holder is live. -/
theorem pass_live {prog : OwnProgram Ty} {fn : Nat} {ask : Nat → Nat → Query Ty → Bool}
    (hp : FinalPass (fun _ => True) tc (ask fn) b (analyzeBody tc (ask fn) b).pass extra)
    (hform : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    (hn : NodesFormed tc (ask fn) prog fn b) (j : Nat) (hj : j < b.nodes.length) :
    TargetsLive (input tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 ∧
      TargetsLive (output tc (ask fn) b extra (analyzeBody tc (ask fn) b).pass j).1 := by
  obtain ⟨hi, ho⟩ := pass_live_for (track := fun _ => True) hp hform hb
    (fun k hk e he => (hn k hk e he).forAll) j hj
  exact ⟨hi.all, ho.all⟩

end

end LiveTargets
end Kernel
