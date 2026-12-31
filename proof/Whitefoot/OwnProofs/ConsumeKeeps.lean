module

public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.SharedHolders
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.Exits
public import Whitefoot.OwnProofs.PendingObjectsEnded
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.StrandLocal

/-!
# Part L4: the frames still agree after a root is consumed (#1631)

A release consumes the place `p` a pending `release` names, frees the
allocations the value owns and ends its handles. This file proves what that
does to the frame invariant (`frameAgrees`), once for every consumer.

A root `d` that a frame does not read keeps the frame in agreement when the
root is consumed (`frameAgrees_release`):

* the store the release leaves holds, at every root but `d`, what the store
  before it held, and at `d` no reference or nothing (`Released`);
* what the frame reads of the store is a binding's value, the places a
  reference selects and the walks (`concretize`) that locations make; the
  walks are the only reads that pass through places the frame does not name.
  A walk that ever stands under a root that holds no reference stays under
  it (`selStep_sink`) but for a step into a frozen value, so a walk that ends
  outside `d` and enters none from `d` never stood under
  `d`, and walks outside `d` read the same in both stores;
* the events a release appends to the trace (a consumption at `d`, the free
  of the allocations, the end of each handle and of a life) end no reference
  that selects nothing under `d` and depends on no key set under `d`
  (`refValid_extend`).

The machine-level statements follow in the sections below.
-/

@[expose] public section


namespace Kernel
namespace ConsumeKeeps

/-! ## The store a release leaves -/

/-- A root `d` of `s` holds no reference. -/
def NoRef (d : Root) (s : Store) : Prop := ∀ v, s.root? d = some v → v.targets = none

/-- The store `s'` is `s` with the root `d` consumed or a part of it consumed:
every other root holds what it held, the activations are the same, every entry
of `s'` is one of `s` or the entry of `d`, and what `s'` holds at `d` is no
reference; `d` holds a value in `s'` only where it held one in `s`. -/
structure Released (d : Root) (s s' : Store) : Prop where
  root : ∀ r', r' ≠ d → s'.root? r' = s.root? r'
  acts : s'.acts = s.acts
  mem : ∀ x ∈ s'.roots, x ∈ s.roots ∨ (x.1 = d ∧ x.2.targets = none)
  noRef : NoRef d s'
  present : (s'.root? d).isSome = true → (s.root? d).isSome = true

theorem Released.of_setRoot_none (s : Store) (d : Root) : Released d s (s.setRoot d none) where
  root r' hne := Store.root?_setRoot_other s none hne
  acts := rfl
  mem x hx := by
    have hx' : x ∈ s.roots.filter (·.1 != d) := hx
    exact Or.inl (List.mem_filter.mp hx').1
  noRef v hv := by
    rw [Store.root?_setRoot_self] at hv
    cases hv
  present hs := by
    rw [Store.root?_setRoot_self] at hs
    cases hs

theorem Released.of_setRoot_owned (s : Store) (d : Root) (v : Owned) (hs : (s.root? d).isSome = true) :
    Released d s (s.setRoot d (some (.owned v))) where
  root r' hne := Store.root?_setRoot_other s _ hne
  acts := rfl
  mem x hx := by
    have hx' : x ∈ (d, Held.owned v) :: s.roots.filter (·.1 != d) := hx
    rcases List.mem_cons.mp hx' with rfl | hrest
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl (List.mem_filter.mp hrest).1
  noRef w hw := by
    rw [Store.root?_setRoot_self] at hw
    cases hw
    rfl
  present _ := hs

/-- The change a successful consumption makes. -/
theorem put_shape {s t : Store} {p : Place} (h : s.put p none = some t) :
    ∃ v : Option Held, t = s.setRoot p.root v ∧ (p.path = [] → v = none) ∧
      (p.path ≠ [] → (∃ o, v = some (.owned o)) ∧ (s.root? p.root).isSome = true) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at h
    exact ⟨none, (Option.some.inj h).symm, fun _ => rfl, fun hne => absurd rfl hne⟩
  | cons i rest =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    rename_i o hroot
    obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp h
    refine ⟨some (.owned v), hv.symm, (fun e => by cases e), fun _ => ⟨⟨v, rfl⟩, ?_⟩⟩
    show (s.root? r).isSome = true
    rw [o]
    rfl

theorem Released.of_put {s s' : Store} {p : Place} (h : s.put p none = some s') :
    Released p.root s s' := by
  obtain ⟨v, rfl, h0, h1⟩ := put_shape h
  by_cases hp : p.path = []
  · rw [h0 hp]
    exact Released.of_setRoot_none s p.root
  · obtain ⟨⟨o, rfl⟩, hs⟩ := h1 hp
    exact Released.of_setRoot_owned s p.root o hs

namespace Released

variable {d : Root} {s s' : Store}

/-- The root held no reference and takes none, so every activation keeps its own. -/
theorem refs (h : Released d s s') (plain : NoRef d s) (act : ActId) : SharesKept.RefsKept s s' act where
  keep n v ts root targets := by
    refine (h.root _ fun eq => ?_).trans root
    rw [eq] at root
    rw [plain v root] at targets
    cases targets
  back n v ts _ root targets := by
    refine (h.root _ fun eq => ?_).symm.trans root
    rw [eq] at root
    rw [h.noRef v root] at targets
    cases targets

/-- A release leaves every root but `d` as it was, so the stores agree on them. -/
theorem sameOn (h : Released d s s') : StrandLocal.SameOn (fun r => r ≠ d) s s' :=
  ⟨fun r hr => h.root r hr, fun a n _ => by rw [h.acts]⟩

theorem get? (h : Released d s s') {q : Place} (hq : q.root ≠ d) : s'.get? q = s.get? q := by
  simp only [Store.get?, h.root _ hq]

theorem holds (h : Released d s s') {q : Place} (hq : q.root ≠ d) : s'.holds q = s.holds q := by
  unfold Store.holds
  rw [h.get? hq]

theorem rootExists (h : Released d s s') (q : Root) : s'.rootExists q = s.rootExists q := by
  cases q <;> simp only [Store.rootExists, h.acts]

theorem placeExists (h : Released d s s') {q : Place} (hq : q.root ≠ d) :
    s'.placeExists q = s.placeExists q := by
  unfold Store.placeExists
  have hh : ∀ n, s'.holds ⟨q.root, q.path.take n⟩ = s.holds ⟨q.root, q.path.take n⟩ :=
    fun n => h.holds (q := ⟨q.root, q.path.take n⟩) hq
  have hg : s'.get? ⟨q.root, q.path.dropLast⟩ = s.get? ⟨q.root, q.path.dropLast⟩ :=
    h.get? (q := ⟨q.root, q.path.dropLast⟩) hq
  simp only [h.rootExists, hh, hg]

/-- Each binding of an activation is another root than `d`, or `d`, which holds
no reference in either store. -/
theorem bindRead (h : Released d s s') (hnr : NoRef d s) (act : ActId) :
    StrandLocal.BindRead (fun r => r ≠ d) s s' act := by
  intro n
  by_cases e : Root.binding act n = d
  · subst e
    exact Or.inr ⟨hnr, h.noRef⟩
  · exact Or.inl e

end Released

theorem rangeHeldOk_of_targets_none {x : Root × Held} (ht : x.2.targets = none) : rangeHeldOk x = true := by
  obtain ⟨q, v⟩ := x
  cases v with
  | owned o => rfl
  | ref p _ => simp [Held.targets] at ht
  | range b es _ => simp [Held.targets] at ht

theorem passedOutside_of_targets_none {act : ActId} {x : Root × Held} (ht : x.2.targets = none) :
    passedOutside act x = true := by
  obtain ⟨q, v⟩ := x
  cases v with
  | owned o => cases q <;> simp [passedOutside, Held.targets, Held.base, Held.support, RefSupport.places,
      Held.selectors]
  | ref p _ => simp [Held.targets] at ht
  | range b es _ => simp [Held.targets] at ht

/-- The well-formedness of the references a store holds is kept by a release:
the entries are the old ones or an owned value. -/
theorem heldWellFormed_release {d : Root} {s s' : Store} (h : Released d s s') {act : ActId}
    (hw : heldWellFormed s act = true) : heldWellFormed s' act = true := by
  unfold heldWellFormed at hw ⊢
  simp only [passedRefsOutside, rangesWellFormed, Bool.and_eq_true, List.all_eq_true] at hw ⊢
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases h.mem x hx with hm | ⟨_, ht⟩
    · exact hw.1 x hm
    · exact passedOutside_of_targets_none ht
  · rcases h.mem x hx with hm | ⟨_, ht⟩
    · exact hw.2 x hm
    · exact rangeHeldOk_of_targets_none ht

/-! ## What a held value and a reference avoid -/

/-- A held value selects nothing under `d`, and depends on no key set under
`d`. -/
abbrev HeldAvoids (d : Root) : Held → Prop := StrandLocal.HeldIn (· ≠ d)

/-- The places a reference selects, its base and the key sets it depends on
lie outside `d`. -/
def RootsAvoid (d : Root) (ts : List Place) (base : RefSupport) : Prop :=
  (∀ q ∈ ts, q.root ≠ d) ∧ ∀ q ∈ base.places, q.root ≠ d

/-- Whatever binding `x` of activation `act` holds in `s` selects nothing under `d`. -/
abbrev NamedAvoids (d : Root) (s : Store) (act : ActId) (x : String) : Prop :=
  StrandLocal.NamedIn (· ≠ d) s act x

theorem heldAvoids_roots {d : Root} {held : Held} {ts : List Place} (h : HeldAvoids d held)
    (ht : held.targets = some ts) : RootsAvoid d ts held.support := by
  cases held with
  | owned v => cases ht
  | ref p ks =>
    cases ht
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton.mp hq]
      exact h.1
    · rcases List.mem_append.mp hq with none | hq
      · cases none
      · exact h.2 q hq
  | range b es ks =>
    cases ht
    refine ⟨h.1.2, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with base | hq
    · obtain rfl : q = b.toPlace := List.mem_singleton.mp base
      exact h.1.1
    · exact h.2 q hq

/-! ## Values of the right shape -/

section Fits
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

/-- The selection a parameter's reference binding gives, read through the
held value's selection. -/
theorem rootSel_refParam_bind (st : Store) (act : ActId) (x : String) :
    rootSel st act (.refParam x) = (st.root? (.binding act (entryName x))).bind Held.sel? := by
  simp only [rootSel]
  cases hr : st.root? (.binding act (entryName x)) with
  | none => rfl
  | some v => cases v <;> rfl

omit [DecidableEq Ty] in
theorem fitsIn_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty} {b : Body Ty}
    {act : ActId} {holes : List Place} {a : AState Ty}
    (hlive : ∀ x ∈ a.live, Root.binding act x ≠ d)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (hf : fitsIn tc s b act holes a = true) : fitsIn tc s' b act holes a = true := by
  unfold fitsIn at hf ⊢
  simp only [Bool.and_eq_true] at hf ⊢
  obtain ⟨h1, h2⟩ := hf
  refine ⟨?_, ?_⟩
  · rw [StrandLocal.liveFit_congr h.sameOn hlive]
    exact h1
  · rw [StrandLocal.entryTargetsFit_congr h.sameOn (h.bindRead hnr act) hent]
    exact h2

end Fits

/-! ## Walks through a store

A walk (`concretize`) reads the store at the place it stands on and moves off
that place's root only through a reference a binding holds. A root that holds
no reference is therefore a sink: a walk that stands under it stays under it.
So a walk that ends outside `d` never stood under `d`, and in two stores that
differ only under `d` it selects the same. -/

section Walks
open StrandLocal (selRoot SelWF selWalk concretize_selWalk selWalk_cons selWalk_none)

variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

theorem range_wf (hrw : rangesWellFormed s = true) {q : Root} {b : RunBase} {es ks : List Place}
    (h : s.root? q = some (.range b es ks)) : ∀ e ∈ es, e.root = b.root := by
  have hm := StrandLocal.mem_of_root? h
  have hrw' : s.roots.all rangeHeldOk = true := hrw
  have hok : rangeHeldOk (q, .range b es ks) = true := List.all_eq_true.mp hrw' _ hm
  obtain ⟨hslots, _⟩ := ov_range_ok hok
  intro e he
  obtain ⟨k, rfl⟩ := hslots e he
  rfl

theorem selStep_sink (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} (sel : Sel) (a : StepR Ty) (hwf : SelWF sel) {sel' : Sel}
    (hs : selStep tc val s sel a = some sel') :
    SelWF sel' ∧ (a ≠ .content → selRoot sel = d → selRoot sel' = d) := by
  by_cases hc : a = .content
  · subst hc
    rcases ov_content_shape (tc := tc) (val := val) (st := s) sel with h0 | ⟨_, o, _, _, h0⟩
    · rw [h0] at hs
      cases hs
    · rw [h0] at hs
      cases hs
      exact ⟨trivial, fun no => absurd rfl no⟩
  refine (?_ : SelWF sel' ∧ (selRoot sel = d → selRoot sel' = d)).imp_right fun h _ => h
  by_cases hd : a = .deref
  · subst hd
    cases sel with
    | elems b es =>
      simp only [selStep, Option.some.injEq] at hs
      subst hs
      exact ⟨hwf, fun e => e⟩
    | one q =>
      obtain ⟨r0, path⟩ := q
      cases hg : s.get? ⟨r0, path⟩ with
      | none =>
        simp only [selStep, hg, Option.some.injEq] at hs
        subst hs
        exact ⟨hwf, fun e => e⟩
      | some held =>
        have hpath : ∀ ts, held.targets = some ts → path = [] := by
          intro ts ht
          cases path with
          | nil => rfl
          | cons x xs =>
            obtain ⟨v, rfl⟩ := ov_get_deep (q := ⟨r0, x :: xs⟩) (by simp) hg
            cases ht
        cases held with
        | owned v =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          exact ⟨hwf, fun e => e⟩
        | ref p ks =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hp := hpath [p] rfl
          subst hp
          refine ⟨trivial, fun e => ?_⟩
          exfalso
          have h1 : s.root? r0 = some (.ref p ks) := hg
          have e' : r0 = d := e
          subst e'
          have := hnr _ h1
          simp [Held.targets] at this
        | range b es ks =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hp := hpath es rfl
          subst hp
          have h1 : s.root? r0 = some (.range b es ks) := hg
          refine ⟨by
            split
            · exact trivial
            · exact range_wf hrw h1, fun e => ?_⟩
          exfalso
          have e' : r0 = d := e
          subst e'
          have := hnr _ h1
          simp [Held.targets] at this
  · cases sel with
    | one q =>
      rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd hc with h0 | ⟨k, rest, h0⟩ | ⟨_, es, h0, hso⟩
      · rw [h0] at hs
        cases hs
      · rw [h0] at hs
        cases hs
        exact ⟨trivial, fun e => e⟩
      · rw [h0] at hs
        cases hs
        refine ⟨?_, fun e => e⟩
        show ∀ e ∈ es, e.root = q.root
        intro e he
        obtain ⟨k, rfl⟩ := hso e he
        rfl
    | elems b es =>
      rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es a hd with h0 | ⟨x, hx, h0⟩ |
          ⟨es', hsub, h0⟩ | ⟨_, _, h0⟩
      · rw [h0] at hs
        cases hs
      · rw [h0] at hs
        cases hs
        have hr : x.root = b.root := hwf x hx
        exact ⟨trivial, fun e => hr.trans e⟩
      · rw [h0] at hs
        cases hs
        exact ⟨fun e he => hwf e (hsub.subset he), fun e => e⟩
      · rw [h0] at hs
        cases hs
        exact ⟨trivial, fun e => e⟩


theorem rootSel_wf (hrw : rangesWellFormed s = true) (act : ActId) (x : SRoot) {i0 : Sel}
    (hi : rootSel s act x = some i0) : SelWF i0 := by
  cases x with
  | binding y =>
    simp only [rootSel, Option.some.injEq] at hi
    subst hi
    trivial
  | constant c =>
    simp only [rootSel, Option.some.injEq] at hi
    subst hi
    trivial
  | refParam y =>
    rw [rootSel_refParam_bind] at hi
    cases hr : s.root? (.binding act (entryName y)) with
    | none => simp [hr] at hi
    | some held =>
      cases held with
      | owned v => simp [hr, Held.sel?] at hi
      | ref p =>
        simp only [hr, Option.bind_some, Held.sel?, Option.some.injEq] at hi
        subst hi
        trivial
      | range b es =>
        simp only [hr, Option.bind_some, Held.sel?, Option.some.injEq] at hi
        subst hi
        exact range_wf hrw hr
  | state y =>
    unfold rootSel at hi
    cases hr : s.root? (.binding act y) with
    | none => simp [hr] at hi
    | some held =>
      cases held with
      | owned v => simp [hr] at hi
      | range b es => simp [hr] at hi
      | ref p =>
        obtain ⟨q0, path⟩ := p
        cases q0 <;> cases path <;> simp [hr] at hi <;> (subst hi; trivial)

theorem selWalk_sink (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), (∀ i0, init = some i0 → SelWF i0) → ∀ fin, selWalk tc val s ss init = some fin →
      SelWF fin := by
  induction ss with
  | nil =>
    intro init hi fin hw
    cases init with
    | none => cases hw
    | some i0 =>
      have e : i0 = fin := Option.some.inj hw
      rw [← e]
      exact hi i0 rfl
  | cons a rest ih =>
    intro init hi fin hw
    cases init with
    | none =>
      rw [selWalk_none] at hw
      cases hw
    | some i0 =>
      rw [selWalk_cons] at hw
      cases hst : selStep tc val s i0 a with
      | none =>
        simp only [Option.bind_some, hst] at hw
        rw [selWalk_none] at hw
        cases hw
      | some i1 =>
        simp only [Option.bind_some, hst] at hw
        have hs1 := selStep_sink hnr hrw i0 a (hi i0 rfl) hst
        exact ih (some i1) (fun j hj => by cases hj; exact hs1.1) fin hw

/-- A walk that ends outside `d` never stood in it, where no step enters a frozen
value from there. -/
theorem selWalk_good (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    {tc : TypeCells Ty} {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), (∀ i0, init = some i0 → SelWF i0) →
      (∀ n, ss[n]? = some .content → ∀ mid, selWalk tc val s (ss.take n) init = some mid → selRoot mid ≠ d) →
      ∀ fin, selWalk tc val s ss init = some fin → selRoot fin ≠ d →
      (∃ i0, init = some i0 ∧ selRoot i0 ≠ d) ∧
      ∀ n, ∃ mid, selWalk tc val s (ss.take n) init = some mid ∧ selRoot mid ≠ d ∧
        selWalk tc val s' (ss.take n) init = some mid := by
  induction ss with
  | nil =>
    intro init hi cross fin hw hz
    cases init with
    | none => cases hw
    | some i0 =>
      have e : i0 = fin := Option.some.inj hw
      have hz' : selRoot i0 ≠ d := by rw [e]; exact hz
      refine ⟨⟨i0, rfl, hz'⟩, fun n => ⟨i0, ?_, hz', ?_⟩⟩
      · rw [List.take_nil]
        rfl
      · rw [List.take_nil]
        rfl
  | cons a rest ih =>
    intro init hi cross fin hw hz
    cases init with
    | none =>
      rw [selWalk_none] at hw
      cases hw
    | some i0 =>
      rw [selWalk_cons] at hw
      cases hst : selStep tc val s i0 a with
      | none =>
        simp only [Option.bind_some, hst] at hw
        rw [selWalk_none] at hw
        cases hw
      | some i1 =>
        simp only [Option.bind_some, hst] at hw
        have hs1 := selStep_sink hnr hrw i0 a (hi i0 rfl) hst
        obtain ⟨⟨j1, hj1, hz1⟩, hpre⟩ :=
          ih (some i1) (fun j hj => by cases hj; exact hs1.1) (fun n hn mid hm => cross (n + 1) hn mid (by
            rw [List.take_succ_cons, selWalk_cons]
            simp only [Option.bind_some, hst]
            exact hm)) fin hw hz
        obtain rfl : i1 = j1 := Option.some.inj hj1
        have hz0 : selRoot i0 ≠ d := by
          by_cases hc : a = .content
          · exact cross 0 (by rw [hc]; rfl) i0 rfl
          · exact fun e => hz1 (hs1.2 hc e)
        have hsame : selStep tc val s' i0 a = some i1 := by
          rw [StrandLocal.selStep_same h.sameOn i0 a hz0]
          exact hst
        refine ⟨⟨i0, rfl, hz0⟩, ?_⟩
        intro n
        cases n with
        | zero => exact ⟨i0, rfl, hz0, rfl⟩
        | succ k =>
          obtain ⟨mid, h1, h2, h3⟩ := hpre k
          refine ⟨mid, ?_, h2, ?_⟩
          · rw [List.take_succ_cons, selWalk_cons]
            simp only [Option.bind_some, hst]
            exact h1
          · rw [List.take_succ_cons, selWalk_cons]
            simp only [Option.bind_some, hsame]
            exact h3

theorem concretize_wf (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} {act : ActId} (p : RPlace Ty) {fin : Sel}
    (hc : concretize tc val s act p = some fin) : SelWF fin :=
  selWalk_sink hnr hrw p.steps (rootSel s act p.root) (fun _i0 hi0 => rootSel_wf hrw act p.root hi0) fin hc

theorem concretize_good (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    {tc : TypeCells Ty} {val : Valuation} {act : ActId} (p : RPlace Ty) {fin : Sel}
    (cross : ∀ n, p.steps[n]? = some .content → ∀ mid, concretize tc val s act (p.take n) = some mid →
      selRoot mid ≠ d)
    (hc : concretize tc val s act p = some fin) (hz : selRoot fin ≠ d) :
    StrandLocal.WalkSame (· ≠ d) s s' tc val act p := by
  intro n
  obtain ⟨mid, h1, h2, h3⟩ :=
    (selWalk_good hnr hrw h p.steps (rootSel s act p.root) (fun i0 hi0 => rootSel_wf hrw act p.root hi0)
      cross fin hc hz).2 n
  refine ⟨mid, h1, h2, ?_⟩
  change selWalk tc val s' (p.steps.take n) (rootSel s' act p.root) = some mid
  rw [StrandLocal.rootSel_same h.sameOn (h.bindRead hnr act)]
  exact h3

theorem base_avoid {support : RefSupport} (h : ∀ q ∈ support.places, q.root ≠ d) :
    ∀ q, support.base = some q → q.root ≠ d := fun q hq =>
  h q (List.mem_append_left _ (by simp [hq]))

/-- The known part of a location that leads a reference to places of roots `Z`
names, outside every frozen value, stands under such a root. -/
theorem locSelects_avoid (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} {act : ActId} {Z : Root → Prop} (l : Loc Ty) {ts : List Place} {base : Option RunBase}
    (hts : ∀ q ∈ ts, Z q.root) (hb : ∀ q, base = some q → Z q.root) (hne : ts ≠ [] ∨ base ≠ none)
    (out : ∀ q, q ∈ ts ∨ base.map RunBase.toPlace = some q → q.root.isFrozen = false)
    (hl : locSelects tc val s act l ts base = true) :
    ∃ fin, concretize tc val s act l.known = some fin ∧ Z (selRoot fin) := by
  cases l with
  | path p =>
    simp only [locSelects] at hl
    cases hc : concretize tc val s act p with
    | none => simp [hc] at hl
    | some walk =>
      rw [hc] at hl
      exact ⟨walk, hc, StrandLocal.matchesCapture_z (Z := Z) hl hts hb⟩
  | cover a t suf crossed =>
    unfold locSelects at hl
    simp only [Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨hall, hbase⟩ := hl
    cases hc : concretize tc val s act a with
    | none =>
      exfalso
      have hnone : ∀ q, concretizesB tc val s act (.cover a t suf crossed) q = false := by
        intro q
        simp [concretizesB, hc]
      cases hbq : base with
      | some b =>
        rw [hbq] at hbase
        simp only [hnone, hc] at hbase
        simp at hbase
      | none =>
        rcases hne with hne | hne
        · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ts hne
          have := hall q hq
          rw [hnone] at this
          cases this
        · exact hne hbq
    | some fin =>
      have hok := concretize_wf hnr hrw a hc
      have hcov : ∀ q, q.root.isFrozen = false →
          concretizesB tc val s act (.cover a t suf crossed) q = true → fin.holds q = true := by
        intro q nf hit
        have under := (Joins.under_iff.mp hit).under nf
        rw [hc] at under
        exact ov_holds_iff.mpr under
      refine ⟨fin, hc, ?_⟩
      cases hbq : base with
      | some b =>
        rw [hbq] at hbase
        have hzb : Z b.root := hb b hbq
        rcases Bool.or_eq_true_iff.mp hbase with h1 | h2
        · exact StrandLocal.sel_z_of_covers (Z := Z) hok hzb (hcov _ (out _ (.inr (by rw [hbq]; rfl))) h1)
        · simp only [hc] at h2
          cases fin with
          | one q => cases h2
          | elems b' es' =>
            have : b' = b := beq_iff_eq.mp h2
            subst this
            exact hzb
      | none =>
        rcases hne with hne | hne
        · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ts hne
          exact StrandLocal.sel_z_of_covers (Z := Z) hok (hts q hq) (hcov q (out q (.inl hq)) (hall q hq))
        · exact absurd hbq hne

/-- Where a reference is into no frozen value, no place it selects nor its
range's base is in one. -/
theorem outside_of {held : Held} {ts : List Place} (ht : held.targets = some ts) (into : held.intoFrozen = false)
    (elems : ∀ b es ks, held = .range b es ks → ∀ e ∈ es, e.root = b.root) :
    ∀ q, q ∈ ts ∨ held.base.map RunBase.toPlace = some q → q.root.isFrozen = false := by
  intro q hq
  cases held with
  | owned v => cases ht
  | ref p ks =>
    cases ht
    rcases hq with hq | hq
    · rw [List.mem_singleton.mp hq]
      exact into
    · cases hq
  | range b es ks =>
    cases ht
    rcases hq with hq | hq
    · rw [elems b _ ks rfl q hq]
      exact into
    · obtain rfl : b.toPlace = q := Option.some.inj hq
      exact into

/-- A walk to a selection outside every frozen value crosses no handle. -/
theorem no_content (hrw : rangesWellFormed s = true)
    (refs : ∀ r v ts, s.root? r = some v → v.targets = some ts → ∃ a n, r = .binding a n) {tc : TypeCells Ty}
    {val : Valuation} {act : ActId} {p : RPlace Ty} {fin : Sel} (hc : concretize tc val s act p = some fin)
    (nf : (selRoot fin).isFrozen = false) : .content ∉ p.steps := fun mem => by
  have facts : StrandLocal.WalkFacts (fun _ => True) s := {
    refs := refs
    ranges := fun r b es ks root => range_wf hrw root
    closed := fun r x _ _ => by
      cases x with
      | owned _ => exact trivial
      | ref _ _ => exact .inl trivial
      | range _ _ _ => exact .inl trivial }
  have frozen := StrandLocal.selWalk_content facts p.steps _ (StrandLocal.rootSel_ok facts (fun _ => trivial) p.root)
    mem fin hc
  rw [nf] at frozen
  cases frozen

theorem locHolds_release (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    (refs : ∀ r v ts, s.root? r = some v → v.targets = some ts → ∃ a n, r = .binding a n)
    {tc : TypeCells Ty} {val : Valuation} {act : ActId} (l : Loc Ty) {ts : List Place}
    {base : Option RunBase} (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q, base = some q → q.root ≠ d)
    (hne : ts ≠ [] ∨ base ≠ none)
    (out : ∀ q, q ∈ ts ∨ base.map RunBase.toPlace = some q → q.root.isFrozen = false)
    (hl : locHolds tc val s act l ts base = true) :
    locHolds tc val s' act l ts base = true := by
  unfold locHolds at hl ⊢
  obtain ⟨hls, hbd⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨fin, hc, hz, nf⟩ := locSelects_avoid (Z := fun r => r ≠ d ∧ r.isFrozen = false) hnr hrw l
    (fun q hq => ⟨hts q hq, out q (.inl hq)⟩) (fun q hq => ⟨hb q hq, out q.toPlace (.inr (by rw [hq]; rfl))⟩) hne out hls
  have none := no_content hrw refs hc nf
  have hw := concretize_good hnr hrw h l.known (fun _ at_ => absurd (List.mem_of_getElem? at_) none) hc hz
  have hcc : concretize tc val s' act l.known = concretize tc val s act l.known := by
    obtain ⟨mid, h1, _, h2⟩ := hw l.known.steps.length
    rw [StrandLocal.rplace_take_length] at h1 h2
    rw [h1, h2]
  rw [StrandLocal.boundedAt_same h.sameOn hw]
  exact Bool.and_eq_true_iff.mpr ⟨Joins.selects_moved_outside hcc out hls, hbd⟩

end Walks

/-! ## References typed, owners and apart entries -/

section Frame
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

theorem or_last {a b e e' : Bool} (h : (a || b || e) = true) (he : e = true → e' = true) :
    (a || b || e') = true := by
  cases a <;> cases b <;> cases e <;> cases e' <;> simp_all

theorem any_root_transfer {releasing releasing' : List Place} {d : Root}
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root) {r' : Root} (hne : r' ≠ d)
    (hd : releasing.any (·.root == r') = true) : releasing'.any (·.root == r') = true := by
  obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hd
  have e : q.root = r' := beq_iff_eq.mp hqr
  rcases hrel q hq with h1 | ⟨q', hq', h2⟩
  · exact absurd (e.symm.trans h1) hne
  · exact List.any_eq_true.mpr ⟨q', hq', beq_iff_eq.mpr (h2.trans e)⟩

omit [DecidableEq Ty] in
theorem ownersLive_release (h : Released d s s') {b : Body Ty} {act : ActId}
    {holes releasing releasing' : List Place} {a : AState Ty}
    (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ n, Root.binding act n = d → (s'.root? d).isSome = true → ∃ q ∈ releasing', q.root = d)
    (hf : ownersLive s b act holes releasing a = true) : ownersLive s' b act holes releasing' a = true := by
  unfold ownersLive at hf ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hf ⊢
  obtain ⟨hr1, hr2⟩ := hf
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨n, rfl, hsome⟩ := (StrandLocal.SameOn.mem_activationRoots s' act q).mp hq
    by_cases hqr : Root.binding act n = d
    · subst hqr
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      rw [hv]
      have hd' : releasing'.any (·.root == Root.binding act n) = true := by
        obtain ⟨q', hq', e⟩ := hpart n rfl hsome
        exact List.any_eq_true.mpr ⟨q', hq', beq_iff_eq.mpr e⟩
      simp [hd']
    · have hsome_s : (s.root? (.binding act n)).isSome = true := by
        rw [← h.root _ hqr]
        exact hsome
      have hq' : Root.binding act n ∈ s.activationRoots act :=
        (StrandLocal.SameOn.mem_activationRoots s act _).mpr ⟨n, rfl, hsome_s⟩
      have hfq := hr1 _ hq'
      rw [h.root _ hqr]
      cases hv : s.root? (.binding act n) with
      | none => simp
      | some hld =>
        simp only [hv] at hfq
        dsimp only at hfq ⊢
        exact or_last hfq (any_root_transfer hrel hqr)
  · have hq' := hr2 q hq
    rw [h.get? (hholes q hq)]
    exact hq'

end Frame

/-! ## The events a release appends -/

/-- An event kind that ends no reference and binds none: the free of
allocations, a share, a close or the end of a handle, the end of an object's life, the
start or the join of a strand, and what an atomic statement does before it
completes. -/
def InertKind : EvKind → Prop
  | .free _ => True
  | .handleEnd _ => True
  | .endOfLife _ _ => True
  | .share _ => True
  | .start _ => True
  | .join _ => True
  | .atomicBegin _ => True
  | .atomicEffect _ _ => True
  | .hostCall .. => True
  | .hostProduce .. => True
  | .hostResume _ => True
  | .hostNow .. => True
  | .close _ => True
  | _ => False

/-- An event of an atomic statement's completion: the completion itself, which
ends the strand's references into the object's state, or an event that ends no
reference. -/
def CompletionKind (k : EvKind) : Prop := InertKind k ∨ ∃ o, k = .atomicEnd o

/-- The consumption of a place under `d`, as a release makes it. -/
def ConsumeKind (d : Root) : EvKind → Prop
  | .access a => a.kind = .consume ∧ a.updateTarget = false ∧ a.place.root = d
  | _ => False

/-- An event that leaves valid every reference that selects nothing under `d`. -/
def Harmless (d : Root) (e : Event) : Prop := InertKind e.kind ∨ ConsumeKind d e.kind

theorem inert_step {R : Root} {t : History} {e : Event} (he : InertKind e.kind) :
    lastBind (t.push e) R = lastBind t R ∧ invEvOf (fun _ => none) e = none ∧
      ∀ ts base, completesState R ts base e = false := by
  obtain ⟨s0, k, o, bh⟩ := e
  cases k with
  | free n => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | handleEnd o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | endOfLife o' b' => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | share o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | close o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | start i => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | join i => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | atomicBegin o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | atomicEffect o' _ => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | hostCall f as k => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | hostProduce k v vs => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | hostResume k => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | hostNow f as k v vs accs => exact ⟨by rw [Creation.last_push], by simp [invEvOf], fun _ _ => rfl⟩
  | _ => exact absurd he (by simp [InertKind])

theorem consume_step {d R : Root} {ts : List Place} {base : RefSupport} {t : History} {e : Event}
    (he : ConsumeKind d e.kind) (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q ∈ base.places, q.root ≠ d) :
    lastBind (t.push e) R = lastBind t R ∧
      ∀ ev, invEvOf (fun _ => none) e = some ev →
        ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
          (match ev with | .scopeEnd rs => rs.contains R | _ => false) = false := by
  obtain ⟨s0, k, o, bh⟩ := e
  cases k with
  | access a =>
    obtain ⟨hk, hu, hr⟩ := he
    refine ⟨by rw [Creation.last_push], fun ev hev => ?_⟩
    simp only [invEvOf, hk, hu] at hev
    cases hev
    refine ⟨List.any_eq_false.mpr (fun q hq => ?_), ?_, rfl⟩
    · have := StrandLocal.covers_false (p := a.place) (q := q) (by rw [hr]; exact hts q hq)
      simp [invalidates, machineRel, this]
    · show base.places.any (rangePathEnds (.consume a.place)) = false
      refine List.any_eq_false.mpr (fun q hq => ?_)
      have := StrandLocal.covers_false (p := a.place) (q := q) (by rw [hr]; exact hb q hq)
      simp [rangePathEnds, invalidates, rangePathRel, this]
  | _ => exact absurd he (by simp [ConsumeKind])

theorem append_cons_toArray (t : History) (e : Event) (es : List Event) :
    t ++ (e :: es).toArray = (t.push e) ++ es.toArray := by
  apply Array.ext'
  simp

theorem append_toArray_append (t : History) (xs ys : List Event) :
    (t ++ xs.toArray) ++ ys.toArray = t ++ (xs ++ ys).toArray := by
  apply Array.ext'
  simp

theorem refValid_extend {d R : Root} {ts : List Place} {base : RefSupport}
    (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q ∈ base.places, q.root ≠ d) :
    ∀ (evs : List Event), (∀ e ∈ evs, Harmless d e) → ∀ (t : History) (i : Nat),
      lastBind t R = some (i, ts, base) → refValid t R = true →
      refValid (t ++ evs.toArray) R = true := by
  intro evs
  induction evs with
  | nil =>
    intro _ t i hl hv
    simpa using hv
  | cons e es ih =>
    intro hh t i hl hv
    rw [append_cons_toArray]
    have he := hh e List.mem_cons_self
    have step : lastBind (t.push e) R = lastBind t R ∧
        ∀ ev, invEvOf (fun _ => none) e = some ev →
          ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
            (match ev with | .scopeEnd rs => rs.contains R | _ => false) = false := by
      rcases he with hi | hc
      · obtain ⟨same, none', _⟩ := inert_step (R := R) (t := t) hi
        exact ⟨same, fun ev hev => by rw [none'] at hev; cases hev⟩
      · exact consume_step (R := R) (t := t) hc hts hb
    have calm : completesState R ts base e = false := by
      refine Creation.completes_none fun o kind => ?_
      rcases he with hi | hc
      · rw [kind] at hi
        exact hi
      · rw [kind] at hc
        exact hc
    obtain ⟨same, ok⟩ := step
    have hl' : lastBind (t.push e) R = some (i, ts, base) := same.trans hl
    have hv' : refValid (t.push e) R = true := Creation.valid_push hl hv e same ok calm
    exact ih (fun e' he' => hh e' (List.mem_cons_of_mem _ he')) (t.push e) i hl' hv'

/-- Events that end no reference at all leave every reference valid. -/
theorem refValid_extend_inert {R : Root} :
    ∀ (evs : List Event), (∀ e ∈ evs, InertKind e.kind) → ∀ (t : History) (i : Nat)
      (ts : List Place) (base : RefSupport),
      lastBind t R = some (i, ts, base) → refValid t R = true →
      refValid (t ++ evs.toArray) R = true := by
  intro evs
  induction evs with
  | nil =>
    intro _ t i ts base hl hv
    simpa using hv
  | cons e es ih =>
    intro hh t i ts base hl hv
    rw [append_cons_toArray]
    obtain ⟨same, none', calm⟩ := inert_step (R := R) (t := t) (hh e List.mem_cons_self)
    have hl' : lastBind (t.push e) R = some (i, ts, base) := same.trans hl
    have hv' : refValid (t.push e) R = true :=
      Creation.valid_push hl hv e same (fun ev hev => by rw [none'] at hev; cases hev) (calm ts base)
    exact ih (fun e' he' => hh e' (List.mem_cons_of_mem _ he')) (t.push e) i ts base hl' hv'

/-- The events of a completion leave valid every reference that lies in no
object's state. -/
theorem refValid_extend_completion {R : Root} {ts : List Place} {base : RefSupport}
    (away : ∀ q ∈ ts ++ base.places, ∀ o, q.root ≠ .state o) :
    ∀ (evs : List Event), (∀ e ∈ evs, CompletionKind e.kind) → ∀ (t : History) (i : Nat),
      lastBind t R = some (i, ts, base) → refValid t R = true → refValid (t ++ evs.toArray) R = true := by
  intro evs
  induction evs with
  | nil =>
    intro _ t i hl hv
    simpa using hv
  | cons e es ih =>
    intro hh t i hl hv
    rw [append_cons_toArray]
    have step : lastBind (t.push e) R = lastBind t R ∧ invEvOf (fun _ => none) e = none := by
      rcases hh e List.mem_cons_self with inert | ⟨o, kind⟩
      · obtain ⟨same, none', _⟩ := inert_step (R := R) (t := t) inert
        exact ⟨same, none'⟩
      · exact ⟨by simp [Creation.last_push, kind], by simp [invEvOf, kind]⟩
    obtain ⟨same, none'⟩ := step
    exact ih (fun e' he' => hh e' (List.mem_cons_of_mem _ he')) (t.push e) i (same.trans hl)
      (Creation.valid_push hl hv e same (fun ev hev => by rw [none'] at hev; cases hev)
        (Creation.completes_away away))

theorem lastBind_of_valid {t : History} {R : Root} (hv : refValid t R = true) :
    ∃ i ts base, lastBind t R = some (i, ts, base) := by
  unfold refValid refValidWith at hv
  cases hb : lastBind t R with
  | none => simp [hb] at hv
  | some x =>
    obtain ⟨i, ts, base⟩ := x
    exact ⟨i, ts, base, rfl⟩

/-! ## A frame agrees after a root it does not read is consumed -/

section FrameLemma
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

/-- A frame that agrees with the analysis's state before a release that
consumes the root `d`, which it does not read, agrees with it after.

What the frame must not read of `d`: no live binding of its activation is `d`
(`hlive`); no entry binding is (`hentN`); the references its entry bindings and
valid holders hold select nothing under `d` (`hent`, `hhold`), nor does what the trace recorded for a
valid holder (`hrec`); no place a step above writes is under `d` (`hholes`).
What the strand still owes: the roots it owed a release at, but `d`, are still
owed after it (`hrel`), and so is `d` where a part of it remains (`hpart`).
The trace after is the trace before and events that end no reference selecting
nothing under `d` (`hev`). The frozen values stored handles name stay
(`handles`), and a location still leads each valid reference into a frozen
value to its places (`lands`). -/
theorem frameAgrees_release (h : Released d s s') (hnr : NoRef d s)
    (refs : ∀ r v ts, s.root? r = some v → v.targets = some ts → ∃ a n, r = .binding a n) (handles : HandlesKept s s')
    {tc : TypeCells Ty} {val : Valuation} {trace trace' : History} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {holes releasing releasing' : List Place} {a : AState Ty} {waiting : List (String × Place)}
    (lands : ∀ g ∈ a.holders, g.invalid = none → ∀ held, s.root? (.binding act g.name) = some held →
      held.intoFrozen = true → ∃ l ∈ g.targets, locHolds tc val s' act l (held.targets.getD []) held.base = true)
    (hlive : ∀ x ∈ a.live, Root.binding act x ≠ d)
    (hentN : ∀ y, Root.binding act (entryName y) ≠ d)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (hhold : ∀ g ∈ a.holders, g.invalid = none → NamedAvoids d s act g.name)
    (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ n, Root.binding act n = d → (s'.root? d).isSome = true → ∃ q ∈ releasing', q.root = d)
    (hrec : ∀ g ∈ a.holders, g.invalid = none → ∀ held ts, s.root? (.binding act g.name) = some held →
      held.targets = some ts → ∀ i ts0 base0,
        lastBind trace (.binding act g.name) = some (i, ts0, base0) → RootsAvoid d ts0 base0)
    (hev : ∃ evs : List Event, trace' = trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s' trace' rt b act holes releasing' a waiting = true := by
  obtain ⟨evs, rfl, hevs⟩ := hev
  unfold frameAgrees at hag ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag ⊢
  obtain ⟨⟨⟨hA, hB⟩, ⟨⟨hC, hD⟩, hE⟩⟩, hF⟩ := hag
  have hrw : rangesWellFormed s = true := (Bool.and_eq_true_iff.mp hE).2
  refine ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact fitsIn_release h hnr hlive hent hA
  · exact ownersLive_release h hholes hrel hpart hB
  · rw [StrandLocal.rowsApartHeld_congr h.sameOn hentN]
    exact hC
  · rw [StrandLocal.refsTyped_congr h.sameOn (h.bindRead hnr act) hent hhold]
    exact hD
  · exact heldWellFormed_release h hE
  · intro g hg
    cases hv : g.invalid with
    | some x => exact Or.inl (by simp)
    | none =>
      rcases hF g hg with hinv | hm
      · simp [hv] at hinv
      · right
        have hnm := hhold g hg hv
        cases hr : s.root? (.binding act g.name) with
        | none => simp [hr] at hm
        | some held =>
          cases ht : held.targets with
          | none => simp [hr, ht] at hm
          | some ts =>
            simp only [hr, ht, Bool.and_eq_true, List.all_eq_true] at hm
            obtain ⟨⟨⟨hl, hp⟩, hrv⟩, hfit⟩ := hm
            have hne : Root.binding act g.name ≠ d := by
              intro e
              rw [e] at hr
              have := hnr _ hr
              rw [ht] at this
              cases this
            have hh : HeldAvoids d held := hnm held hr
            have hra := heldAvoids_roots hh ht
            rw [h.root _ hne, hr]
            simp only [ht, Bool.and_eq_true, List.all_eq_true]
            refine ⟨⟨⟨?_, fun q hq => ?_⟩, ?_⟩, ?_⟩
            · cases into : held.intoFrozen with
              | true =>
                obtain ⟨l0, hl0, here⟩ := lands g hg hv held hr into
                rw [ht] at here
                exact List.any_eq_true.mpr ⟨l0, hl0, here⟩
              | false =>
                obtain ⟨l0, hl0, hl0'⟩ := List.any_eq_true.mp hl
                exact List.any_eq_true.mpr
                  ⟨l0, hl0, locHolds_release hnr hrw h refs l0 hra.1 (base_avoid hra.2) (StrandLocal.held_ne ht)
                    (outside_of ht into fun b es ks eq => range_wf hrw (eq ▸ hr)) hl0'⟩
            · exact (h.placeExists (hra.1 q hq)).trans (hp q hq)
            · obtain ⟨i, ts0, base0, hlb⟩ := lastBind_of_valid hrv
              have hra0 := hrec g hg hv held ts hr ht i ts0 base0 hlb
              exact refValid_extend hra0.1 hra0.2 evs hevs trace i hlb hrv
            · rw [StrandLocal.heldFits_congr h.sameOn hh handles]
              exact hfit

end FrameLemma


/-! ## The machine a release leaves -/

section Machine
variable {P : Type}

/-- Machine `m1` is machine `m` with events of kinds `K` appended to its
trace; its store, strands, record and end are `m`'s. -/
structure Extends (K : EvKind → Prop) (m m1 : Machine P) : Prop where
  store : m1.store = m.store
  record : m1.record = m.record
  ended : m1.ended = m.ended
  strands : m1.strands = m.strands
  trace : m.record = true → ∃ evs : List Event, m1.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, K e.kind

theorem Extends.refl (K : EvKind → Prop) (m : Machine P) : Extends K m m where
  store := rfl
  record := rfl
  ended := rfl
  strands := rfl
  trace _ := ⟨[], by simp, by simp⟩

theorem Extends.trans {K : EvKind → Prop} {m m1 m2 : Machine P} (h1 : Extends K m m1)
    (h2 : Extends K m1 m2) : Extends K m m2 where
  store := h2.store.trans h1.store
  record := h2.record.trans h1.record
  ended := h2.ended.trans h1.ended
  strands := h2.strands.trans h1.strands
  trace hr := by
    obtain ⟨e1, t1, k1⟩ := h1.trace hr
    obtain ⟨e2, t2, k2⟩ := h2.trace (h1.record.trans hr)
    refine ⟨e1 ++ e2, ?_, ?_⟩
    · rw [t2, t1, append_toArray_append]
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact k1 e h
      · exact k2 e h

theorem Extends.mono {K K' : EvKind → Prop} (hK : ∀ k, K k → K' k) {m m1 : Machine P}
    (h : Extends K m m1) : Extends K' m m1 where
  store := h.store
  record := h.record
  ended := h.ended
  strands := h.strands
  trace hr := by
    obtain ⟨evs, t, k⟩ := h.trace hr
    exact ⟨evs, t, fun e he => hK _ (k e he)⟩

theorem Extends.setObj (K : EvKind → Prop) (m : Machine P) (o : ObjId) (ob : Obj) :
    Extends K m (m.setObj o ob) where
  store := rfl
  record := rfl
  ended := rfl
  strands := rfl
  trace _ := ⟨[], by simp [Machine.setObj], by simp⟩

theorem Extends.emit (K : EvKind → Prop) (m : Machine P) (s : StrandId) {ks : List EvKind}
    (hk : ∀ k ∈ ks, K k) : Extends K m (m.emit s ks) where
  store := Machine.emit_store m s ks
  record := by unfold Machine.emit; split <;> rfl
  ended := by unfold Machine.emit; split <;> rfl
  strands := Machine.emit_strands m s ks
  trace hr := by
    refine ⟨ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event), ?_, ?_⟩
    · unfold Machine.emit
      rw [ite_eq_left hr]
    · intro e he
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp he
      exact hk k hk'

theorem endHandle_extends {m m1 : Machine P} {s : StrandId} {o : ObjId} {r : Option Place}
    {pend : List Pending} (h : endHandle m s o r = .ok (m1, pend)) :
    Extends InertKind m m1 ∧ ∀ q ∈ pend, ∃ o' r', q = Pending.endOfLife o' r' := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine ⟨(Extends.setObj _ _ _ _).trans (Extends.emit _ _ _ ?_), ?_⟩
       · intro k hk
         rw [List.mem_singleton] at hk
         subst hk
         exact trivial
       · intro q hq
         first
           | (simp at hq; done)
           | exact ⟨_, _, List.mem_singleton.mp hq⟩)

theorem endHandles_extends {s : StrandId} {os : List ObjId} {m m1 : Machine P}
    {pend : List Pending} (h : endHandles m s os = .ok (m1, pend)) :
    Extends InertKind m m1 ∧ ∀ q ∈ pend, ∃ o' r', q = Pending.endOfLife o' r' := by
  induction os generalizing m m1 pend with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Extends.refl _ _, fun q hq => by simp at hq⟩
  | cons o os ih =>
    cases h1 : endHandle m s o none with
    | error err => simp [endHandles, h1] at h
    | ok r1 =>
      obtain ⟨m2, p⟩ := r1
      cases h2 : endHandles m2 s os with
      | error err => simp [endHandles, h1, h2] at h
      | ok r2 =>
        obtain ⟨m3, q⟩ := r2
        simp only [endHandles, h1, h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, k1⟩ := endHandle_extends h1
        obtain ⟨e2, k2⟩ := ih h2
        refine ⟨e1.trans e2, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact k1 x hx
        · exact k2 x hx

/-- What a release leaves: the store after the consumption of its place, and
the events that follow, the consumption's, the free's and the ends of
handles'; what it owes next is the ends of life of the objects whose last
handle it ended. -/
theorem release_shape {walk : Owned → List ObjId} {m m1 : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (m1, pend)) :
    ∃ store, m.store.put p none = some store ∧
      Extends (fun k => InertKind k ∨ ConsumeKind p.root k) ({ m with store := store } : Machine P) m1 ∧
      ∀ q ∈ pend, ∃ o' r', q = Pending.endOfLife o' r' := by
  cases hg : m.store.get? p with
  | none => simp [release, hg] at h
  | some hd =>
    cases hp : m.store.put p none with
    | none => simp [release, hg, hp] at h
    | some store =>
      refine ⟨store, rfl, ?_⟩
      have hconsume : ∀ k ∈ [EvKind.access { kind := .consume, place := p }],
          InertKind k ∨ ConsumeKind p.root k := by
        intro k hk
        rw [List.mem_singleton] at hk
        subst hk
        exact Or.inr ⟨rfl, rfl, rfl⟩
      have hinert : ∀ k, InertKind k → InertKind k ∨ ConsumeKind p.root k := fun k hk => Or.inl hk
      cases hd with
      | ref q =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Extends.emit _ _ _ hconsume, fun q hq => by simp at hq⟩
      | range b es =>
        simp only [release, hg, hp, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Extends.emit _ _ _ hconsume, fun q hq => by simp at hq⟩
      | owned v =>
        simp only [release, hg, hp] at h
        split at h
        · obtain ⟨e, k⟩ := endHandles_extends h
          exact ⟨(Extends.emit _ _ _ hconsume).trans (e.mono hinert), k⟩
        · obtain ⟨e, k⟩ := endHandles_extends h
          refine ⟨(Extends.emit _ _ _ hconsume).trans ((Extends.emit _ _ _ ?_).trans (e.mono hinert)), k⟩
          intro k hk
          rw [List.mem_singleton] at hk
          subst hk
          exact Or.inl trivial

/-- An object's end of life with no receiver changes no store and appends
the event of its end; it owes the release of the object's root. -/
theorem endOfLife_shape {m m1 : Machine P} {s : StrandId} {o : ObjId} {pend : List Pending}
    (h : endOfLife m s o none = .ok (m1, pend)) :
    Extends InertKind m m1 ∧ ∃ root walk, pend = [Pending.release root walk] := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine ⟨(Extends.setObj _ _ _ _).trans (Extends.emit _ _ _ ?_), _, _, rfl⟩
       intro k hk
       rw [List.mem_singleton] at hk
       subst hk
       exact trivial)

/-- The machine a close leaves: the place of its handle is empty in the store,
the strands are the same, and it records the consumption of the handle, the
close and the end of the handle. It owes at most an end of life [EXEC-2]. -/
theorem close_shape {m m1 : Machine P} {s : StrandId} {holding : List ObjId} {p d : Place} {pend : List Pending}
    (h : Kernel.close m s holding p d = .ok (m1, pend)) :
    ∃ o store, m.store.get? p = some (.owned (.handle o)) ∧ m.store.put p none = some store ∧
      Extends (fun k => InertKind k ∨ ConsumeKind p.root k) { m with store } m1 ∧
      ∀ q ∈ pend, ∃ o r, q = Pending.endOfLife o r := by
  simp only [Kernel.close] at h
  split at h
  · rename_i o t _ _ get put
    obtain ⟨last, life⟩ := endHandle_extends h
    refine ⟨o, t, get, put, .trans (.emit _ _ _ ?_) (last.mono fun _ => .inl), life⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl trivial
  · cases h
  · cases h

/-- What a step records, it records in order at the end of the trace. -/
theorem emit_kinds (m : Machine P) (s : StrandId) (ks : List EvKind) (hr : m.record = true) :
    ∃ evs : List Event, (m.emit s ks).trace = m.trace ++ evs.toArray ∧ evs.map (·.kind) = ks :=
  ⟨ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event),
    by unfold Machine.emit; rw [ite_eq_left hr], by simp [List.map_map, Function.comp_def]⟩

/-- An end of life that delivers leaves every strand, owes nothing more and
records the end, the consumption of the object's state and the write of the
close's result, in that order [EXEC-2]. `life_put` gives its store. -/
theorem life_shape {m m1 : Machine P} {s : StrandId} {o : ObjId} {d : Place} {pend : List Pending}
    (h : endOfLife m s o (some d) = .ok (m1, pend)) :
    ∃ ob, m.obj? o = some ob ∧ m1.record = m.record ∧ m1.ended = m.ended ∧ m1.strands = m.strands ∧ pend = [] ∧
      (m.record = true → ∃ (evs : List Event) (a : StrandId),
        m1.trace = (m.trace ++ evs.toArray).push ⟨s, .access { kind := .write, place := d }, a, false⟩ ∧
        evs.map (·.kind) = [.endOfLife o true, .access { kind := .consume, place := ⟨ob.kind.root o, []⟩ }]) := by
  simp only [endOfLife, Option.isSome_some] at h
  split at h
  · cases h
  rename_i ob look
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i t _
  cases h
  let a := m.setObj o { ob with live := false }
  let b := a.emit s [.endOfLife o true]
  let c : Machine P := { b with store := t }
  let took : EvKind := .access { kind := .consume, place := ⟨ob.kind.root o, []⟩ }
  let wrote : EvKind := .access { kind := .write, place := d }
  have first := Extends.emit (fun _ => True) a s (ks := [.endOfLife o true]) fun _ _ => trivial
  have second := Extends.emit (fun _ => True) c s (ks := [took, wrote]) fun _ _ => trivial
  refine ⟨ob, look, second.record.trans first.record, second.ended.trans first.ended,
    second.strands.trans first.strands, rfl, fun hr => ?_⟩
  obtain ⟨xs, grown, kinds⟩ := emit_kinds a s [.endOfLife o true] hr
  have on : c.record = true := first.record.trans hr
  refine ⟨xs ++ [⟨s, took, c.originOf s, false⟩], c.originOf s, ?_, by rw [List.map_append, kinds]; rfl⟩
  have after : (c.emit s [took, wrote]).trace = c.trace ++
      ([⟨s, took, c.originOf s, false⟩, ⟨s, wrote, c.originOf s, false⟩] : List Event).toArray := by
    unfold Machine.emit
    rw [ite_eq_left on]
    rfl
  refine after.trans ?_
  rw [show c.trace = m.trace ++ xs.toArray from grown]
  apply Array.ext'
  simp [wrote]

/-- An end of life leaves every strand and puts no reference into a root. -/
theorem life_unbinding {m m1 : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place} {pend : List Pending}
    (h : endOfLife m s o recv = .ok (m1, pend)) (hr : m.record = true) :
    m1.strands = m.strands ∧ ∃ evs : List Event, m1.trace = m.trace ++ evs.toArray ∧
      ∀ e ∈ evs, ∀ q ts b, e.kind ≠ .refBind q ts b := by
  cases recv with
  | none =>
    have extends' := (endOfLife_shape h).1
    obtain ⟨evs, grown, kinds⟩ := extends'.trace hr
    refine ⟨extends'.strands, evs, grown, fun e he q ts b kind => ?_⟩
    have inert := kinds e he
    rw [kind] at inert
    exact inert
  | some d =>
    obtain ⟨ob, _, _, _, strands, _, trace⟩ := life_shape h
    obtain ⟨evs, a, grown, kinds⟩ := trace hr
    refine ⟨strands, evs ++ [⟨s, .access { kind := .write, place := d }, a, false⟩], ?_, fun e he q ts b kind => ?_⟩
    · rw [grown]
      apply Array.ext'
      simp
    · rcases List.mem_append.mp he with he | he
      · have mem := List.mem_map_of_mem (f := fun e : Event => e.kind) he
        rw [kinds, kind] at mem
        simp at mem
      · rw [List.mem_singleton.mp he] at kind
        cases kind

theorem pendingPlaces_of_ends {pend : List Pending} (h : ∀ q ∈ pend, ∃ o r, q = Pending.endOfLife o r) :
    pendingPlaces pend = [] := by
  unfold pendingPlaces
  apply List.filterMap_eq_nil_iff.mpr
  intro q hq
  obtain ⟨o, r, rfl⟩ := h q hq
  rfl

theorem pendingPlaces_append (xs ys : List Pending) :
    pendingPlaces (xs ++ ys) = pendingPlaces xs ++ pendingPlaces ys := by
  unfold pendingPlaces
  exact List.filterMap_append

theorem pendingPlaces_release (p : Place) (w : Owned → List ObjId) (tail : List Pending) :
    pendingPlaces (Pending.release p w :: tail) = p :: pendingPlaces tail := by
  simp [pendingPlaces]

theorem pendingPlaces_endOfLife (o : ObjId) (r : Option Place) (tail : List Pending) :
    pendingPlaces (Pending.endOfLife o r :: tail) = pendingPlaces tail := by
  simp [pendingPlaces]

end Machine

/-! ## The frame's types, and what a frame reads -/

section Agrees
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What the frame `f` of the machine `m` must not read of the consumed root
`d` (the hypotheses of `frameAgrees_release`, but those about what is owed):
its entry bindings are not `d`; and at the node it is at, no live binding is
`d`, and the references its entry bindings and valid holders hold, and the
trace recorded of the holders, select nothing under `d`. -/
def FrameUnread (R : SeqRun C P Ty) (m : Machine P) (d : Root) (f : Frame P) : Prop :=
  (∀ y, Root.binding f.act (entryName y) ≠ d) ∧
  ∀ fn j b a, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    (∀ x ∈ a.live, Root.binding f.act x ≠ d) ∧
    (∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d m.store f.act (entryName x)) ∧
    (∀ g ∈ a.holders, g.invalid = none → NamedAvoids d m.store f.act g.name) ∧
    (∀ g ∈ a.holders, g.invalid = none → ∀ held ts, m.store.root? (.binding f.act g.name) = some held →
      held.targets = some ts → ∀ i ts0 base0,
        lastBind m.trace (.binding f.act g.name) = some (i, ts0, base0) → RootsAvoid d ts0 base0)

omit [Code C P] in
/-- No reference a frame reads selects a root the frame does not read. -/
theorem unread_ne {R : SeqRun C P Ty} {m : Machine P} {d : Root} {g : Frame P} (unread : FrameUnread R m d g)
    {r : Root} (named : SharesKept.Named R m.store g r) : r ≠ d := by
  rintro same
  obtain ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, reads⟩ := named
  obtain ⟨_, here⟩ := unread
  obtain ⟨_, _, holders, _⟩ := here fn j b a point body state
  have avoids : HeldAvoids d held := by
    obtain ⟨z, hz, valid, rfl⟩ := reads
    exact holders z hz valid held root
  obtain ⟨one, base⟩ := heldAvoids_roots avoids targets
  exact SharesKept.of_points (Z := fun r => r ≠ d) ⟨one, base⟩ sel same

/-- A release of a root a frame does not read keeps where its references into
frozen values lead, where it keeps the frozen values handles and arguments
name. -/
theorem lands_release {R : SeqRun C P Ty} {m m' x : Machine P} {d : Root} (reach : R.Reached x)
    (h : Released d m.store m'.store) (hnr : NoRef d m.store) (wf : rangesWellFormed m.store = true)
    {v : Valuation} {frames : List (Frame P)} {f : Frame P} (unread : FrameUnread R m d f)
    (kept : FrozenBindings.FrozenKept m.store m'.store f.act) (keeps : SharesKept.Keeps R v m.store frames f) :
    SharesKept.FrozenLands R v m.store m'.store f :=
  keeps.lands (frames' := frames) reach wf (h.refs hnr f.act) kept (fun r _ named => h.root r (unread_ne unread named))
    fun r _ _ => congrFun (StrandLocal.stackRootTy_congr h.sameOn frames fun g _ => h.bindRead hnr g.act) r

/-- What a release keeps of the frozen values the frames name: those handles
and arguments name, and where each valid reference into one leads. -/
structure FrozenStays (R : SeqRun C P Ty) (m m' : Machine P) (frames : List (Frame P)) : Prop where
  refs : ∀ r v ts, m.store.root? r = some v → v.targets = some ts → ∃ a n, r = .binding a n
  kept : ∀ g ∈ frames, FrozenBindings.FrozenKept m.store m'.store g.act
  lands : ∀ g ∈ frames, SharesKept.FrozenLands R (R.val m g) m.store m'.store g

omit [Code C P] in
/-- A frame that agrees with the analysis before a release that consumes a
root `d` it does not read agrees after, under the valuation of the machine
before (`frameAgrees_release`). -/
theorem frameAgreesAt_release {R : SeqRun C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store) {all : List (Frame P)} (stays : FrozenStays R m m' all)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} {f : Frame P} (mem : f ∈ all) {holes releasing releasing' : List Place}
    (hun : FrameUnread R m d f) (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ n, Root.binding f.act n = d → (m'.store.root? d).isSome = true →
      ∃ q ∈ releasing', q.root = d)
    (hag : (R.valuedAt m).FrameAgreesAt m frames f holes releasing) :
    (R.valuedAt m).FrameAgreesAt m' frames f holes releasing' := by
  obtain ⟨fn, j, b, a, hn, hb, ha, hag⟩ := hag
  obtain ⟨hentN, hu⟩ := hun
  obtain ⟨hlive, hent, hhold, hrec⟩ := hu fn j b a hn hb ha
  refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
  have hrt : (R.valuedAt m).rootTy frames m'.store = (R.valuedAt m).rootTy frames m.store :=
    StrandLocal.stackRootTy_congr h.sameOn frames (fun g _ => h.bindRead hnr g.act)
  rw [hrt]
  exact frameAgrees_release h hnr stays.refs (stays.kept f mem).1 (stays.lands f mem fn j b a hn hb ha) hlive hentN
    hent hhold hholes hrel hpart hrec hev hag

end Agrees


/-! ## The frames that wait -/

section Waiting
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

omit [DecidableEq Ty] in
theorem protectHeld_release (h : Released d s s') {a : AState Ty} {act : ActId} {q : Place}
    (hp : protectHeld (waitingRefs s a act) q = true) :
    protectHeld (waitingRefs s' a act) q = true := by
  unfold protectHeld at hp ⊢
  rw [List.all_eq_true] at hp ⊢
  intro x hx
  obtain ⟨hh, hhm, hxe⟩ := List.mem_filterMap.mp hx
  have hx' : hh.invalid.isSome = false ∧ s'.root? (.binding act hh.name) = some x := by
    cases hi : hh.invalid.isSome with
    | true => simp [hi] at hxe
    | false => simp [hi] at hxe; exact ⟨rfl, hxe⟩
  by_cases hr : Root.binding act hh.name = d
  · rw [hr] at hx'
    have ht : x.targets = none := h.noRef x hx'.2
    cases x with
    | owned o => simp [Held.targets, Held.base, Held.selectors]
    | ref q => simp [Held.targets] at ht
    | range b es => simp [Held.targets] at ht
  · apply hp x
    refine List.mem_filterMap.mpr ⟨hh, hhm, ?_⟩
    simp [hx'.1, ← h.root _ hr, hx'.2]

theorem waitsHeld_release (h : Released d s s') {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn r : Nat} {actg : ActId} {fa : Nat} {acta : ActId}
    {dests : List Place}
    (hge : ∀ y, Root.binding actg (entryName y) ≠ d) (hae : ∀ y, Root.binding acta (entryName y) ≠ d)
    (hw : waitsHeld tc prog pr s fn r actg fa acta dests = true) :
    waitsHeld tc prog pr s' fn r actg fa acta dests = true := by
  unfold waitsHeld at hw ⊢
  cases hbg : prog[fn]? with
  | none => simp [hbg] at hw
  | some bg =>
    cases hba : prog[fa]? with
    | none => simp [hbg, hba] at hw
    | some ba =>
      simp only [hbg, hba, Bool.and_eq_true] at hw ⊢
      obtain ⟨hcalls, hrest⟩ := hw
      refine ⟨hcalls, ?_⟩
      cases hin : ((analyzeBody tc (pr fn) bg).pass.ins[r]?).bind id with
      | none => simp [hin] at hrest
      | some a =>
        have wg := fun b : Body Ty => StrandLocal.writeEntryPlaces_congr (b := b) (act := actg) h.sameOn hge
        have wa := fun b : Body Ty => StrandLocal.writeEntryPlaces_congr (b := b) (act := acta) h.sameOn hae
        simp only [hin, Bool.and_eq_true] at hrest ⊢
        simp only [wg, wa]
        obtain ⟨all, parts⟩ := hrest
        refine ⟨List.all_eq_true.mpr fun q hq => ?_, List.all_eq_true.mpr fun q hq => ?_⟩
        · have hq' := List.all_eq_true.mp all q hq
          simpa only [WaitingView.allows] using hq'
        · have hq' := List.all_eq_true.mp parts q hq
          simp only [WaitingView.allowsStructural, Bool.and_eq_true] at hq' ⊢
          exact ⟨hq'.1, protectHeld_release h hq'.2⟩

end Waiting

section Stacks
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [Code C P] in
theorem waitsHeldAt_release {R : SeqRun C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) {g above : Frame P}
    (hg : ∀ y, Root.binding g.act (entryName y) ≠ d) (ha : ∀ y, Root.binding above.act (entryName y) ≠ d)
    (hw : R.WaitsHeldAt m g above) : R.WaitsHeldAt m' g above := by
  obtain ⟨fn, r, fa, ja, h1, h2, h3⟩ := hw
  exact ⟨fn, r, fa, ja, h1, h2, waitsHeld_release h hg ha h3⟩

omit [Code C P] in
/-- A waiting frame keeps its pending results' positions and its holders
clear of the places owed after a release of a root it holds no binding at
and no saved result lies under. -/
theorem pendingHeld_release {R : SeqRun C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    {g above : Frame P} {rest : List (Frame P)} {holes : List Place}
    (hg : ∀ n, Root.binding g.act n ≠ d) (hdest : ∀ q ∈ above.dests, q.root ≠ d)
    (hp : (R.valuedAt m).PendingHeld m g rest holes above) :
    (R.valuedAt m).PendingHeld m' g rest holes above := by
  obtain ⟨⟨fn, j, b, a, h1, h2, h3, held⟩, dests, distinct⟩ := hp
  refine ⟨⟨fn, j, b, a, h1, h2, h3, fun z hz hv x hx => held z hz hv x ?_⟩, fun i q hq => ?_, distinct⟩
  · rw [← h.root _ (hg z.name)]
    exact hx
  · obtain ⟨fa, ja, b', t, p1, p2, p3, pos⟩ := dests i q hq
    refine ⟨fa, ja, b', t, p1, p2, p3, ?_⟩
    have hrt : (R.valuedAt m).rootTy (g :: rest) m'.store = (R.valuedAt m).rootTy (g :: rest) m.store :=
      StrandLocal.stackRootTy_congr h.sameOn _ (fun g' _ => h.bindRead hnr g'.act)
    rw [hrt, (CallFill.position_root (h.root _ (hdest q (List.mem_of_getElem? hq)))).2]
    exact pos

omit [Code C P] in
/-- The frames that wait still agree after a release of a root they do not
read: the places the frames above them may write are not under it, and no
waiting activation has a binding at it. Of the frame above them only its entry
bindings matter. -/
theorem suspendedAgree_release {R : SeqRun C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store) {all : List (Frame P)} (stays : FrozenStays R m m' all)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} (hnames : ∀ g ∈ frames, ∀ y, Root.binding g.act (entryName y) ≠ d)
    (hdest : ∀ g ∈ frames, ∀ q ∈ g.dests, q.root ≠ d) :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P),
      (∀ g ∈ callers, g ∈ frames) → (∀ g ∈ callers, g ∈ all) → (∀ g ∈ callers, FrameUnread R m d g) → (∀ g ∈ callers, ∀ n, Root.binding g.act n ≠ d) →
      (∀ q ∈ holes, q.root ≠ d) → above ∈ frames →
      (R.valuedAt m).SuspendedAgree m frames holes above callers →
      (R.valuedAt m).SuspendedAgree m' frames holes above callers := by
  intro callers
  induction callers with
  | nil => intro _ _ _ _ _ _ _ _ _; simp [SeqRun.SuspendedAgree]
  | cons g rest ih =>
    intro holes above hmem hall hun hoff hholes hab hs
    simp only [SeqRun.SuspendedAgree] at hs ⊢
    obtain ⟨hf, hw, hp, hrest⟩ := hs
    have hg : g ∈ frames := hmem g List.mem_cons_self
    have hholes' : ∀ q ∈ holes ++ above.dests, q.root ≠ d := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hholes q hq
      · exact hdest above hab q hq
    refine ⟨?_, ?_, pendingHeld_release h hnr (hoff g List.mem_cons_self) (hdest above hab) hp, ?_⟩
    · exact frameAgreesAt_release h hnr stays hev (hall g List.mem_cons_self) (hun g List.mem_cons_self) hholes' (fun q hq => by simp at hq)
        (fun n hn _ => absurd hn (hoff g List.mem_cons_self n)) hf
    · exact waitsHeldAt_release (R := R.valuedAt m) h (hnames g hg) (hnames above hab) hw
    · exact ih (holes ++ above.dests) g (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (fun x hx => hun x (List.mem_cons_of_mem _ hx))
        (fun x hx => hoff x (List.mem_cons_of_mem _ hx)) hholes' hg hrest

omit [Code C P] in
/-- A strand's frames still agree after a release of a root they do not read:
the running frame, but at the places the strand still owes. -/
theorem stackAgrees_release {R : SeqRun C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} (stays : FrozenStays R m m' frames) {holes releasing releasing' : List Place}
    (hun : ∀ g ∈ frames, FrameUnread R m d g) (hdest : ∀ g ∈ frames, ∀ q ∈ g.dests, q.root ≠ d)
    (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ f callers, frames = f :: callers → ∀ n, Root.binding f.act n = d →
      (m'.store.root? d).isSome = true → ∃ q ∈ releasing', q.root = d)
    (hoff : ∀ g ∈ frames.drop 1, ∀ n, Root.binding g.act n ≠ d)
    (hs : (R.valuedAt m).StackAgrees m holes releasing frames) :
    (R.valuedAt m).StackAgrees m' holes releasing' frames := by
  cases frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f rest =>
    simp only [SeqRun.StackAgrees] at hs ⊢
    obtain ⟨hf, hrest⟩ := hs
    refine ⟨frameAgreesAt_release h hnr stays hev List.mem_cons_self (hun f List.mem_cons_self) hholes hrel
      (hpart f rest rfl) hf, ?_⟩
    exact suspendedAgree_release h hnr stays hev (fun g hg => (hun g hg).1) hdest rest holes f
      (fun g hg => List.mem_cons_of_mem _ hg) (fun g hg => List.mem_cons_of_mem _ hg) (fun g hg => hun g (List.mem_cons_of_mem _ hg)) hoff hholes List.mem_cons_self hrest

end Stacks

/-! ## The machine after a step -/

section Step
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- No frame of any strand of `m` reads the root `d`: every frame's references
and live bindings avoid it (`FrameUnread`), no place a frame saves for its
return, nor one the host's outcome goes to, is under it, and no frame but the running frame of strand `s` has a
binding at it. -/
structure RootUnheld (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (d : Root) : Prop where
  unread : ∀ t st, m.strand? t = some st → ∀ g ∈ st.frames, FrameUnread R m d g
  dests : ∀ t st, m.strand? t = some st → ∀ g ∈ st.frames, ∀ q ∈ g.dests, q.root ≠ d
  awaits : ∀ t st, m.strand? t = some st → ∀ q ∈ st.awaited, q.root ≠ d
  off : ∀ t st, m.strand? t = some st →
    ∀ g ∈ (if t = s then st.frames.drop 1 else st.frames), ∀ n, Root.binding g.act n ≠ d

/-- The machine after a step that replaces strand `s` by `X`: a strand is
the same as before, but `s` is `X`. -/
theorem strand?_replace {m m1 : Machine P} {s : StrandId} {X : Strand P} {e : List Effect}
    (hX : X.id = s) (hs : m1.strands = m.strands) {t : StrandId} {st' : Strand P}
    (h : (commit (m1.setStrand X) e).strand? t = some st') :
    ∃ a, m.strand? t = some a ∧ st' = if t = s then X else a := by
  rw [ScopeExit.strand?_commit_set, hX] at h
  have hm : m1.strand? t = m.strand? t := by
    unfold Machine.strand?
    rw [hs]
  rw [hm] at h
  cases ha : m.strand? t with
  | none => simp [ha] at h
  | some a =>
    simp only [ha, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h.symm⟩

omit [Code C P] in
/-- Every strand's frames agree after a step that consumes a root `d` that no
frame reads, and replaces the acting strand's pending releases by the ones it
still owes. -/
theorem allAgree_of_step {R : SeqRun C P Ty} {m m' : Machine P} {d : Root} {s : StrandId}
    {st X : Strand P}
    (hall : (R.valuedAt m).AllAgree m) (hst : m.strand? s = some st)
    (hstr : ∀ t st', m'.strand? t = some st' → ∃ a, m.strand? t = some a ∧ st' = if t = s then X else a)
    (hXf : X.frames = st.frames) (hXm : X.mode = st.mode) (hrec : m'.record = m.record) (hend : m'.ended = m.ended)
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    (hrel : ∀ q ∈ pendingPlaces st.pending, q.root = d ∨ ∃ q' ∈ pendingPlaces X.pending, q'.root = q.root)
    (hpart : ∀ f callers, st.frames = f :: callers → ∀ n, Root.binding f.act n = d →
      (m'.store.root? d).isSome = true → ∃ q ∈ pendingPlaces X.pending, q.root = d)
    (hu : RootUnheld R m s d) (stays : ∀ t y, m.strand? t = some y → FrozenStays R m m' y.frames) :
    (R.valuedAt m).AllAgree m' := by
  obtain ⟨hrecm, hall'⟩ := hall
  refine ⟨hrec.trans hrecm, fun hne t st' hst' => ?_⟩
  have hnem : m.ended = none := by rw [← hend]; exact hne
  obtain ⟨a, hma, hst''⟩ := hstr t st' hst'
  by_cases hts : t = s
  · rw [ite_eq_left hts] at hst''
    subst hst''
    have hag := hall' hnem s st hst
    rw [hXf, Strand.awaited_mode hXm]
    refine stackAgrees_release h hnr hev (stays s st hst) (hu.unread s st hst) (hu.dests s st hst) (hu.awaits s st hst) hrel hpart ?_ hag
    have := hu.off s st hst
    rwa [ite_eq_left rfl] at this
  · rw [ite_eq_right hts] at hst''
    subst hst''
    have hag := hall' hnem t st' hma
    have hoff := hu.off t st' hma
    rw [ite_eq_right hts] at hoff
    refine stackAgrees_release h hnr hev (stays t st' hma) (hu.unread t st' hma) (hu.dests t st' hma) (hu.awaits t st' hma)
      (fun q hq => Or.inr ⟨q, hq, rfl⟩) ?_ (fun g hg n => hoff g (List.mem_of_mem_drop hg) n) hag
    intro f callers hfr n hn _
    exact absurd hn (hoff f (by rw [hfr]; exact List.mem_cons_self) n)

end Step


/-! ## The object whose life ends -/

/-- An end of life leaves its object live no longer. -/
theorem endOfLife_dead {P : Type} {m u : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endOfLife m s o recv = .ok (u, pend)) :
    ∃ ob, u.obj? o = some ob ∧ ob.live = false := by
  simp only [endOfLife] at h
  split at h
  · cases h
  rename_i ob look
  have dead : ∀ (ks : List EvKind) (t : Store),
      ({ (m.setObj o { ob with live := false }).emit s ks with store := t } : Machine P).obj? o =
        some { ob with live := false } := by
    intro ks t
    show ((m.setObj o { ob with live := false }).emit s ks).obj? o = _
    rw [HeldLive.obj?_emit, HeldLive.obj?_setObj_self, look]
    rfl
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, dead _ _, rfl⟩)
    | (cases h; rw [HeldLive.obj?_emit]; exact ⟨_, dead _ _, rfl⟩)

/-- No strand holds, or has begun on, an object whose life ends in a step to a
machine whose statements hold live objects: the step leaves what each strand
holds and has begun, and its object is dead after it [SHARE-3, EXEC-2]. -/
theorem life_untouched {P : Type} {m u n : Machine P} {st' y : Strand P} {s : StrandId} {o : ObjId}
    {recv : Option Place} {pend : List Pending} (later : n.statementsLive)
    (h : endOfLife m s o recv = .ok (u, pend)) (objects : n.objects = u.objects)
    (strands : n.strands = Strands.setL m.strands st')
    (own : y.id = st'.id → y.holding = st'.holding ∧ y.mode = st'.mode) (mem : y ∈ m.strands) :
    ¬(o ∈ y.holding ∨ y.mode.begun o = true) := by
  intro held
  obtain ⟨ob, found, dead⟩ := endOfLife_dead h
  have here : n.obj? o = some ob := by
    unfold Machine.obj? at found ⊢
    rw [objects]
    exact found
  have refute : ∀ z ∈ n.strands, (o ∈ z.holding ∨ z.mode.begun o = true) → False := by
    intro z hz has
    obtain ⟨ob', found', alive⟩ := later z hz o has
    rw [here] at found'
    obtain rfl := Option.some.inj found'
    rw [dead] at alive
    cases alive
  by_cases same : y.id = st'.id
  · refine refute st' ?_ (by rw [← (own same).1, ← (own same).2]; exact held)
    rw [strands]
    exact List.mem_map.mpr ⟨y, mem, by simp [same]⟩
  · refine refute y ?_ held
    rw [strands]
    exact List.mem_map.mpr ⟨y, mem, by simp [same]⟩

/-- `life_untouched` of what a strand holds. -/
theorem life_unheld {P : Type} {m u n : Machine P} {st' y : Strand P} {s : StrandId} {o : ObjId}
    {recv : Option Place} {pend : List Pending} (later : n.statementsLive)
    (h : endOfLife m s o recv = .ok (u, pend)) (objects : n.objects = u.objects)
    (strands : n.strands = Strands.setL m.strands st')
    (own : y.id = st'.id → y.holding = st'.holding ∧ y.mode = st'.mode) (mem : y ∈ m.strands) :
    o ∉ y.holding :=
  fun held => life_untouched later h objects strands own mem (.inl held)

/-! ## The steps a strand owes -/

section Owed
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem stepBy_commit {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (h : stepBy c env m s = some m') :
    ∃ n e, stepStrand c env m s = .next n e ∧ m' = commit n e := by
  unfold stepBy at h
  cases hs : stepStrand c env m s with
  | next n e =>
    simp only [hs] at h
    split at h
    · exact ⟨n, e, rfl, (Option.some.inj h).symm⟩
    · cases h
  | stop x => simp [hs] at h
  | completed => simp [hs] at h
  | absent => simp [hs] at h

/-- A step that releases a place its strand owes: the release, and the strand
after it, owing the end of life of the objects whose last handle it ended and
what it owed after the release. -/
theorem release_step_shape {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hstep : stepBy c env m s = some m') (hst : m.strand? s = some st)
    (hp : st.pending = Pending.release p walk :: tail) :
    ∃ (m1 : Machine P) (pend : List Pending) (e : List Effect), release walk m s p = .ok (m1, pend) ∧
      m' = commit (m1.setStrand { st with steps := st.steps + 1, pending := pend ++ tail }) e := by
  obtain ⟨n, e, hs, hm'⟩ := stepBy_commit hstep
  obtain ⟨hend, ⟨st0, hst0, hc⟩, hx⟩ := stepStrand_next_shape hs
  have e0 : st0 = st := Option.some.inj (hst0.symm.trans hst)
  subst e0
  have hid : st0.id = s := strand?_id hst
  rw [stepStrand_pending hend hst hc hx hp] at hs
  cases hr : release walk m st0.id p with
  | error err => simp [pendingStep, hr] at hs
  | ok r =>
    obtain ⟨m1, pend⟩ := r
    simp only [pendingStep, hr] at hs
    injection hs with h1 h2
    subst h1
    subst h2
    rw [hid] at hr
    exact ⟨m1, pend, _, hr, hm'⟩

/-- The step that ends an object's life. -/
theorem endOfLife_step_shape {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {o : ObjId} {recv : Option Place} {tail : List Pending}
    (hstep : stepBy c env m s = some m') (hst : m.strand? s = some st)
    (hp : st.pending = Pending.endOfLife o recv :: tail) :
    ∃ (m1 : Machine P) (pend : List Pending), endOfLife m s o recv = .ok (m1, pend) ∧
      m' = commit (m1.setStrand { st with steps := st.steps + 1, pending := pend ++ tail }) [] := by
  obtain ⟨n, e, hs, hm'⟩ := stepBy_commit hstep
  obtain ⟨hend, ⟨st0, hst0, hc⟩, hx⟩ := stepStrand_next_shape hs
  have e0 : st0 = st := Option.some.inj (hst0.symm.trans hst)
  subst e0
  have hid : st0.id = s := strand?_id hst
  rw [stepStrand_pending hend hst hc hx hp] at hs
  cases hr : endOfLife m st0.id o recv with
  | error err => simp [pendingStep, hr] at hs
  | ok r =>
    obtain ⟨m1, pend⟩ := r
    simp only [pendingStep, hr] at hs
    injection hs with h1 h2
    subst h1
    subst h2
    rw [hid] at hr
    exact ⟨m1, pend, hr, hm'⟩

/-- Agreement under the machine's own valuation is agreement under the valuation
of the machine itself (`Realized.valuedAt`). -/
theorem allAgree_valuedAt {R : SeqRun C P Ty} {m : Machine P} (h : R.AllAgree m) :
    (R.valuedAt m).AllAgree m := by
  obtain ⟨hrec, h⟩ := h
  refine ⟨hrec, fun hne t st hst => ?_⟩
  have hag := h hne t st hst
  cases hfr : st.frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f rest =>
    rw [hfr] at hag
    simp only [SeqRun.StackAgrees] at hag ⊢
    exact ⟨(SeqRun.frameAgreesAt_valuedAt rfl rfl rfl).mpr hag.1,
      (SeqRun.suspendedAgree_valuedAt rfl rfl st.awaited f rest (fun _ _ => rfl)).mpr hag.2⟩

/-- A release keeps every strand's frames in agreement when no frame reads the
root it consumes (`RootUnheld`, `NoRef`): the acting strand's running frame is
judged without the place it released and with the releases it still owes
(`hpart`: where the release consumes a part, another release under the same
root remains). The step keeps the frozen values handles and arguments name
(`kept`). The conclusion is under the valuation of the machine before
the step; `frameAgrees_of_capturesKept` carries it to the valuation of the
machine after. -/
theorem allAgree_release {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hnr : NoRef p.root m.store) (hpart : p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root)
    (hu : RootUnheld R m s p.root)
    (kept : ∀ t y, m.strand? t = some y → ∀ g ∈ y.frames, FrozenBindings.FrozenKept m.store m'.store g.act) :
    (R.valuedAt m).AllAgree m' := by
  obtain ⟨reach, hall, hst, hstep, share, _⟩ := hfrom
  have hend : m.ended = none := by
    obtain ⟨_, _, hs, _⟩ := stepBy_commit hstep
    exact (stepStrand_next_shape hs).1
  obtain ⟨m1, pend, e, hrelease, hm'⟩ := release_step_shape hstep hst hp
  obtain ⟨store, hput, hext, hpend⟩ := release_shape hrelease
  have hR : Released p.root m.store store := Released.of_put hput
  have hrecm : m.record = true := hall.1
  obtain ⟨evs, htr, hevs⟩ := hext.trace hrecm
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s :=
    (by show st.id = s; exact strand?_id hst)
  have hstore : m'.store = store := by rw [hm']; exact hext.store
  have hplaces : pendingPlaces (pend ++ tail) = pendingPlaces tail := by
    rw [pendingPlaces_append, pendingPlaces_of_ends hpend]
    rfl
  refine allAgree_of_step (X := { st with steps := st.steps + 1, pending := pend ++ tail })
    (allAgree_valuedAt hall) hst
    (fun t st' h => strand?_replace hX hext.strands (by rw [hm'] at h; exact h)) rfl rfl
    (by rw [hm']; exact hext.record) (by rw [hm']; exact hext.ended)
    (by rw [hstore]; exact hR) hnr ⟨evs, by rw [hm']; exact htr, hevs⟩ ?_ ?_ hu fun t y hy =>
      ⟨fun _ _ _ hv ht => StackOrder.refsAt reach hv ht, kept t y hy, fun g hg => lands_release reach
        (by rw [hstore]; exact hR) hnr (SharesKept.ranges_at hend hall hy hg) (hu.unread t y hy g hg) (kept t y hy g hg)
        (share hend t y hy g hg)⟩
  · intro q hq
    rw [hp, pendingPlaces_release] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl rfl
    · refine Or.inr ⟨q, ?_, rfl⟩
      show q ∈ pendingPlaces (pend ++ tail)
      rw [hplaces]
      exact hq
  · intro f callers _ n _ hsome
    have hne : p.path ≠ [] := by
      intro hpe
      obtain ⟨v, hv, h0, _⟩ := put_shape hput
      rw [hstore, hv, Store.root?_setRoot_self, h0 hpe] at hsome
      simp at hsome
    obtain ⟨q, hq, hqr⟩ := hpart hne
    refine ⟨q, ?_, hqr⟩
    show q ∈ pendingPlaces (pend ++ tail)
    rw [hplaces]
    exact hq

omit [DecidableEq Ty] in
theorem ownersLive_mono {s : Store} {b : Body Ty} {act : ActId} {holes releasing releasing' : List Place}
    {a : AState Ty} (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hf : ownersLive s b act holes releasing a = true) : ownersLive s b act holes releasing' a = true := by
  unfold ownersLive at hf ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hf ⊢
  obtain ⟨hr1, hr2⟩ := hf
  refine ⟨fun q hq => ?_, hr2⟩
  have hfq := hr1 q hq
  cases q with
  | binding a' x =>
    cases hv : s.root? (.binding a' x) with
    | none => simp
    | some hld =>
      simp only [hv] at hfq
      dsimp only at hfq ⊢
      refine or_last hfq (fun he => ?_)
      obtain ⟨q0, hq0, e0⟩ := List.any_eq_true.mp he
      exact List.any_eq_true.mpr ⟨q0, hsub q0 hq0, e0⟩
  | state _ => simp
  | constant _ => simp
  | frozen _ => simp
  | word _ => simp

/-- A frame reads the trace for the validity of its references alone: it keeps
agreeing when the store is as it was, each of them stays valid, and more is
owed. -/
theorem frameAgrees_kept {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace trace' : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing releasing' : List Place}
    {a : AState Ty} {waiting : List (String × Place)}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (valid : ∀ h ∈ a.holders, h.invalid = none → ∀ held ts, s.root? (.binding act h.name) = some held →
      held.targets = some ts → refValid trace (.binding act h.name) = true →
        refValid trace' (.binding act h.name) = true)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s trace' rt b act holes releasing' a waiting = true := by
  unfold frameAgrees at hag ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag ⊢
  obtain ⟨⟨⟨hA, hB⟩, hX⟩, hF⟩ := hag
  refine ⟨⟨⟨hA, ownersLive_mono hsub hB⟩, hX⟩, fun g hg => ?_⟩
  cases hv : g.invalid with
  | some x => exact Or.inl (by simp)
  | none =>
    rcases hF g hg with hinv | hm
    · simp [hv] at hinv
    · right
      cases hr : s.root? (.binding act g.name) with
      | none => simp [hr] at hm
      | some held =>
        cases ht : held.targets with
        | none => simp [hr, ht] at hm
        | some ts =>
          simp only [hr, ht, Bool.and_eq_true, List.all_eq_true] at hm ⊢
          obtain ⟨⟨⟨hl, hp⟩, hrv⟩, hfit⟩ := hm
          exact ⟨⟨⟨hl, hp⟩, valid g hg hv held ts hr ht hrv⟩, hfit⟩

/-- The same where every valid reference stays valid. -/
theorem frameAgrees_valid {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace trace' : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing releasing' : List Place}
    {a : AState Ty} {waiting : List (String × Place)}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (valid : ∀ r, refValid trace r = true → refValid trace' r = true)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s trace' rt b act holes releasing' a waiting = true :=
  frameAgrees_kept hsub (fun _ _ _ _ _ _ _ => valid _) hag

theorem valid_inert {trace trace' : History}
    (hev : ∃ evs : List Event, trace' = trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind) (r : Root)
    (hrv : refValid trace r = true) : refValid trace' r = true := by
  obtain ⟨evs, rfl, hevs⟩ := hev
  obtain ⟨i, ts0, base0, hlb⟩ := lastBind_of_valid hrv
  exact refValid_extend_inert evs hevs trace i ts0 base0 hlb hrv

/-- A frame keeps agreeing when the store is as it was, the trace gains events
that end no reference, and more is owed. -/
theorem frameAgrees_inert {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace trace' : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing releasing' : List Place}
    {a : AState Ty} {waiting : List (String × Place)}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hev : ∃ evs : List Event, trace' = trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s trace' rt b act holes releasing' a waiting = true :=
  frameAgrees_valid hsub (valid_inert hev) hag

omit [Code C P] in
theorem frameAgreesAt_inert {R : SeqRun C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    {frames : List (Frame P)} {f : Frame P} {holes releasing releasing' : List Place}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hag : (R.valuedAt m).FrameAgreesAt m frames f holes releasing) :
    (R.valuedAt m).FrameAgreesAt m' frames f holes releasing' := by
  obtain ⟨fn, j, b, a, hn, hb, ha, hag⟩ := hag
  refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
  have hrt : (R.valuedAt m).rootTy frames m'.store = (R.valuedAt m).rootTy frames m.store := by rw [hs]
  rw [hrt, hs]
  exact frameAgrees_inert hsub hev hag

omit [Code C P] in
/-- The frames that wait keep agreeing when the store is as it was and each
reference the analysis holds valid in one of them stays valid. -/
theorem suspendedAgree_kept {R : SeqRun C P Ty} {m x y : Machine P} (hs : y.store = x.store)
    {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P),
      (∀ g ∈ callers, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
        R.stateAt fn j = some a → ∀ h ∈ a.holders, h.invalid = none →
          ∀ held ts, x.store.root? (.binding g.act h.name) = some held → held.targets = some ts →
            refValid x.trace (.binding g.act h.name) = true → refValid y.trace (.binding g.act h.name) = true) →
      (R.valuedAt m).SuspendedAgree x frames holes above callers →
      (R.valuedAt m).SuspendedAgree y frames holes above callers := by
  intro callers
  induction callers with
  | nil => intro _ _ _ _; simp [SeqRun.SuspendedAgree]
  | cons g rest ih =>
    intro holes above valid hsa
    simp only [SeqRun.SuspendedAgree] at hsa ⊢
    obtain ⟨⟨fn, j, b, a, hn, hb, ha, hf⟩, hw, hp, hrest⟩ := hsa
    refine ⟨⟨fn, j, b, a, hn, hb, ha, ?_⟩, ?_, ?_,
      ih (holes ++ above.dests) g (fun g' hg' => valid g' (List.mem_cons_of_mem _ hg')) hrest⟩
    · rw [hs]
      exact frameAgrees_kept (fun _ hq => hq) (valid g List.mem_cons_self fn j b a hn hb ha) hf
    · unfold SeqRun.WaitsHeldAt at hw ⊢
      rw [hs]
      exact hw
    · unfold SeqRun.PendingHeld at hp ⊢
      rw [hs]
      exact hp

omit [Code C P] in
/-- The same where every valid reference stays valid. -/
theorem suspendedAgree_valid {R : SeqRun C P Ty} {m x y : Machine P} (hs : y.store = x.store)
    (valid : ∀ r, refValid x.trace r = true → refValid y.trace r = true) {frames : List (Frame P)}
    (callers : List (Frame P)) (holes : List Place) (above : Frame P) :
    (R.valuedAt m).SuspendedAgree x frames holes above callers →
      (R.valuedAt m).SuspendedAgree y frames holes above callers :=
  suspendedAgree_kept hs callers holes above fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => valid _

omit [Code C P] in
theorem suspendedAgree_inert {R : SeqRun C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    {frames : List (Frame P)} (callers : List (Frame P)) (holes : List Place) (above : Frame P)
    (hsa : (R.valuedAt m).SuspendedAgree m frames holes above callers) :
    (R.valuedAt m).SuspendedAgree m' frames holes above callers :=
  suspendedAgree_valid hs (valid_inert hev) callers holes above hsa

omit [Code C P] in
theorem stackAgrees_inert {R : SeqRun C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    {frames : List (Frame P)} {holes releasing releasing' : List Place} (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hag : (R.valuedAt m).StackAgrees m holes releasing frames) :
    (R.valuedAt m).StackAgrees m' holes releasing' frames := by
  cases frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f rest =>
    simp only [SeqRun.StackAgrees] at hag ⊢
    exact ⟨frameAgreesAt_inert hs hev hsub hag.1, suspendedAgree_inert hs hev rest holes f hag.2⟩

/-- The end of an object's life, with no receiver, keeps every strand's
frames in agreement: it changes no store, and what its strand owes grows by
the release of the object's root. -/
theorem allAgree_endOfLife {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {o : ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.endOfLife o none :: tail) :
    (R.valuedAt m).AllAgree m' := by
  obtain ⟨_, hall, hst, hstep, _⟩ := hfrom
  obtain ⟨m1, pend, hlife, hm'⟩ := endOfLife_step_shape hstep hst hp
  obtain ⟨hext, root, walk, hpend⟩ := endOfLife_shape hlife
  have hall := allAgree_valuedAt hall
  obtain ⟨hrecm, hall'⟩ := hall
  obtain ⟨evs, htr, hevs⟩ := hext.trace hrecm
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s :=
    (by show st.id = s; exact strand?_id hst)
  have hstore : m'.store = m.store := by rw [hm']; exact hext.store
  have hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind :=
    ⟨evs, by rw [hm']; exact htr, hevs⟩
  have hrec' : m'.record = m.record := by rw [hm']; exact hext.record
  have hend' : m'.ended = m.ended := by rw [hm']; exact hext.ended
  refine ⟨hrec'.trans hrecm, fun hne t st' hst' => ?_⟩
  have hnem : m.ended = none := by rw [← hend']; exact hne
  obtain ⟨a, hma, hst''⟩ := strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
  by_cases hts : t = s
  · rw [ite_eq_left hts] at hst''
    subst hst''
    refine stackAgrees_inert hstore hev ?_ (hall' hnem s st hst)
    intro q hq
    rw [hp, pendingPlaces_endOfLife] at hq
    show q ∈ pendingPlaces (pend ++ tail)
    rw [hpend, pendingPlaces_append]
    exact List.mem_append.mpr (Or.inr hq)
  · rw [ite_eq_right hts] at hst''
    subst hst''
    exact stackAgrees_inert hstore hev (fun q hq => hq) (hall' hnem t st' hma)

end Owed


/-! ## What the origins of references say no frame reads -/

section Origins
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem heldAvoids_of_rootsOf {d : Root} {held : Held} {Q : Root → Prop} (hQ : ∀ r, Q r → r ≠ d)
    (h : ∀ ts, held.targets = some ts → ExitFacts.rootsOf ts held.support Q) : HeldAvoids d held := by
  cases held with
  | owned v => exact trivial
  | ref p ks =>
    exact ⟨hQ _ ((h [p] rfl).1 p (List.mem_singleton_self p)), fun q hq => hQ _ ((h [p] rfl).2 q
      (by simpa [Held.support, RefSupport.places, Held.base, Held.selectors] using hq))⟩
  | range b es ks =>
    exact ⟨⟨hQ _ ((h es rfl).2 b (by simp [Held.support, RefSupport.places, Held.base])),
      fun q hq => hQ _ ((h es rfl).1 q hq)⟩,
      fun q hq => hQ _ ((h es rfl).2 q (by simp [Held.support, RefSupport.places, Held.base, Held.selectors, hq]))⟩

/-- The entry copies of the reference parameters a frame's row reaches select
nothing under `d`. -/
def ParamAvoid (d : Root) (s : Store) (act : ActId) (b : Body Ty) : Prop :=
  ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x)

omit [DecidableEq Ty] in
theorem paramAvoid_of_parameterRoots {ord : ActOrder} {d : Root} {s : Store} {act : ActId} {b : Body Ty}
    (hpar : ExitFacts.parameterRoots ord s act b)
    (hP : ∀ r, (ExitFacts.accessible ord act r ∧ ∀ y, r ≠ Root.binding act y) → r ≠ d) :
    ParamAvoid d s act b := by
  intro x t hx _ held hheld
  exact heldAvoids_of_rootsOf hP (fun ts hts => hpar x t hx held ts hheld hts)

omit [DecidableEq Ty] in
theorem paramAvoid_of_states {d : Root} {s : Store} {act : ActId} {b : Body Ty} {a : AState Ty}
    {objects : List ObjId} (hf : ExitFacts.frameStatesHeld s objects act b a)
    (hQ : ∀ r, ExitFacts.stateHeld objects r → r ≠ d) : ParamAvoid d s act b := by
  obtain ⟨_, hpar⟩ := hf
  intro x t hx hr held hheld
  exact heldAvoids_of_rootsOf hQ (fun ts hts => hpar x t hx hr held ts hheld hts)

omit [DecidableEq Ty] in
theorem holdersHeld_of_states {s : Store} {act : ActId} {b : Body Ty} {a : AState Ty}
    {objects : List ObjId} (hf : ExitFacts.frameStatesHeld s objects act b a) :
    ∀ h ∈ a.holders, h.invalid = none → ExitFacts.selectionHeld s objects act h.name := by
  obtain ⟨hh, _⟩ := hf
  exact hh

omit [Code C P] in
/-- A frame reads nothing of `d`, from the facts of its entry copies, its
holders and its live bindings, and the records of its holders. -/
theorem frameUnread_of_origins {R : SeqRun C P Ty} {m : Machine P} {d : Root} {g : Frame P}
    (hentN : ∀ y, Root.binding g.act (entryName y) ≠ d)
    (hlive : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ∀ x ∈ a.live, Root.binding g.act x ≠ d)
    (hpar : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ParamAvoid d m.store g.act b)
    (hhold : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ∀ h ∈ a.holders, h.invalid = none → NamedAvoids d m.store g.act h.name)
    (hrecs : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible R.order g.act)) :
    FrameUnread R m d g := by
  refine ⟨hentN, fun fn j b a hn hb ha => ⟨hlive fn j b a hn hb ha, hpar fn j b a hn hb ha,
    hhold fn j b a hn hb ha, ?_⟩⟩
  intro h hh hv held ts hheld hts i ts0 base0 hlb
  obtain ⟨_, hr2⟩ := hrecs fn j b a hn hb ha h hh hv
  obtain ⟨⟨i0, _, hlb0, _⟩, _⟩ := hr2 held ts hheld hts
  rw [hlb0] at hlb
  simp only [Option.some.injEq, Prod.mk.injEq] at hlb
  obtain ⟨-, rfl, rfl⟩ := hlb
  exact heldAvoids_roots (hhold fn j b a hn hb ha h hh hv held hheld) hts

omit [Code C P] in
/-- A frame that cannot reach `d` and has no binding at it reads nothing of
it, by the origins of its references (`ExitStackOrigins`). -/
theorem frameUnread_of_inaccessible {R : SeqRun C P Ty} {m : Machine P} {d : Root} {g : Frame P}
    (hacc : ¬ ExitFacts.accessible R.order g.act d) (hoff : ∀ n, Root.binding g.act n ≠ d)
    (horig : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots R.order m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible R.order g.act)) :
    FrameUnread R m d g :=
  frameUnread_of_origins (fun _y => hoff _)
    (fun _ _ _ _ _ _ _ x _ => hoff x)
    (fun fn j b a hn hb ha => paramAvoid_of_parameterRoots (horig fn j b a hn hb ha).1
      (fun _r hr h => hacc (h ▸ hr.1)))
    (fun fn j b a hn hb ha h hh hv held hheld =>
      heldAvoids_of_rootsOf (Q := ExitFacts.accessible R.order g.act) (fun _r hr h' => hacc (h' ▸ hr))
        (fun ts hts => (((horig fn j b a hn hb ha).2 h hh hv).2 held ts hheld hts).2))
    (fun fn j b a hn hb ha => (horig fn j b a hn hb ha).2)

omit [Code C P] in
/-- The running frame reads nothing of the binding a release of one of its
own bindings consumes (`ExitFacts.bindingRelease`). -/
theorem frameUnread_running_binding {R : SeqRun C P Ty} {m : Machine P} {f : Frame P} {x : String}
    (hne1 : ∀ y, x ≠ entryName y)
    (hat : ExitFacts.atFrame R f fun _ a => x ∉ a.live ∧ ∀ h ∈ a.holders, h.invalid = none →
      h.name ≠ x ∧ ∀ held ts, m.store.root? (.binding f.act h.name) = some held → held.targets = some ts →
        ExitFacts.rootsOf ts held.support (· ≠ Root.binding f.act x))
    (horig : ExitFacts.atFrame R f fun b a =>
      ExitFacts.parameterRoots R.order m.store f.act b ∧
        ExitFacts.records m.store m.trace f.act a (ExitFacts.accessible R.order f.act)) :
    FrameUnread R m (.binding f.act x) f :=
  frameUnread_of_origins (fun y h => hne1 y (Root.binding.inj h).2.symm)
    (fun fn j b a hn hb ha _y hy h =>
      (hat fn j b a hn hb ha).1 ((Root.binding.inj h).2 ▸ hy))
    (fun fn j b a hn hb ha => paramAvoid_of_parameterRoots (horig fn j b a hn hb ha).1
      (fun _r hr h => hr.2 x h))
    (fun fn j b a hn hb ha h hh hv held hheld =>
      heldAvoids_of_rootsOf (Q := (· ≠ Root.binding f.act x)) (fun _ h => h)
        (fun ts hts => ((hat fn j b a hn hb ha).2 h hh hv).2 held ts hheld hts))
    (fun fn j b a hn hb ha => (horig fn j b a hn hb ha).2)

end Origins


section Unheld
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- No frame reads a binding of an activation of the strand that its frames
below the first lie strictly below, where the first frame reads nothing of it
and saves no destination there: a caller's activation and another strand's reach
none of its bindings. -/
theorem rootUnheld_first {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {a : ActId} {x : String}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) (howes : st.pending ≠ []) (hfr : st.frames = f :: callers)
    (hid : R.order.home a.1 = s) (hcallers : ∀ g ∈ callers, R.order.rank g.act < R.order.rank a)
    (hfirst : FrameUnread R m (.binding a x) f) (hdests : ∀ q ∈ f.dests, q.root ≠ .binding a x) :
    RootUnheld R m s (.binding a x) := by
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hst
  have hsame : ∀ t st', m.strand? t = some st' → t = s → st' = st := by
    intro t st' hst' hts
    rw [hts] at hst'
    exact Option.some.inj (hst'.symm.trans hst)
  have apart : ∀ t st', m.strand? t = some st' → ∀ g ∈ (if t = s then st'.frames.drop 1 else st'.frames),
      ¬ ExitFacts.accessible R.order g.act (.binding a x) ∧ ∀ n, Root.binding g.act n ≠ .binding a x := by
    intro t st' hst' g hg
    by_cases hts : t = s
    · rw [ite_eq_left hts, hsame t st' hst' hts, hfr] at hg
      have hlt := hcallers g hg
      refine ⟨?_, ?_⟩
      · intro hacc
        exact Nat.not_le_of_lt hlt hacc.le
      · intro n h
        have := (Root.binding.inj h).1
        rw [this] at hlt
        exact Nat.lt_irrefl _ hlt
    · rw [ite_eq_right hts] at hg
      have hmem' : st' ∈ m.strands := List.mem_of_find?_eq_some hst'
      have hid' : st'.id = t := strand?_id hst'
      have hgid := ExitHistory.frame_ids hreach hend hmem' g hg
      refine ⟨?_, ?_⟩
      · intro hacc
        obtain ⟨h1, _⟩ := hacc
        exact hts (hid'.symm.trans (hgid.symm.trans (h1.symm.trans hid)))
      · intro n h
        have := (Root.binding.inj h).1
        exact hts (hid'.symm.trans (hgid.symm.trans ((congrArg (fun a : ActId => R.order.home a.1) this).trans hid)))
  have hmemIf : ∀ (t : StrandId) (st' : Strand P) (g : Frame P),
      g ∈ (if t = s then st'.frames.drop 1 else st'.frames) → g ∈ st'.frames := by
    intro t st' g hg
    by_cases hts : t = s
    · rw [ite_eq_left hts] at hg
      exact List.mem_of_mem_drop hg
    · rw [ite_eq_right hts] at hg
      exact hg
  have unreadApart : ∀ t st', m.strand? t = some st' →
      ∀ g ∈ (if t = s then st'.frames.drop 1 else st'.frames), FrameUnread R m (.binding a x) g := by
    intro t st' hst' g hg
    obtain ⟨hacc, hoff⟩ := apart t st' hst' g hg
    exact frameUnread_of_inaccessible hacc hoff
      ((hO C P Ty R m t st' hreach hend hst').2.2 g (hmemIf t st' g hg))
  refine ⟨?_, ?_, ?_, fun t st' hst' g hg n => (apart t st' hst' g hg).2 n⟩
  · intro t st' hst' g hg
    by_cases hts : t = s
    · have e := hsame t st' hst' hts
      rw [e, hfr] at hg
      rcases List.mem_cons.mp hg with hgf | hgc
      · rw [hgf]
        exact hfirst
      · exact unreadApart t st' hst' g (by rw [ite_eq_left hts, e, hfr]; exact hgc)
    · exact unreadApart t st' hst' g (by rw [ite_eq_right hts]; exact hg)
  · intro t st' hst' g hg q hq hqd
    have hmem' : st' ∈ m.strands := List.mem_of_find?_eq_some hst'
    obtain ⟨hacc, _⟩ := StackOrder.destsBelow hreach hmem' g hg q hq
    by_cases hts : t = s
    · have e := hsame t st' hst' hts
      rw [e, hfr] at hg
      rcases List.mem_cons.mp hg with hgf | hgc
      · rw [hgf] at hq
        exact hdests q hq hqd
      · exact (apart t st' hst' g (by rw [ite_eq_left hts, e, hfr]; exact hgc)).1 (hqd ▸ hacc)
    · have hg' : g ∈ (if t = s then st'.frames.drop 1 else st'.frames) := by rw [ite_eq_right hts]; exact hg
      exact (apart t st' hst' g hg').1 (hqd ▸ hacc)
  · intro t st' hst' q hq hqd
    have hmem' : st' ∈ m.strands := List.mem_of_find?_eq_some hst'
    obtain ⟨g, hg, hacc⟩ := StackOrder.awaitsReach hreach hmem' q hq
    have hts : t ≠ s := by
      intro hts
      rw [hsame t st' hst' hts, Strand.awaited_owing hreach.1 hreach.2.2.1 hmem howes] at hq
      cases hq
    exact (apart t st' hst' g (by rw [ite_eq_right hts]; exact hg)).1 (hqd ▸ hacc)

/-- No frame reads the binding that a release of a binding of the running
frame consumes (`bindingRelease`): the running frame by the release's own
facts, every other frame because its activation is another activation of
its strand and cannot reach this strand's bindings. -/
theorem rootUnheld_binding {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {p : Place} {tail : List Pending}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) (howes : st.pending ≠ []) (hfr : st.frames = f :: callers)
    (hbr : ExitFacts.bindingRelease R m.store f p tail) : RootUnheld R m s p.root := by
  obtain ⟨x, hx, hne1, _, hat⟩ := hbr
  rw [hx] at hat ⊢
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hst
  have hf : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have horder := StackOrder.activationOrder hreach hmem
  rw [hfr] at horder
  refine rootUnheld_first hO hreach hend hst howes hfr
    ((ExitHistory.frame_ids hreach hend hmem f hf).trans (strand?_id hst))
    (fun g hg => ((List.pairwise_cons.mp horder).1 g hg).2)
    (frameUnread_running_binding hne1 hat ((hO C P Ty R m s st hreach hend hst).2.2 f hf))
    fun q hq hqd => Nat.lt_irrefl _ ((StackOrder.destsBelow hreach hmem f hf q hq).2 f.act x hqd)

/-- No frame reads a binding of an activation a self-tail transfer replaced:
the strand's first frame, which replaced it, selects only what lies below it
and returns there, and it lies above every other frame's [FN-10]. -/
theorem rootUnheld_replaced {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {a : ActId} {x : String}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) (howes : st.pending ≠ []) (hrep : ExitFacts.replaced R.order st.frames a)
    (hid : R.order.home a.1 = s) (howed : Pending.drop a ∈ st.pending) (hx : p.root = .binding a x) :
    RootUnheld R m s p.root := by
  rw [hx]
  have hne := hrep.ne
  obtain ⟨g, rest, hfr, _, _, above⟩ := hrep
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hst
  have hg : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have off : ∀ n, Root.binding g.act n ≠ .binding a x := fun n h => hne g hg (Root.binding.inj h).1
  have avoids : ∀ y, NamedAvoids (.binding a x) m.store g.act y := fun y held hheld =>
    heldAvoids_of_rootsOf (fun _ h eq => h.2 x eq)
      (fun _ hts => StackOrder.replacedRefs hreach hmem howed hfr hheld hts)
  refine rootUnheld_first hO hreach hend hst howes hfr hid above ?_
    fun q hq hqd => ((StackOrder.replacedOrder hreach hmem howed hfr).2 q hq).2 x hqd
  exact frameUnread_of_origins (fun _ => off _) (fun _ _ _ _ _ _ _ y _ => off y)
    (fun _ _ _ _ _ _ _ y _ _ _ => avoids (entryName y)) (fun _ _ _ _ _ _ _ h _ _ => avoids h.name)
    fun fn j b st0 hn hb ha => ((hO C P Ty R m s st hreach hend hst).2.2 g hg fn j b st0 hn hb ha).2

/-- No frame reads a root no activation reaches and no binding is: the
frozen value or the word of an object. -/
theorem rootUnheld_inaccessible {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {d : Root}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hacc : ∀ a, ¬ ExitFacts.accessible R.order a d) (hnb : ∀ a n, Root.binding a n ≠ d) :
    RootUnheld R m s d where
  unread t st' hst' g hg :=
    frameUnread_of_inaccessible (hacc _) (fun n => hnb _ n)
      ((hO C P Ty R m t st' hreach hend hst').2.2 g hg)
  dests _t _st' hst' g hg q hq hqd :=
    hacc g.act
      (hqd ▸ (StackOrder.destsBelow hreach (List.mem_of_find?_eq_some hst') g hg q hq).1)
  awaits _t _st' hst' q hq hqd :=
    have ⟨g, _, reaches⟩ := StackOrder.awaitsReach hreach (List.mem_of_find?_eq_some hst') q hq
    hacc g.act (hqd ▸ reaches)
  off _t _st' _hst' g _ n := hnb g.act n

/-- No frame reads the state of an object no strand holds: the references a
frame holds select only states its strand holds (`StateRootsHeld`). -/
theorem rootUnheld_state {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {o : ObjId}
    (hO : ExitStackOrigins) (hS : StateRootsHeld) (hA : AwaitedStatesHeld) (hreach : R.Reached m)
    (hend : m.ended = none) (hnh : ∀ t st', m.strand? t = some st' → o ∉ st'.holding) :
    RootUnheld R m s (.state o) where
  unread t st' hst' g hg := by
    have hSg := hS C P Ty R m t st' hreach hend hst' g hg
    have horig := (hO C P Ty R m t st' hreach hend hst').2.2 g hg
    have hQ : ∀ r, ExitFacts.stateHeld st'.holding r → r ≠ .state o :=
      fun r hr h => hnh t st' hst' (by rw [h] at hr; exact hr)
    refine frameUnread_of_origins (fun y h => nomatch h)
      (fun _ _ _ _ _ _ _ x _ h => nomatch h)
      (fun fn j b a hn hb ha => paramAvoid_of_states (hSg.2 fn j b a hn hb ha) hQ) ?_
      (fun fn j b a hn hb ha => (horig fn j b a hn hb ha).2)
    intro fn j b a hn hb ha h hh hv held hheld
    exact heldAvoids_of_rootsOf hQ
      (fun ts hts => holdersHeld_of_states (hSg.2 fn j b a hn hb ha) h hh hv held ts hheld hts)
  dests t st' hst' g hg q hq hqd := by
    have := (hS C P Ty R m t st' hreach hend hst' g hg).1 q hq
    rw [hqd] at this
    exact hnh t st' hst' this
  awaits t st' hst' q hq hqd := by
    have := hA C P Ty R m t st' hreach hend hst' q hq
    rw [hqd] at this
    exact hnh t st' hst' this
  off t st' hst' g _ n h := nomatch h

end Unheld

end ConsumeKeeps

/-- A step that releases a place in no frozen value keeps every frozen value. -/
theorem ConsumeKeeps.frozen_kept_release {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {p : Place} {walk : Owned → List ObjId} {tail : List Pending} (hstep : stepBy c env m s = some m')
    (hst : m.strand? s = some st) (hp : st.pending = Pending.release p walk :: tail)
    (nf : p.root.isFrozen = false) :
    ∀ t y, m.strand? t = some y → ∀ g ∈ y.frames, FrozenBindings.FrozenKept m.store m'.store g.act := by
  obtain ⟨m1, pend, e, hrelease, rfl⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨store, hput, hext, _⟩ := ConsumeKeeps.release_shape hrelease
  refine fun _ _ _ _ _ => .of_all fun x => ?_
  show m1.store.root? (.frozen x) = _
  rw [hext.store]
  exact (ConsumeKeeps.Released.of_put hput).root _ fun eq => by rw [← eq] at nf; cases nf

/-! ## The statements -/

/-- A release keeps every strand's frames in agreement, under the valuation of
the machine before the step, when the place it consumes holds no reference,
no frame reads its root, and where it consumes a part the strand owes another
release under the same root (`ConsumeKeeps.allAgree_release`), and the release
keeps the frozen values handles and arguments name. -/
def ConsumeKeepsFrames : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    ConsumeKeeps.NoRef p.root m.store → (p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root) →
    ConsumeKeeps.RootUnheld R m s p.root →
    (∀ t y, m.strand? t = some y → ∀ g ∈ y.frames, FrozenBindings.FrozenKept m.store m'.store g.act) →
    (R.valuedAt m).AllAgree m'

theorem consumeKeepsFrames : ConsumeKeepsFrames := by
  intro C P Ty _ _ R m m' s st p walk tail hfrom hp hnr hpart hu kept
  exact ConsumeKeeps.allAgree_release hfrom hp hnr hpart hu kept

/-- The release of a binding of the running frame, as `PendingHeadOrigin`
describes it, keeps every strand's frames in agreement, under the valuation of
the machine before the step; the place it consumes holds no reference. -/
def ReleaseOfBindingKeepsFrames : Prop :=
  ExitStackOrigins →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (f : Frame P) (callers : List (Frame P)) (p : Place) (walk : Owned → List ObjId)
    (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail → st.frames = f :: callers →
    ExitFacts.bindingRelease R m.store f p tail → ConsumeKeeps.NoRef p.root m.store →
    (R.valuedAt m).AllAgree m'

theorem releaseOfBindingKeepsFrames : ReleaseOfBindingKeepsFrames := by
  intro hO C P Ty _ _ R m m' s st f callers p walk tail hfrom hp hfr hbr hnr
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨n, e, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  obtain ⟨x, hx, h1, hpart, hat⟩ := hbr
  exact ConsumeKeeps.allAgree_release hfrom' hp hnr hpart
    (ConsumeKeeps.rootUnheld_binding hO hreach hend hst (by rw [hp]; simp) hfr ⟨x, hx, h1, hpart, hat⟩)
    (ConsumeKeeps.frozen_kept_release hstep hst hp (by rw [hx]; rfl))

end Kernel
