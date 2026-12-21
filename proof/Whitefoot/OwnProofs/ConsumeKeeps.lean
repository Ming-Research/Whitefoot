import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowCreate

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
  it (`selStep_sink`), so a walk that ends outside `d` never stood under
  `d`, and walks outside `d` read the same in both stores;
* the events a release appends to the trace (a consumption at `d`, the free
  of the allocations, the end of each handle and of a life) end no reference
  that selects nothing under `d` (`refValid_extend`).

The machine-level statements follow in the sections below.
-/

namespace Kernel
namespace ConsumeKeeps

/-! ## The store a release leaves -/

/-- A root `d` of `s` holds no reference. -/
def NoRef (d : Root) (s : Store) : Prop := ∀ v, s.root? d = some v → v.targets = none

theorem NoRef.cases {d : Root} {s : Store} (h : NoRef d s) :
    s.root? d = none ∨ ∃ o, s.root? d = some (.owned o) := by
  cases hv : s.root? d with
  | none => exact Or.inl rfl
  | some v =>
    right
    cases v with
    | owned o => exact ⟨o, rfl⟩
    | ref p =>
      have := h _ hv
      simp [Held.targets] at this
    | range b es =>
      have := h _ hv
      simp [Held.targets] at this

/-- A root's entry that holds no reference selects nothing. -/
def Plain : Option Held → Prop
  | none => True
  | some (.owned _) => True
  | _ => False

theorem NoRef.plain {d : Root} {s : Store} (h : NoRef d s) : Plain (s.root? d) := by
  rcases h.cases with e | ⟨o, e⟩ <;> rw [e] <;> trivial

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

/-- Either a root holds the same in both stores, or it holds no reference in
either. -/
theorem same_or_plain (h : Released d s s') (hnr : NoRef d s) (q : Root) :
    s'.root? q = s.root? q ∨ (Plain (s'.root? q) ∧ Plain (s.root? q)) := by
  by_cases hq : q = d
  · subst hq
    exact Or.inr ⟨h.noRef.plain, hnr.plain⟩
  · exact Or.inl (h.root q hq)

end Released

theorem mem_of_root? {s : Store} {r : Root} {v : Held} (h : s.root? r = some v) : (r, v) ∈ s.roots := by
  unfold Store.root? at h
  cases hf : s.roots.find? (·.1 == r) with
  | none => simp [hf] at h
  | some x =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hx := List.find?_some hf
    have e : x.1 = r := beq_iff_eq.mp hx
    subst h
    rw [← e]
    exact hm

theorem root?_isSome_of_mem {s : Store} {r : Root} {v : Held} (h : (r, v) ∈ s.roots) :
    (s.root? r).isSome = true := by
  unfold Store.root?
  cases hf : s.roots.find? (·.1 == r) with
  | none =>
    have := List.find?_eq_none.mp hf (r, v) h
    simp at this
  | some x => simp

/-- The roots of an activation that hold a value. -/
theorem mem_activationRoots (s : Store) (act : ActId) (r : Root) :
    r ∈ s.activationRoots act ↔ ∃ n, r = .binding act n ∧ (s.root? r).isSome = true := by
  unfold Store.activationRoots
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨r', v⟩, hm, hr⟩
    cases r' with
    | binding a n =>
      by_cases ha : a = act
      · subst ha
        simp at hr
        subst hr
        exact ⟨n, rfl, root?_isSome_of_mem hm⟩
      · simp [ha] at hr
    | state o => simp at hr
    | constant c => simp at hr
    | frozen o => simp at hr
    | word o => simp at hr
  · rintro ⟨n, rfl, hs⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨(.binding act n, v), mem_of_root? hv, ?_⟩
    simp

theorem rangeHeldOk_of_targets_none {x : Root × Held} (ht : x.2.targets = none) : rangeHeldOk x = true := by
  obtain ⟨q, v⟩ := x
  cases v with
  | owned o => rfl
  | ref p => simp [Held.targets] at ht
  | range b es => simp [Held.targets] at ht

theorem passedOutside_of_targets_none {act : ActId} {x : Root × Held} (ht : x.2.targets = none) :
    passedOutside act x = true := by
  obtain ⟨q, v⟩ := x
  cases v with
  | owned o => cases q <;> simp [passedOutside, Held.targets, Held.base]
  | ref p => simp [Held.targets] at ht
  | range b es => simp [Held.targets] at ht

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

/-! ## What a selection and a reference avoid -/

/-- A held value selects nothing under `d`. -/
def HeldAvoids (d : Root) : Held → Prop
  | .owned _ => True
  | .ref p => p.root ≠ d
  | .range b es => b.root ≠ d ∧ ∀ q ∈ es, q.root ≠ d

/-- A selection holds nothing under `d`. -/
def SelAvoids (d : Root) : Option Sel → Prop
  | some (.one q) => q.root ≠ d
  | some (.elems _ es) => ∀ q ∈ es, q.root ≠ d
  | none => True

/-- The places and the base a reference selects lie outside `d`. -/
def RootsAvoid (d : Root) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, q.root ≠ d) ∧ ∀ q, base = some q → q.root ≠ d

/-- Whatever binding `x` of activation `act` holds in `s` selects nothing under `d`. -/
def NamedAvoids (d : Root) (s : Store) (act : ActId) (x : String) : Prop :=
  ∀ held, s.root? (.binding act x) = some held → HeldAvoids d held

theorem selAvoids_sel? {d : Root} {held : Held} (h : HeldAvoids d held) : SelAvoids d held.sel? := by
  cases held with
  | owned v => exact trivial
  | ref p => exact h
  | range b es => exact h.2

theorem heldAvoids_roots {d : Root} {held : Held} {ts : List Place} (h : HeldAvoids d held)
    (ht : held.targets = some ts) : RootsAvoid d ts held.base := by
  cases held with
  | owned v => cases ht
  | ref p =>
    cases ht
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton.mp hq]
      exact h
    · cases hq
  | range b es =>
    cases ht
    exact ⟨h.2, fun q hq => by cases hq; exact h.1⟩

/-! ## Values of the right shape -/

section Fits
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

theorem holdsFitExcept_release (h : Released d s s') {tc : TypeCells Ty} {t : Ty} {q : Place}
    {holes : List Place} (hq : q.root ≠ d) :
    holdsFitExcept tc s' t q holes = holdsFitExcept tc s t q holes := by
  unfold holdsFitExcept
  rw [h.get? hq]

theorem selFitsExcept_release (h : Released d s s') {tc : TypeCells Ty} {t : Ty} {holes : List Place}
    {o : Option Sel} (ho : SelAvoids d o) :
    selFitsExcept tc s' holes t o = selFitsExcept tc s holes t o := by
  cases o with
  | none => rfl
  | some sel =>
    cases sel with
    | one q =>
      unfold selFitsExcept
      exact holdsFitExcept_release h ho
    | elems b es =>
      unfold selFitsExcept
      cases tc.rangeElem? t with
      | none => rfl
      | some e =>
        apply own_all_congr
        intro q hq
        exact holdsFitExcept_release h (ho q hq)

theorem rootSel_refParam (st : Store) (act : ActId) (x : String) :
    rootSel st act (.refParam x) = (st.root? (.binding act (entryName x))).bind Held.sel? := by
  simp only [rootSel]
  cases hr : st.root? (.binding act (entryName x)) with
  | none => rfl
  | some v => cases v <;> rfl

theorem Plain.sel? {o : Option Held} (h : Plain o) : o.bind Held.sel? = none := by
  cases o with
  | none => rfl
  | some v => cases v <;> simp_all [Plain, Held.sel?]

theorem rootSel_state_plain {st : Store} {act : ActId} {x : String}
    (h : Plain (st.root? (.binding act x))) : rootSel st act (.state x) = none := by
  simp only [rootSel]
  cases hr : st.root? (.binding act x) with
  | none => rfl
  | some v =>
    rw [hr] at h
    cases v with
    | owned o => rfl
    | ref p => exact (h : False).elim
    | range b es => exact (h : False).elim

theorem rootSel_same (h : Released d s s') (hnr : NoRef d s) (act : ActId) (x : SRoot) :
    rootSel s' act x = rootSel s act x := by
  cases x with
  | binding y => rfl
  | constant c => rfl
  | refParam y =>
    rw [rootSel_refParam, rootSel_refParam]
    rcases h.same_or_plain hnr (.binding act (entryName y)) with e | ⟨p1, p2⟩
    · rw [e]
    · rw [p1.sel?, p2.sel?]
  | state y =>
    rcases h.same_or_plain hnr (.binding act y) with e | ⟨p1, p2⟩
    · simp only [rootSel, e]
    · rw [rootSel_state_plain p1, rootSel_state_plain p2]

theorem selIn_rootSel_refParam {act : ActId} {x : String} (hn : NamedAvoids d s act (entryName x)) :
    SelAvoids d (rootSel s act (.refParam x)) := by
  rw [rootSel_refParam]
  cases hr : s.root? (.binding act (entryName x)) with
  | none => exact trivial
  | some held => exact selAvoids_sel? (hn held hr)

theorem liveFit_release (h : Released d s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} {a : AState Ty} (hlive : ∀ x ∈ a.live, Root.binding act x ≠ d) :
    liveFit tc s' b act holes a = liveFit tc s b act holes a := by
  unfold liveFit
  apply own_all_congr
  intro x hx
  cases hd : b.decl? x with
  | none => rfl
  | some dd =>
    obtain ⟨t, m⟩ := dd
    cases m with
    | own => exact holdsFitExcept_release h (hlive x hx)
    | ref => rfl

theorem entryTargetsFit_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {b : Body Ty} {act : ActId} {holes : List Place}
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x)) :
    entryTargetsFit tc s' b act holes = entryTargetsFit tc s b act holes := by
  unfold entryTargetsFit
  apply own_all_congr
  rintro ⟨x, t, m⟩ hm
  cases m with
  | own => rfl
  | ref =>
    by_cases hin : b.inRow x = true
    · have hsel := selIn_rootSel_refParam (hent x t hm hin)
      simp only [hin, rootSel_same h hnr, selFitsExcept_release h hsel]
    · have hf : b.inRow x = false := by simpa using hin
      simp [hf]

theorem temporariesFit_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {b : Body Ty} {act : ActId} {holes : List Place}
    (htmp : ∀ i, Root.binding act (tempName "arg" i) ≠ d)
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d s act (tempName "arg" i))
    (hf : temporariesFit tc s b act holes = true) : temporariesFit tc s' b act holes = true := by
  unfold temporariesFit at hf ⊢
  simp only [List.all_eq_true] at hf ⊢
  intro q hq
  obtain ⟨n, rfl, hsome⟩ := (mem_activationRoots s' act q).mp hq
  by_cases hqr : Root.binding act n = d
  · -- the root that was consumed in part: an owned value that is no argument temporary
    subst hqr
    have hsome_s : (s.root? (.binding act n)).isSome = true := h.present hsome
    have hqs : Root.binding act n ∈ s.activationRoots act :=
      (mem_activationRoots s act _).mpr ⟨n, rfl, hsome_s⟩
    have hfq := hf _ hqs
    by_cases harg : isArgName n = true
    · exfalso
      cases hfi : (List.range b.params.length).find? (fun i => tempName "arg" i == n) with
      | none =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome_s
        simp [harg, hfi, hv] at hfq
      | some i =>
        have hs := List.find?_some hfi
        have e : tempName "arg" i = n := beq_iff_eq.mp hs
        exact htmp i (by rw [e])
    · have hf' : isArgName n = false := by simpa using harg
      simp [hf']
  · have hqs : Root.binding act n ∈ s.activationRoots act :=
      (mem_activationRoots s act _).mpr ⟨n, rfl, by rw [← h.root _ hqr]; exact hsome⟩
    have hfq := hf _ hqs
    rw [h.root _ hqr]
    cases hrt : s.root? (.binding act n) with
    | none => simp
    | some held =>
      simp only [hrt] at hfq
      cases hfi : (List.range b.params.length).find? (fun i => tempName "arg" i == n) with
      | none => simpa [hfi] using hfq
      | some i =>
        have hs := List.find?_some hfi
        have e : tempName "arg" i = n := beq_iff_eq.mp hs
        simp only [hfi] at hfq ⊢
        cases held with
        | owned v =>
          cases hp : b.params[i]? with
          | none => simpa [hp] using hfq
          | some pp =>
            obtain ⟨x, t, m⟩ := pp
            cases m with
            | own =>
              simp only [hp] at hfq ⊢
              simpa [holdsFitExcept_release h (q := Place.binding act n) hqr] using hfq
            | ref => simpa [hp] using hfq
        | ref q' =>
          cases hp : b.params[i]? with
          | none => simpa [hp] using hfq
          | some pp =>
            obtain ⟨x, t, m⟩ := pp
            cases m with
            | own => simpa [hp] using hfq
            | ref =>
              have hh := htemp i x t hp
              rw [e] at hh
              have hq := hh _ hrt
              simp only [hp] at hfq ⊢
              simpa [selFitsExcept_release h (selAvoids_sel? hq)] using hfq
        | range b' es =>
          cases hp : b.params[i]? with
          | none => simpa [hp] using hfq
          | some pp =>
            obtain ⟨x, t, m⟩ := pp
            cases m with
            | own => simpa [hp] using hfq
            | ref =>
              have hh := htemp i x t hp
              rw [e] at hh
              have hq := hh _ hrt
              simp only [hp] at hfq ⊢
              simpa [selFitsExcept_release h (selAvoids_sel? hq)] using hfq

theorem fitsIn_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty} {b : Body Ty}
    {act : ActId} {holes : List Place} {a : AState Ty}
    (hlive : ∀ x ∈ a.live, Root.binding act x ≠ d)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (htmp : ∀ i, Root.binding act (tempName "arg" i) ≠ d)
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d s act (tempName "arg" i))
    (hf : fitsIn tc s b act holes a = true) : fitsIn tc s' b act holes a = true := by
  unfold fitsIn at hf ⊢
  simp only [Bool.and_eq_true] at hf ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  refine ⟨⟨?_, ?_⟩, temporariesFit_release h hnr htmp htemp h3⟩
  · rw [liveFit_release h hlive]
    exact h1
  · rw [entryTargetsFit_release h hnr hent]
    exact h2

end Fits

/-! ## Walks through a store

A walk (`concretize`) reads the store at the place it stands on and moves off
that place's root only through a reference a binding holds. A root that holds
no reference is therefore a sink: a walk that stands under it stays under it.
So a walk that ends outside `d` never stood under `d`, and in two stores that
differ only under `d` it selects the same. -/

section Walks
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

/-- The root a selection lies under. -/
def selRoot : Sel → Root
  | .one q => q.root
  | .elems b _ => b.root

/-- The elements of a range lie under its base's root. -/
def SelWF : Sel → Prop
  | .one _ => True
  | .elems b es => ∀ e ∈ es, e.root = b.root

theorem range_wf (hrw : rangesWellFormed s = true) {q : Root} {b : Place} {es : List Place}
    (h : s.root? q = some (.range b es)) : ∀ e ∈ es, e.root = b.root := by
  have hm := mem_of_root? h
  have hrw' : s.roots.all rangeHeldOk = true := hrw
  have hok : rangeHeldOk (q, .range b es) = true := List.all_eq_true.mp hrw' _ hm
  obtain ⟨hslots, _⟩ := ov_range_ok hok
  intro e he
  obtain ⟨k, rfl⟩ := hslots e he
  rfl

theorem wordAt_same (h : Released d s s') {q : Place} (hz : q.root ≠ d) (i : Nat) :
    wordAt s' q i = wordAt s q i := by
  unfold wordAt
  rw [h.get? (q := q.below [i]) hz]

theorem descriptor_same (h : Released d s s') {q : Place} (hz : q.root ≠ d) :
    descriptor s' q = descriptor s q := by
  unfold descriptor
  simp only [wordAt_same h hz]

theorem selStep_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} (sel : Sel) (a : StepR Ty)
    (hz : selRoot sel ≠ d) : selStep tc val s' sel a = selStep tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    have hz' : q.root ≠ d := hz
    have hg := h.get? hz'
    have hd := descriptor_same h hz'
    cases a <;> simp only [selStep, hg, hd]

theorem selStep_sink (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} (sel : Sel) (a : StepR Ty) (hwf : SelWF sel) {sel' : Sel}
    (hs : selStep tc val s sel a = some sel') :
    SelWF sel' ∧ (selRoot sel = d → selRoot sel' = d) := by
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
        | ref p =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hp := hpath [p] rfl
          subst hp
          refine ⟨trivial, fun e => ?_⟩
          exfalso
          have h1 : s.root? r0 = some (.ref p) := hg
          have e' : r0 = d := e
          subst e'
          have := hnr _ h1
          simp [Held.targets] at this
        | range b es =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hp := hpath es rfl
          subst hp
          have h1 : s.root? r0 = some (.range b es) := hg
          refine ⟨range_wf hrw h1, fun e => ?_⟩
          exfalso
          have e' : r0 = d := e
          subst e'
          have := hnr _ h1
          simp [Held.targets] at this
  · cases sel with
    | one q =>
      rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd with h0 | ⟨k, rest, h0⟩ | ⟨es, h0, hso⟩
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
      rcases ov_elems_shape (tc := tc) (val := val) (st := s) b es a hd with h0 | ⟨x, hx, h0⟩ | ⟨es', hsub, h0⟩
      · rw [h0] at hs
        cases hs
      · rw [h0] at hs
        cases hs
        have hr : x.root = b.root := hwf x hx
        exact ⟨trivial, fun e => hr.trans e⟩
      · rw [h0] at hs
        cases hs
        exact ⟨fun e he => hwf e (hsub.subset he), fun e => e⟩

/-- A walk's selections: the steps' fold over a starting selection. -/
def selWalk (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty))
    (init : Option Sel) : Option Sel :=
  ss.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) init

theorem concretize_selWalk (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) :
    concretize tc val st act p = selWalk tc val st p.steps (rootSel st act p.root) := rfl

theorem selWalk_cons {tc : TypeCells Ty} {val : Valuation} {st : Store} (a : StepR Ty) (ss : List (StepR Ty))
    (init : Option Sel) :
    selWalk tc val st (a :: ss) init = selWalk tc val st ss (init.bind fun sel => selStep tc val st sel a) := rfl

theorem selWalk_none {tc : TypeCells Ty} {val : Valuation} {st : Store} (ss : List (StepR Ty)) :
    selWalk tc val st ss none = none := by
  induction ss with
  | nil => rfl
  | cons a ss ih => exact ih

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
    rw [rootSel_refParam] at hi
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
      SelWF fin ∧ ∀ i0, init = some i0 → selRoot i0 = d → selRoot fin = d := by
  induction ss with
  | nil =>
    intro init hi fin hw
    cases init with
    | none => cases hw
    | some i0 =>
      have e : i0 = fin := Option.some.inj hw
      refine ⟨by rw [← e]; exact hi i0 rfl, fun j hj hr => ?_⟩
      have ej : i0 = j := Option.some.inj hj
      rw [← e, ej]
      exact hr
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
        obtain ⟨hwf', hroot'⟩ := ih (some i1) (fun j hj => by cases hj; exact hs1.1) fin hw
        refine ⟨hwf', fun j hj hr => ?_⟩
        cases hj
        exact hroot' i1 rfl (hs1.2 hr)

theorem selWalk_good (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    {tc : TypeCells Ty} {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), (∀ i0, init = some i0 → SelWF i0) → ∀ fin, selWalk tc val s ss init = some fin →
      selRoot fin ≠ d →
      (∃ i0, init = some i0 ∧ selRoot i0 ≠ d) ∧
      ∀ n, ∃ mid, selWalk tc val s (ss.take n) init = some mid ∧ selRoot mid ≠ d ∧
        selWalk tc val s' (ss.take n) init = some mid := by
  induction ss with
  | nil =>
    intro init hi fin hw hz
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
    intro init hi fin hw hz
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
          ih (some i1) (fun j hj => by cases hj; exact hs1.1) fin hw hz
        obtain rfl : i1 = j1 := Option.some.inj hj1
        have hz0 : selRoot i0 ≠ d := fun e => hz1 (hs1.2 e)
        have hsame : selStep tc val s' i0 a = some i1 := by
          rw [selStep_same h i0 a hz0]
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
  (selWalk_sink hnr hrw p.steps (rootSel s act p.root) (fun i0 hi0 => rootSel_wf hrw act p.root hi0)
    fin hc).1

/-- A walk that ends outside `d` stood outside it at each prefix, and the
prefixes select the same in both stores. -/
def WalkSame (d : Root) (s s' : Store) (tc : TypeCells Ty) (val : Valuation) (act : ActId)
    (p : RPlace Ty) : Prop :=
  ∀ n, ∃ mid, concretize tc val s act (p.take n) = some mid ∧ selRoot mid ≠ d ∧
    concretize tc val s' act (p.take n) = some mid

theorem concretize_good (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    {tc : TypeCells Ty} {val : Valuation} {act : ActId} (p : RPlace Ty) {fin : Sel}
    (hc : concretize tc val s act p = some fin) (hz : selRoot fin ≠ d) :
    WalkSame d s s' tc val act p := by
  intro n
  obtain ⟨mid, h1, h2, h3⟩ :=
    (selWalk_good hnr hrw h p.steps (rootSel s act p.root) (fun i0 hi0 => rootSel_wf hrw act p.root hi0)
      fin hc hz).2 n
  refine ⟨mid, h1, h2, ?_⟩
  change selWalk tc val s' (p.steps.take n) (rootSel s' act p.root) = some mid
  rw [rootSel_same h hnr]
  exact h3

omit [DecidableEq Ty] in
theorem lenOf_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId} {p : RPlace Ty}
    (hw : ∃ mid, concretize tc val s act p = some mid ∧ selRoot mid ≠ d ∧
      concretize tc val s' act p = some mid) :
    lenOf tc val s' act p = lenOf tc val s act p := by
  obtain ⟨mid, h1, hz, h2⟩ := hw
  unfold lenOf
  rw [h1, h2]
  cases mid with
  | one q => exact wordAt_same h hz Layout.len
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem pageBound_same (h : Released d s s') {tc : TypeCells Ty} {sel : Sel} (hz : selRoot sel ≠ d)
    (t : Ty) (k : Nat) : Sel.pageBound tc s' t k sel = Sel.pageBound tc s t k sel := by
  cases sel with
  | one q => simp only [Sel.pageBound, wordAt_same h (show q.root ≠ d from hz)]
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem lenShaped_same (h : Released d s s') {tc : TypeCells Ty} {sel : Sel} (hz : selRoot sel ≠ d)
    (t : Ty) : Sel.lenShaped tc s' t sel = Sel.lenShaped tc s t sel := by
  cases sel with
  | one q => simp only [Sel.lenShaped, descriptor_same h (show q.root ≠ d from hz)]
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem stepShaped_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} {sel : Sel}
    (hz : selRoot sel ≠ d) (a : StepR Ty) :
    Sel.stepShaped tc val s' sel a = Sel.stepShaped tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    have hz' : q.root ≠ d := hz
    cases a <;> simp only [Sel.stepShaped, lenShaped_same h hz, descriptor_same h hz', h.get? hz']

omit [DecidableEq Ty] in
theorem boundedIn_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {p : RPlace Ty} (hw : WalkSame d s s' tc val act p) :
    boundedIn (fun q => q.holds tc val s' act) p = boundedIn (fun q => q.holds tc val s act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  have hlen : lenOf tc val s' act (p.take n) = lenOf tc val s act (p.take n) := lenOf_same h (hw n)
  cases hs : p.steps[n]? with
  | none => rfl
  | some st =>
    cases st with
    | deref => rfl
    | field _ => rfl
    | payload _ _ => rfl
    | index t i => simp only [Query.holds, hlen]
    | segment t i => simp only [Query.holds, hlen]
    | range t lo hi => simp only [Query.holds, hlen]
    | segAll _ => rfl
    | page t i =>
      obtain ⟨mid, h1, hz, h2⟩ := hw n
      simp only [Query.holds, h1, h2, Option.any, pageBound_same h hz]
    | part _ _ => rfl
    | measure _ => rfl

omit [DecidableEq Ty] in
theorem shapedAlong_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {p : RPlace Ty} (hw : WalkSame d s s' tc val act p) :
    shapedAlong tc val s' act p = shapedAlong tc val s act p := by
  unfold shapedAlong
  apply own_all_congr
  intro n _
  try dsimp only
  cases hs : p.steps[n]? with
  | none => rfl
  | some st =>
    obtain ⟨mid, h1, hz, h2⟩ := hw n
    simp only [h1, h2, Option.all, stepShaped_same h hz]

omit [DecidableEq Ty] in
theorem boundedAt_same (h : Released d s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {l : Loc Ty} (hw : WalkSame d s s' tc val act l.known) :
    l.boundedAt tc val s' act = l.boundedAt tc val s act := by
  unfold Loc.boundedAt
  rw [boundedIn_same h hw, shapedAlong_same h hw]

theorem rplace_take_length (p : RPlace Ty) : p.take p.steps.length = p := by
  cases p with
  | mk r ss => simp [RPlace.take]

theorem covers_root {p q : Place} (h : p.covers q = true) : q.root = p.root := (ov_covers_iff.mp h).1

theorem covers_false {p q : Place} (h : q.root ≠ p.root) : p.covers q = false := by
  cases hc : p.covers q with
  | false => rfl
  | true => exact absurd (covers_root hc) h

theorem sel_avoid_of_covers {fin : Sel} {t : Place} (ho : SelWF fin) (hz : t.root ≠ d)
    (hc : fin.places.any (·.covers t) = true) : selRoot fin ≠ d := by
  obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
  have hr : t.root = e.root := covers_root hce
  cases fin with
  | one q =>
    have he' : e ∈ [q] := he
    have : e = q := List.mem_singleton.mp he'
    subst this
    show e.root ≠ d
    rw [← hr]
    exact hz
  | elems b es =>
    have hb : e.root = b.root := ho e he
    show b.root ≠ d
    rw [← hb, ← hr]
    exact hz

theorem matchesCapture_avoid {walk : Sel} {steps : List (StepR Ty)} {ts : List Place} {base : Option Place}
    (hm : walk.matchesCapture steps ts base = true) (hts : ∀ q ∈ ts, q.root ≠ d)
    (hb : ∀ q, base = some q → q.root ≠ d) : selRoot walk ≠ d := by
  cases walk with
  | one q =>
    simp only [Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at hm
    exact hts q (by rw [hm.1]; exact List.mem_singleton_self q)
  | elems b es =>
    simp only [Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at hm
    exact hb b hm.2

theorem held_ne {held : Held} {ts : List Place} (ht : held.targets = some ts) :
    ts ≠ [] ∨ held.base ≠ none := by
  cases held with
  | owned v => cases ht
  | ref p =>
    cases ht
    exact Or.inl (by simp)
  | range b es => exact Or.inr (by simp [Held.base])

theorem locSelects_avoid (hnr : NoRef d s) (hrw : rangesWellFormed s = true) {tc : TypeCells Ty}
    {val : Valuation} {act : ActId} (l : Loc Ty) {ts : List Place} {base : Option Place}
    (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q, base = some q → q.root ≠ d) (hne : ts ≠ [] ∨ base ≠ none)
    (hl : locSelects tc val s act l ts base = true) :
    ∃ fin, concretize tc val s act l.known = some fin ∧ selRoot fin ≠ d := by
  cases l with
  | path p =>
    simp only [locSelects] at hl
    cases hc : concretize tc val s act p with
    | none => simp [hc] at hl
    | some walk =>
      rw [hc] at hl
      exact ⟨walk, hc, matchesCapture_avoid hl hts hb⟩
  | cover a t suf =>
    unfold locSelects at hl
    simp only [Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨hall, hbase⟩ := hl
    cases hc : concretize tc val s act a with
    | none =>
      exfalso
      have hnone : ∀ q, concretizesB tc val s act (.cover a t suf) q = false := by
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
      have hcov : ∀ q, concretizesB tc val s act (.cover a t suf) q = fin.places.any (·.covers q) := by
        intro q
        simp [concretizesB, hc]
      refine ⟨fin, hc, ?_⟩
      cases hbq : base with
      | some b =>
        rw [hbq] at hbase
        have hzb : b.root ≠ d := hb b hbq
        rcases Bool.or_eq_true_iff.mp hbase with h1 | h2
        · rw [hcov] at h1
          exact sel_avoid_of_covers hok hzb h1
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
          have h1 := hall q hq
          rw [hcov] at h1
          exact sel_avoid_of_covers hok (hts q hq) h1
        · exact absurd hbq hne

theorem locHolds_release (hnr : NoRef d s) (hrw : rangesWellFormed s = true) (h : Released d s s')
    {tc : TypeCells Ty} {val : Valuation} {act : ActId} (l : Loc Ty) {ts : List Place}
    {base : Option Place} (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q, base = some q → q.root ≠ d)
    (hne : ts ≠ [] ∨ base ≠ none) (hl : locHolds tc val s act l ts base = true) :
    locHolds tc val s' act l ts base = true := by
  unfold locHolds at hl ⊢
  obtain ⟨hls, hbd⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨fin, hc, hz⟩ := locSelects_avoid hnr hrw l hts hb hne hls
  have hw := concretize_good hnr hrw h l.known hc hz
  have hcc : concretize tc val s' act l.known = concretize tc val s act l.known := by
    obtain ⟨mid, h1, _, h2⟩ := hw l.known.steps.length
    rw [rplace_take_length] at h1 h2
    rw [h1, h2]
  have hsel : locSelects tc val s' act l ts base = locSelects tc val s act l ts base := by
    cases l with
    | path p =>
      have hcp : concretize tc val s' act p = concretize tc val s act p := hcc
      simp only [locSelects, hcp]
    | cover a t suf =>
      have hca : concretize tc val s' act a = concretize tc val s act a := hcc
      have hfun : concretizesB tc val s' act (.cover a t suf) = concretizesB tc val s act (.cover a t suf) := by
        funext q
        simp only [concretizesB, hca]
      simp only [locSelects, hfun, hca]
  rw [hsel, boundedAt_same h hw]
  exact Bool.and_eq_true_iff.mpr ⟨hls, hbd⟩

end Walks

/-! ## References typed, owners and apart entries -/

section Frame
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

omit [DecidableEq Ty] in
theorem typeUnder_release (h : Released d s s') {tc : TypeCells Ty} {t : Ty} {a q : Place}
    (ha : a.root ≠ d) : typeUnder tc s' t a q = typeUnder tc s t a q := by
  unfold typeUnder
  rw [h.get? ha]

theorem typedAt_root (h : Released d s s') {tc : TypeCells Ty} {rt : Root → Option Ty} {want : Ty}
    {q : Place} {rr : Root} (hz : rr ≠ d) :
    (match rt rr with
     | some t => typeUnder tc s' t ⟨rr, []⟩ q == some want
     | none => false) =
    (match rt rr with
     | some t => typeUnder tc s t ⟨rr, []⟩ q == some want
     | none => false) := by
  cases hrt : rt rr with
  | none => rfl
  | some t => simp only [typeUnder_release h (a := ⟨rr, []⟩) hz]

theorem typedAt_release (h : Released d s s') {tc : TypeCells Ty} {rt : Root → Option Ty} {want : Ty}
    {q : Place} (hq : q.root ≠ d) : typedAt tc s' rt want q = typedAt tc s rt want q := by
  unfold typedAt
  rcases hr : q.root with ⟨a, n⟩ | o | c | o | o
  · rw [hr] at hq
    exact typedAt_root h hq
  · rw [hr] at hq
    exact typedAt_root h hq
  · rfl
  · rw [hr] at hq
    exact typedAt_root h hq
  · rw [hr] at hq
    exact typedAt_root h hq

theorem bindingTyped_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {rt : Root → Option Ty} {act : ActId} {t : Ty} {x : String} (hn : NamedAvoids d s act x) :
    bindingTyped tc s' rt act t x = bindingTyped tc s rt act t x := by
  unfold bindingTyped
  rcases h.same_or_plain hnr (.binding act x) with e | ⟨p1, p2⟩
  · rw [e]
    cases hr : s.root? (.binding act x) with
    | none => rfl
    | some held =>
      have hh := hn held hr
      cases held with
      | owned v => rfl
      | ref q => exact typedAt_release h hh
      | range b es =>
        cases tc.elem t with
        | none => rfl
        | some e =>
          apply own_all_congr
          intro q hq
          exact typedAt_release h (hh.2 q hq)
  · generalize s'.root? (.binding act x) = o1 at p1 ⊢
    generalize s.root? (.binding act x) = o2 at p2 ⊢
    rcases o1 with _ | ⟨_ | _ | _⟩ <;> rcases o2 with _ | ⟨_ | _ | _⟩ <;>
      first | rfl | (exfalso; exact p1) | (exfalso; exact p2)

theorem entriesTyped_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d s act (tempName "arg" i)) :
    entriesTyped tc s' rt b act = entriesTyped tc s rt b act := by
  unfold entriesTyped
  apply own_all_congr
  intro k _
  cases hp : b.params[k]? with
  | none => rfl
  | some p =>
    obtain ⟨x, t, m⟩ := p
    cases m with
    | own => rfl
    | ref =>
      have hmem : (x, t, BindMode.ref) ∈ b.params := List.mem_of_getElem? hp
      have htk := bindingTyped_release (tc := tc) (rt := rt) (t := t) h hnr (htemp k x t hp)
      cases hin : b.inRow x with
      | false => simp [hin, htk]
      | true => simp [hin, htk, bindingTyped_release (tc := tc) (rt := rt) (t := t) h hnr (hent x t hmem hin)]

theorem holderTyped_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {g : Holder Ty} (hn : NamedAvoids d s act g.name) :
    holderTyped tc s' rt b act g = holderTyped tc s rt b act g := by
  unfold holderTyped
  cases hd : b.decl? g.name with
  | none => rfl
  | some dd =>
    obtain ⟨t, m⟩ := dd
    cases m with
    | own => rfl
    | ref => exact bindingTyped_release h hnr hn

theorem refsTyped_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a : AState Ty}
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d s act (tempName "arg" i))
    (hholder : ∀ g ∈ a.holders, g.invalid = none → NamedAvoids d s act g.name) :
    refsTyped tc s' rt b act a = refsTyped tc s rt b act a := by
  unfold refsTyped
  rw [entriesTyped_release h hnr hent htemp]
  congr 1
  apply own_all_congr
  intro g hg
  cases hv : g.invalid with
  | some _ => simp [hv]
  | none => simp [hv, holderTyped_release h hnr (hholder g hg hv)]

theorem heldFits_release (h : Released d s s') {tc : TypeCells Ty} {holes : List Place} {b : Body Ty}
    {x : String} {held : Held} (hh : HeldAvoids d held) :
    heldFits tc s' holes b x held = heldFits tc s holes b x held := by
  unfold heldFits
  cases hd : b.decl? x with
  | none => rfl
  | some dd =>
    obtain ⟨t, m⟩ := dd
    cases m with
    | own => rfl
    | ref => exact selFitsExcept_release h (selAvoids_sel? hh)

theorem mem_roots_name {b : Body Ty} {x n : String}
    (hn : n ∈ entryName x :: ((b.params.findIdx? (·.1 == x)).map (tempName "arg")).toList) :
    (∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i := by
  rcases List.mem_cons.mp hn with e | e
  · exact Or.inl ⟨x, e⟩
  · right
    cases hf : b.params.findIdx? (·.1 == x) with
    | none => simp [hf] at e
    | some i =>
      simp [hf] at e
      exact ⟨i, e⟩

theorem rowsApartHeld_release (h : Released d s s') {b : Body Ty} {act : ActId}
    (hn : ∀ n, ((∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i) → Root.binding act n ≠ d) :
    rowsApartHeld s' b act = rowsApartHeld s b act := by
  simp only [rowsApartHeld]
  apply own_all_congr
  intro e _
  congr 1
  apply own_all_congr
  intro e' _
  congr 1
  apply own_all_congr
  rintro ⟨n1, n2⟩ hp
  have hp' := List.of_mem_zip hp
  have h1 := h.root _ (hn n1 (mem_roots_name hp'.1))
  have h2 := h.root _ (hn n2 (mem_roots_name hp'.2))
  simp only [h1, h2]

theorem or_last {a b c e e' : Bool} (h : (a || b || c || e) = true) (he : e = true → e' = true) :
    (a || b || c || e') = true := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases e' <;> simp_all

theorem any_root_transfer {releasing releasing' : List Place} {d : Root}
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root) {r' : Root} (hne : r' ≠ d)
    (hd : releasing.any (·.root == r') = true) : releasing'.any (·.root == r') = true := by
  obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hd
  have e : q.root = r' := beq_iff_eq.mp hqr
  rcases hrel q hq with h1 | ⟨q', hq', h2⟩
  · exact absurd (e.symm.trans h1) hne
  · exact List.any_eq_true.mpr ⟨q', hq', beq_iff_eq.mpr (h2.trans e)⟩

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
  · obtain ⟨n, rfl, hsome⟩ := (mem_activationRoots s' act q).mp hq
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
        (mem_activationRoots s act _).mpr ⟨n, rfl, hsome_s⟩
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

/-- An event kind that ends no reference: the free of allocations, the end of
a handle and the end of an object's life. -/
def InertKind : EvKind → Prop
  | .free _ => True
  | .handleEnd _ => True
  | .endOfLife _ _ => True
  | _ => False

/-- The consumption of a place under `d`, as a release makes it. -/
def ConsumeKind (d : Root) : EvKind → Prop
  | .access a => a.kind = .consume ∧ a.updateTarget = false ∧ a.place.root = d
  | _ => False

/-- An event that leaves valid every reference that selects nothing under `d`. -/
def Harmless (d : Root) (e : Event) : Prop := InertKind e.kind ∨ ConsumeKind d e.kind

theorem inert_step {R : Root} {t : History} {e : Event} (he : InertKind e.kind) :
    lastBind (t.push e) R = lastBind t R ∧ invEvOf (fun _ => none) e = none := by
  obtain ⟨s0, k, o, bh⟩ := e
  cases k with
  | free n => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | handleEnd o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | endOfLife o' b' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | _ => exact absurd he (by simp [InertKind])

theorem consume_step {d R : Root} {ts : List Place} {base : Option Place} {t : History} {e : Event}
    (he : ConsumeKind d e.kind) (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q, base = some q → q.root ≠ d) :
    lastBind (t.push e) R = lastBind t R ∧
      ∀ ev, invEvOf (fun _ => none) e = some ev →
        ts.any (invalidates machineRel ev) = false ∧ base.any (rangePathEnds ev) = false ∧
          (match ev with | .scopeEnd rs => rs.contains R | _ => false) = false := by
  obtain ⟨s0, k, o, bh⟩ := e
  cases k with
  | access a =>
    obtain ⟨hk, hu, hr⟩ := he
    refine ⟨by rw [Creation.last_push], fun ev hev => ?_⟩
    simp only [invEvOf, hk, hu] at hev
    cases hev
    refine ⟨List.any_eq_false.mpr (fun q hq => ?_), ?_, rfl⟩
    · have := covers_false (p := a.place) (q := q) (by rw [hr]; exact hts q hq)
      simp [invalidates, machineRel, this]
    · cases base with
      | none => rfl
      | some q =>
        have := covers_false (p := a.place) (q := q) (by rw [hr]; exact hb q rfl)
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

theorem refValid_extend {d R : Root} {ts : List Place} {base : Option Place}
    (hts : ∀ q ∈ ts, q.root ≠ d) (hb : ∀ q, base = some q → q.root ≠ d) :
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
          ts.any (invalidates machineRel ev) = false ∧ base.any (rangePathEnds ev) = false ∧
            (match ev with | .scopeEnd rs => rs.contains R | _ => false) = false := by
      rcases he with hi | hc
      · obtain ⟨same, none'⟩ := inert_step (R := R) (t := t) hi
        exact ⟨same, fun ev hev => by rw [none'] at hev; cases hev⟩
      · exact consume_step (R := R) (t := t) hc hts hb
    obtain ⟨same, ok⟩ := step
    have hl' : lastBind (t.push e) R = some (i, ts, base) := same.trans hl
    have hv' : refValid (t.push e) R = true := Creation.valid_push hl hv e same ok
    exact ih (fun e' he' => hh e' (List.mem_cons_of_mem _ he')) (t.push e) i hl' hv'

/-- Events that end no reference at all leave every reference valid. -/
theorem refValid_extend_inert {R : Root} :
    ∀ (evs : List Event), (∀ e ∈ evs, InertKind e.kind) → ∀ (t : History) (i : Nat)
      (ts : List Place) (base : Option Place),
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
    obtain ⟨same, none'⟩ := inert_step (R := R) (t := t) (hh e List.mem_cons_self)
    have hl' : lastBind (t.push e) R = some (i, ts, base) := same.trans hl
    have hv' : refValid (t.push e) R = true :=
      Creation.valid_push hl hv e same (fun ev hev => by rw [none'] at hev; cases hev)
    exact ih (fun e' he' => hh e' (List.mem_cons_of_mem _ he')) (t.push e) i ts base hl' hv'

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
(`hlive`); no entry or temporary binding is (`hentN`, `htmp`); the references
its entry bindings, argument temporaries and valid holders hold select nothing
under `d` (`hent`, `htemp`, `hhold`), nor does what the trace recorded for a
valid holder (`hrec`); no place a step above writes is under `d` (`hholes`).
What the strand still owes: the roots it owed a release at, but `d`, are still
owed after it (`hrel`), and so is `d` where a part of it remains (`hpart`).
The trace after is the trace before and events that end no reference selecting
nothing under `d` (`hev`). -/
theorem frameAgrees_release (h : Released d s s') (hnr : NoRef d s) {tc : TypeCells Ty}
    {val : Valuation} {trace trace' : History} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {holes releasing releasing' : List Place} {a : AState Ty} {waiting : Option (String × Place)}
    (hlive : ∀ x ∈ a.live, Root.binding act x ≠ d)
    (hentN : ∀ y, Root.binding act (entryName y) ≠ d)
    (htmp : ∀ i, Root.binding act (tempName "arg" i) ≠ d)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d s act (tempName "arg" i))
    (hhold : ∀ g ∈ a.holders, g.invalid = none → NamedAvoids d s act g.name)
    (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ n, Root.binding act n = d → (s'.root? d).isSome = true → ∃ q ∈ releasing', q.root = d)
    (hrec : ∀ g ∈ a.holders, g.invalid = none → ∀ i ts base,
      lastBind trace (.binding act g.name) = some (i, ts, base) → RootsAvoid d ts base)
    (hev : ∃ evs : List Event, trace' = trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s' trace' rt b act holes releasing' a waiting = true := by
  obtain ⟨evs, rfl, hevs⟩ := hev
  unfold frameAgrees at hag ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag ⊢
  obtain ⟨⟨⟨hA, hB⟩, ⟨⟨hC, hD⟩, hE⟩⟩, hF⟩ := hag
  have hrw : rangesWellFormed s = true := (Bool.and_eq_true_iff.mp hE).2
  have hn : ∀ n, ((∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i) → Root.binding act n ≠ d := by
    rintro n (⟨y, rfl⟩ | ⟨i, rfl⟩)
    · exact hentN y
    · exact htmp i
  refine ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact fitsIn_release h hnr hlive hent htmp htemp hA
  · exact ownersLive_release h hholes hrel hpart hB
  · rw [rowsApartHeld_release h hn]
    exact hC
  · rw [refsTyped_release h hnr hent htemp hhold]
    exact hD
  · exact heldWellFormed_release h hE
  · intro g hg
    cases hv : g.invalid with
    | some x => exact Or.inl (by simp [hv])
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
            · obtain ⟨l0, hl0, hl0'⟩ := List.any_eq_true.mp hl
              exact List.any_eq_true.mpr
                ⟨l0, hl0, locHolds_release hnr hrw h l0 hra.1 hra.2 (held_ne ht) hl0'⟩
            · exact (h.placeExists (hra.1 q hq)).trans (hp q hq)
            · obtain ⟨i, ts0, base0, hlb⟩ := lastBind_of_valid hrv
              have hra0 := hrec g hg hv i ts0 base0 hlb
              exact refValid_extend hra0.1 hra0.2 evs hevs trace i hlb hrv
            · rw [heldFits_release h hh]
              exact hfit

end FrameLemma

end ConsumeKeeps
end Kernel
