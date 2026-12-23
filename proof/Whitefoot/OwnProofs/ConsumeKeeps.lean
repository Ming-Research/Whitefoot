import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.CallFill
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.PendingObjectsEnded
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.StrandLocal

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
  that selects nothing under `d` and depends on no key set under `d`
  (`refValid_extend`).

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
    | ref p _ =>
      have := h _ hv
      simp [Held.targets] at this
    | range b es _ =>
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

/-! ## What a selection and a reference avoid -/

/-- A held value selects nothing under `d`, and depends on no key set under
`d`. -/
def HeldAvoids (d : Root) : Held → Prop
  | .owned _ => True
  | .ref p ks => p.root ≠ d ∧ ∀ q ∈ ks, q.root ≠ d
  | .range b es ks => (b.root ≠ d ∧ ∀ q ∈ es, q.root ≠ d) ∧ ∀ q ∈ ks, q.root ≠ d

/-- A selection holds nothing under `d`. -/
def SelAvoids (d : Root) : Option Sel → Prop
  | some (.one q) => q.root ≠ d
  | some (.elems _ es) => ∀ q ∈ es, q.root ≠ d
  | none => True

/-- The places a reference selects, its base and the key sets it depends on
lie outside `d`. -/
def RootsAvoid (d : Root) (ts : List Place) (base : RefSupport) : Prop :=
  (∀ q ∈ ts, q.root ≠ d) ∧ ∀ q ∈ base.places, q.root ≠ d

/-- Whatever binding `x` of activation `act` holds in `s` selects nothing under `d`. -/
def NamedAvoids (d : Root) (s : Store) (act : ActId) (x : String) : Prop :=
  ∀ held, s.root? (.binding act x) = some held → HeldAvoids d held

theorem selAvoids_sel? {d : Root} {held : Held} (h : HeldAvoids d held) : SelAvoids d held.sel? := by
  cases held with
  | owned v => exact trivial
  | ref p => exact h.1
  | range b es => exact h.1.2

theorem heldAvoids_selectors {d : Root} {held : Held} (h : HeldAvoids d held) :
    ∀ q ∈ held.selectors, q.root ≠ d := by
  cases held with
  | owned v => intro q hq; simp [Held.selectors] at hq
  | ref p ks => exact h.2
  | range b es ks => exact h.2

theorem heldAvoids_roots {d : Root} {held : Held} {ts : List Place} (h : HeldAvoids d held)
    (ht : held.targets = some ts) : RootsAvoid d ts held.support := by
  cases held with
  | owned v => cases ht
  | ref p ks =>
    cases ht
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton.mp hq]
      exact h.1
    · simp only [Held.support, RefSupport.places, Held.base, Held.selectors, Option.toList,
        List.nil_append] at hq
      exact h.2 q hq
  | range b es ks =>
    cases ht
    refine ⟨h.1.2, fun q hq => ?_⟩
    simp only [Held.support, RefSupport.places, Held.base, Held.selectors, Option.toList,
      List.singleton_append, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1.1
    · exact h.2 q hq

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

theorem selectorRootsLive_release (h : Released d s s') {held : Held}
    (hk : ∀ q ∈ held.selectors, q.root ≠ d) : selectorRootsLive s' held = selectorRootsLive s held := by
  unfold selectorRootsLive
  apply StrandLocal.all_congr_of_mem (fun _ => Iff.rfl)
  intro q hq
  rw [h.get? (hk q hq)]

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
        | ref q' _ =>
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
              simpa [selFitsExcept_release h (selAvoids_sel? hq),
                selectorRootsLive_release h (heldAvoids_selectors hq)] using hfq
        | range b' es _ =>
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
              simpa [selFitsExcept_release h (selAvoids_sel? hq),
                selectorRootsLive_release h (heldAvoids_selectors hq)] using hfq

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
open StrandLocal (selRoot SelWF selWalk concretize_selWalk selWalk_cons selWalk_none)

variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

theorem range_wf (hrw : rangesWellFormed s = true) {q : Root} {b : Place} {es ks : List Place}
    (h : s.root? q = some (.range b es ks)) : ∀ e ∈ es, e.root = b.root := by
  have hm := mem_of_root? h
  have hrw' : s.roots.all rangeHeldOk = true := hrw
  have hok : rangeHeldOk (q, .range b es ks) = true := List.all_eq_true.mp hrw' _ hm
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
    | key _ => rfl
    | keys _ => rfl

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

theorem base_avoid {support : RefSupport} (h : ∀ q ∈ support.places, q.root ≠ d) :
    ∀ q, support.base = some q → q.root ≠ d := fun q hq =>
  h q (List.mem_append_left _ (by simp [hq]))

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
      | ref q => exact typedAt_release h hh.1
      | range b es =>
        cases tc.elem t with
        | none => rfl
        | some e =>
          apply own_all_congr
          intro q hq
          exact typedAt_release h (hh.1.2 q hq)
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
    | ref =>
      show (selFitsExcept tc s' holes t held.sel? && selectorRootsLive s' held) =
        (selFitsExcept tc s holes t held.sel? && selectorRootsLive s held)
      rw [selFitsExcept_release h (selAvoids_sel? hh), selectorRootsLive_release h (heldAvoids_selectors hh)]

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

/-- An event kind that ends no reference and binds none: the free of
allocations, a share or the end of a handle, the end of an object's life, the
start or the join of a strand, and what an atomic statement does. -/
def InertKind : EvKind → Prop
  | .free _ => True
  | .handleEnd _ => True
  | .endOfLife _ _ => True
  | .share _ => True
  | .start _ => True
  | .join _ => True
  | .atomicBegin _ => True
  | .atomicEffect _ => True
  | .atomicEnd _ => True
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
  | share o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | start i => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | join i => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | atomicBegin o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | atomicEffect o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
  | atomicEnd o' => exact ⟨by rw [Creation.last_push], by simp [invEvOf]⟩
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
    · have := covers_false (p := a.place) (q := q) (by rw [hr]; exact hts q hq)
      simp [invalidates, machineRel, this]
    · show base.places.any (rangePathEnds (.consume a.place)) = false
      refine List.any_eq_false.mpr (fun q hq => ?_)
      have := covers_false (p := a.place) (q := q) (by rw [hr]; exact hb q hq)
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
                ⟨l0, hl0, locHolds_release hnr hrw h l0 hra.1 (base_avoid hra.2) (held_ne ht) hl0'⟩
            · exact (h.placeExists (hra.1 q hq)).trans (hp q hq)
            · obtain ⟨i, ts0, base0, hlb⟩ := lastBind_of_valid hrv
              have hra0 := hrec g hg hv held ts hr ht i ts0 base0 hlb
              exact refValid_extend hra0.1 hra0.2 evs hevs trace i hlb hrv
            · rw [heldFits_release h hh]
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
      rw [if_pos hr]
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

theorem plain_ne {o : Option Held} (h : Plain o) (q : Place) : (o == some (.ref q)) = false := by
  cases o with
  | none => rfl
  | some v =>
    cases v with
    | owned x => simp
    | ref x => exact (h : False).elim
    | range b es => exact (h : False).elim

/-- A release leaves the declared types of a stack's roots as they were: the
type of an object's state is read from the binding that holds a reference to
it, and a root that holds no reference is never that binding. -/
theorem stackRootTy_release {d : Root} {s s' : Store} (h : Released d s s') (hnr : NoRef d s)
    (prog : OwnProgram Ty) (nodeOf : P → Option (Nat × Nat)) (frames : List (Frame P)) :
    stackRootTy prog nodeOf frames s' = stackRootTy prog nodeOf frames s := by
  have hfind : ∀ (a : ActId) (o : ObjId) (l : List String),
      List.find? (fun x => s'.root? (.binding a x) == some (.ref ⟨.state o, []⟩)) l =
        List.find? (fun x => s.root? (.binding a x) == some (.ref ⟨.state o, []⟩)) l := by
    intro a o l
    congr 1
    funext x
    rcases h.same_or_plain hnr (.binding a x) with e | ⟨h1, h2⟩
    · rw [e]
    · rw [plain_ne h1, plain_ne h2]
  funext r
  cases r with
  | binding a x => rfl
  | state o => simp only [stackRootTy, hfind]
  | constant c => rfl
  | frozen o => rfl
  | word o => rfl

/-- What the frame `f` of the machine `m` must not read of the consumed root
`d` (the hypotheses of `frameAgrees_release`, but those about what is owed):
its entry and temporary bindings are not `d`; and at the node it is at, no
live binding is `d`, and the references its entry bindings, argument
temporaries and valid holders hold, and the trace recorded of the holders,
select nothing under `d`. -/
def FrameUnread (R : Realized C P Ty) (m : Machine P) (d : Root) (f : Frame P) : Prop :=
  (∀ y, Root.binding f.act (entryName y) ≠ d) ∧ (∀ i, Root.binding f.act (tempName "arg" i) ≠ d) ∧
  ∀ fn j b a, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    (∀ x ∈ a.live, Root.binding f.act x ≠ d) ∧
    (∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedAvoids d m.store f.act (entryName x)) ∧
    (∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedAvoids d m.store f.act (tempName "arg" i)) ∧
    (∀ g ∈ a.holders, g.invalid = none → NamedAvoids d m.store f.act g.name) ∧
    (∀ g ∈ a.holders, g.invalid = none → ∀ held ts, m.store.root? (.binding f.act g.name) = some held →
      held.targets = some ts → ∀ i ts0 base0,
        lastBind m.trace (.binding f.act g.name) = some (i, ts0, base0) → RootsAvoid d ts0 base0)

/-- A frame that agrees with the analysis before a release that consumes a
root `d` it does not read agrees after, under the valuation of the machine
before (`frameAgrees_release`). -/
theorem frameAgreesAt_release {R : Realized C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} {f : Frame P} {holes releasing releasing' : List Place}
    (hun : FrameUnread R m d f) (hholes : ∀ q ∈ holes, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ n, Root.binding f.act n = d → (m'.store.root? d).isSome = true →
      ∃ q ∈ releasing', q.root = d)
    (hag : (R.valuedAt m).FrameAgreesAt m frames f holes releasing) :
    (R.valuedAt m).FrameAgreesAt m' frames f holes releasing' := by
  obtain ⟨fn, j, b, a, hn, hb, ha, hag⟩ := hag
  obtain ⟨hentN, htmp, hu⟩ := hun
  obtain ⟨hlive, hent, htemp, hhold, hrec⟩ := hu fn j b a hn hb ha
  refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
  have hrt : (R.valuedAt m).rootTy frames m'.store = (R.valuedAt m).rootTy frames m.store :=
    stackRootTy_release h hnr _ _ _
  rw [hrt]
  exact frameAgrees_release h hnr hlive hentN htmp hent htemp hhold hholes hrel hpart hrec hev hag

end Agrees


/-! ## The frames that wait -/

section Waiting
variable {Ty : Type} [DecidableEq Ty] {d : Root} {s s' : Store}

theorem noPreparedRefs_release (h : Released d s s') {act : ActId} (hn : noPreparedRefs s act = true) :
    noPreparedRefs s' act = true := by
  unfold noPreparedRefs at hn ⊢
  rw [List.all_eq_true] at hn ⊢
  intro x hx
  rcases h.mem x hx with hm | ⟨_, ht⟩
  · exact hn x hm
  · obtain ⟨r, v⟩ := x
    have ht' : v.targets = none := ht
    cases r with
    | binding a name => simp [ht']
    | state o => rfl
    | constant c => rfl
    | frozen o => rfl
    | word o => rfl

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

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem writeEntryPlaces_release (h : Released d s s') {b : Body Ty} {act : ActId}
    (hge : ∀ y, Root.binding act (entryName y) ≠ d) (hgt : ∀ i, Root.binding act (tempName "arg" i) ≠ d) :
    writeEntryPlaces s' b act = writeEntryPlaces s b act := by
  unfold writeEntryPlaces
  congr 1
  funext e
  split
  · apply flatMap_congr_mem
    intro x hx
    have hx' : (∃ y, x = entryName y) ∨ ∃ i, x = tempName "arg" i := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨_, rfl⟩
      · cases hfi : b.params.findIdx? (·.1 == e.path.param) with
        | none => simp [hfi] at hx
        | some i =>
          simp only [hfi, Option.map_some, Option.toList_some, List.mem_singleton] at hx
          exact Or.inr ⟨i, hx⟩
    have hne : Root.binding act x ≠ d := by
      rcases hx' with ⟨y, rfl⟩ | ⟨i, rfl⟩
      · exact hge y
      · exact hgt i
    show heldRowPlaces e.path (s'.root? (.binding act x)) = heldRowPlaces e.path (s.root? (.binding act x))
    rw [h.root _ hne]
  · rfl

theorem waitsHeld_release (h : Released d s s') {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn r : Nat} {actg : ActId} {fa : Nat} {acta : ActId}
    {dests : List Place}
    (hge : ∀ y, Root.binding actg (entryName y) ≠ d) (hgt : ∀ i, Root.binding actg (tempName "arg" i) ≠ d)
    (hae : ∀ y, Root.binding acta (entryName y) ≠ d) (hat : ∀ i, Root.binding acta (tempName "arg" i) ≠ d)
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
      obtain ⟨⟨hcalls, hnp⟩, hrest⟩ := hw
      refine ⟨⟨hcalls, noPreparedRefs_release h hnp⟩, ?_⟩
      cases hin : ((analyzeBody tc (pr fn) bg).pass.ins[r]?).bind id with
      | none => simp [hin] at hrest
      | some a =>
        simp only [hin, Bool.and_eq_true] at hrest ⊢
        simp only [writeEntryPlaces_release h hge hgt, writeEntryPlaces_release h hae hat]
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

theorem waitsHeldAt_release {R : Realized C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) {g above : Frame P}
    (hg : ∀ y, Root.binding g.act (entryName y) ≠ d) (hg' : ∀ i, Root.binding g.act (tempName "arg" i) ≠ d)
    (ha : ∀ y, Root.binding above.act (entryName y) ≠ d)
    (ha' : ∀ i, Root.binding above.act (tempName "arg" i) ≠ d)
    (hw : R.WaitsHeldAt m g above) : R.WaitsHeldAt m' g above := by
  obtain ⟨fn, r, fa, ja, h1, h2, h3⟩ := hw
  exact ⟨fn, r, fa, ja, h1, h2, waitsHeld_release h hg hg' ha ha' h3⟩

/-- A waiting frame keeps its pending results' positions and its holders
clear of the places owed after a release of a root it holds no binding at
and no saved result lies under. -/
theorem pendingHeld_release {R : Realized C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    {g above : Frame P} {rest : List (Frame P)} {holes : List Place}
    (hg : ∀ n, Root.binding g.act n ≠ d) (hdest : ∀ q ∈ above.dests, q.root ≠ d)
    (hp : (R.valuedAt m).PendingHeld m g rest holes above) :
    (R.valuedAt m).PendingHeld m' g rest holes above := by
  obtain ⟨⟨fn, j, b, a, h1, h2, h3, held⟩, dests⟩ := hp
  refine ⟨⟨fn, j, b, a, h1, h2, h3, fun z hz hv x hx => held z hz hv x ?_⟩, fun q hq => ?_⟩
  · rw [← h.root _ (hg z.name)]
    exact hx
  · obtain ⟨fa, ja, b', t, p1, p2, p3, pos⟩ := dests q hq
    refine ⟨fa, ja, b', t, p1, p2, p3, ?_⟩
    have hrt : (R.valuedAt m).rootTy (g :: rest) m'.store = (R.valuedAt m).rootTy (g :: rest) m.store :=
      stackRootTy_release h hnr _ _ _
    rw [hrt, (CallFill.position_root (h.root _ (hdest q hq))).2]
    exact pos

/-- The frames that wait still agree after a release of a root they do not
read: the places the frames above them may write are not under it, and no
waiting activation has a binding at it. -/
theorem suspendedAgree_release {R : Realized C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} (hun : ∀ g ∈ frames, FrameUnread R m d g)
    (hdest : ∀ g ∈ frames, ∀ q ∈ g.dests, q.root ≠ d) :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P),
      (∀ g ∈ callers, g ∈ frames) → (∀ g ∈ callers, ∀ n, Root.binding g.act n ≠ d) →
      (∀ q ∈ holes, q.root ≠ d) → above ∈ frames →
      (R.valuedAt m).SuspendedAgree m frames holes above callers →
      (R.valuedAt m).SuspendedAgree m' frames holes above callers := by
  intro callers
  induction callers with
  | nil => intro _ _ _ _ _ _ _; simp [Realized.SuspendedAgree]
  | cons g rest ih =>
    intro holes above hmem hoff hholes hab hs
    simp only [Realized.SuspendedAgree] at hs ⊢
    obtain ⟨hf, hw, hp, hrest⟩ := hs
    have hg : g ∈ frames := hmem g List.mem_cons_self
    have hholes' : ∀ q ∈ holes ++ above.dests, q.root ≠ d := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hholes q hq
      · exact hdest above hab q hq
    refine ⟨?_, ?_, pendingHeld_release h hnr (hoff g List.mem_cons_self) (hdest above hab) hp, ?_⟩
    · exact frameAgreesAt_release h hnr hev (hun g hg) hholes' (fun q hq => by simp at hq)
        (fun n hn _ => absurd hn (hoff g List.mem_cons_self n)) hf
    · exact waitsHeldAt_release (R := R.valuedAt m) h (hun g hg).1 (hun g hg).2.1 (hun above hab).1
        (hun above hab).2.1 hw
    · exact ih (holes ++ above.dests) g (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx => hoff x (List.mem_cons_of_mem _ hx)) hholes' hg hrest

/-- A strand's frames still agree after a release of a root they do not read:
the running frame, but at the places the strand still owes. -/
theorem stackAgrees_release {R : Realized C P Ty} {m m' : Machine P} {d : Root}
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    {frames : List (Frame P)} {releasing releasing' : List Place}
    (hun : ∀ g ∈ frames, FrameUnread R m d g) (hdest : ∀ g ∈ frames, ∀ q ∈ g.dests, q.root ≠ d)
    (hrel : ∀ q ∈ releasing, q.root = d ∨ ∃ q' ∈ releasing', q'.root = q.root)
    (hpart : ∀ f callers, frames = f :: callers → ∀ n, Root.binding f.act n = d →
      (m'.store.root? d).isSome = true → ∃ q ∈ releasing', q.root = d)
    (hoff : ∀ g ∈ frames.drop 1, ∀ n, Root.binding g.act n ≠ d)
    (hs : (R.valuedAt m).StackAgrees m releasing frames) :
    (R.valuedAt m).StackAgrees m' releasing' frames := by
  cases frames with
  | nil => simp [Realized.StackAgrees]
  | cons f rest =>
    simp only [Realized.StackAgrees] at hs ⊢
    obtain ⟨hf, hrest⟩ := hs
    refine ⟨frameAgreesAt_release h hnr hev (hun f List.mem_cons_self) (fun q hq => by simp at hq) hrel
      (hpart f rest rfl) hf, ?_⟩
    exact suspendedAgree_release h hnr hev hun hdest rest [] f
      (fun g hg => List.mem_cons_of_mem _ hg) hoff (fun q hq => by simp at hq) List.mem_cons_self hrest

end Stacks

/-! ## The machine after a step -/

section Step
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- No frame of any strand of `m` reads the root `d`: every frame's references
and live bindings avoid it (`FrameUnread`), no place a frame saves for its
return is under it, and no frame but the running frame of strand `s` has a
binding at it. -/
structure RootUnheld (R : Realized C P Ty) (m : Machine P) (s : StrandId) (d : Root) : Prop where
  unread : ∀ t st, m.strand? t = some st → ∀ g ∈ st.frames, FrameUnread R m d g
  dests : ∀ t st, m.strand? t = some st → ∀ g ∈ st.frames, ∀ q ∈ g.dests, q.root ≠ d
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

/-- Every strand's frames agree after a step that consumes a root `d` that no
frame reads, and replaces the acting strand's pending releases by the ones it
still owes. -/
theorem allAgree_of_step {R : Realized C P Ty} {m m' : Machine P} {d : Root} {s : StrandId}
    {st X : Strand P}
    (hall : (R.valuedAt m).AllAgree m) (hst : m.strand? s = some st)
    (hstr : ∀ t st', m'.strand? t = some st' → ∃ a, m.strand? t = some a ∧ st' = if t = s then X else a)
    (hXf : X.frames = st.frames) (hrec : m'.record = m.record) (hend : m'.ended = m.ended)
    (h : Released d m.store m'.store) (hnr : NoRef d m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, Harmless d e)
    (hrel : ∀ q ∈ pendingPlaces st.pending, q.root = d ∨ ∃ q' ∈ pendingPlaces X.pending, q'.root = q.root)
    (hpart : ∀ f callers, st.frames = f :: callers → ∀ n, Root.binding f.act n = d →
      (m'.store.root? d).isSome = true → ∃ q ∈ pendingPlaces X.pending, q.root = d)
    (hu : RootUnheld R m s d) : (R.valuedAt m).AllAgree m' := by
  obtain ⟨hrecm, hall'⟩ := hall
  refine ⟨hrec.trans hrecm, fun hne t st' hst' => ?_⟩
  have hnem : m.ended = none := by rw [← hend]; exact hne
  obtain ⟨a, hma, hst''⟩ := hstr t st' hst'
  by_cases hts : t = s
  · rw [if_pos hts] at hst''
    subst hst''
    have hag := hall' hnem s st hst
    rw [hXf]
    refine stackAgrees_release h hnr hev (hu.unread s st hst) (hu.dests s st hst) hrel hpart ?_ hag
    have := hu.off s st hst
    rwa [if_pos rfl] at this
  · rw [if_neg hts] at hst''
    subst hst''
    have hag := hall' hnem t st' hma
    have hoff := hu.off t st' hma
    rw [if_neg hts] at hoff
    refine stackAgrees_release h hnr hev (hu.unread t st' hma) (hu.dests t st' hma)
      (fun q hq => Or.inr ⟨q, hq, rfl⟩) ?_ (fun g hg n => hoff g (List.mem_of_mem_drop hg) n) hag
    intro f callers hfr n hn _
    exact absurd hn (hoff f (by rw [hfr]; exact List.mem_cons_self) n)

end Step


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

/-- The step that ends an object's life, with no receiver. -/
theorem endOfLife_step_shape {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {o : ObjId} {tail : List Pending}
    (hstep : stepBy c env m s = some m') (hst : m.strand? s = some st)
    (hp : st.pending = Pending.endOfLife o none :: tail) :
    ∃ (m1 : Machine P) (pend : List Pending), endOfLife m s o none = .ok (m1, pend) ∧
      m' = commit (m1.setStrand { st with steps := st.steps + 1, pending := pend ++ tail }) [] := by
  obtain ⟨n, e, hs, hm'⟩ := stepBy_commit hstep
  obtain ⟨hend, ⟨st0, hst0, hc⟩, hx⟩ := stepStrand_next_shape hs
  have e0 : st0 = st := Option.some.inj (hst0.symm.trans hst)
  subst e0
  have hid : st0.id = s := strand?_id hst
  rw [stepStrand_pending hend hst hc hx hp] at hs
  cases hr : endOfLife m st0.id o none with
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
theorem allAgree_valuedAt {R : Realized C P Ty} {m : Machine P} (h : R.AllAgree m) :
    (R.valuedAt m).AllAgree m := by
  obtain ⟨hrec, h⟩ := h
  refine ⟨hrec, fun hne t st hst => ?_⟩
  have hag := h hne t st hst
  cases hfr : st.frames with
  | nil => simp [Realized.StackAgrees]
  | cons f rest =>
    rw [hfr] at hag
    simp only [Realized.StackAgrees] at hag ⊢
    exact ⟨(Realized.frameAgreesAt_valuedAt rfl rfl rfl).mpr hag.1,
      (Realized.suspendedAgree_valuedAt rfl rfl [] f rest (fun _ _ => rfl)).mpr hag.2⟩

/-- A release keeps every strand's frames in agreement when no frame reads the
root it consumes (`RootUnheld`, `NoRef`): the acting strand's running frame is
judged without the place it released and with the releases it still owes
(`hpart`: where the release consumes a part, another release under the same
root remains). The conclusion is under the valuation of the machine before
the step; `frameAgrees_of_capturesKept` carries it to the valuation of the
machine after. -/
theorem allAgree_release {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hnr : NoRef p.root m.store) (hpart : p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root)
    (hu : RootUnheld R m s p.root) : (R.valuedAt m).AllAgree m' := by
  obtain ⟨_, hall, hst, hstep, _⟩ := hfrom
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
    (fun t st' h => strand?_replace hX hext.strands (by rw [hm'] at h; exact h)) rfl
    (by rw [hm']; exact hext.record) (by rw [hm']; exact hext.ended)
    (by rw [hstore]; exact hR) hnr ⟨evs, by rw [hm']; exact htr, hevs⟩ ?_ ?_ hu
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
    | none => simp [hv]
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
theorem frameAgrees_valid {tc : TypeCells Ty} {val : Valuation} {s : Store} {trace trace' : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing releasing' : List Place}
    {a : AState Ty} {waiting : Option (String × Place)}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (valid : ∀ r, refValid trace r = true → refValid trace' r = true)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s trace' rt b act holes releasing' a waiting = true := by
  unfold frameAgrees at hag ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag ⊢
  obtain ⟨⟨⟨hA, hB⟩, hX⟩, hF⟩ := hag
  refine ⟨⟨⟨hA, ownersLive_mono hsub hB⟩, hX⟩, fun g hg => ?_⟩
  rcases hF g hg with hinv | hm
  · exact Or.inl hinv
  · right
    cases hr : s.root? (.binding act g.name) with
    | none => simp [hr] at hm
    | some held =>
      cases ht : held.targets with
      | none => simp [hr, ht] at hm
      | some ts =>
        simp only [hr, ht, Bool.and_eq_true, List.all_eq_true] at hm ⊢
        obtain ⟨⟨⟨hl, hp⟩, hrv⟩, hfit⟩ := hm
        exact ⟨⟨⟨hl, hp⟩, valid _ hrv⟩, hfit⟩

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
    {a : AState Ty} {waiting : Option (String × Place)}
    (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hev : ∃ evs : List Event, trace' = trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val s trace' rt b act holes releasing' a waiting = true :=
  frameAgrees_valid hsub (valid_inert hev) hag

theorem frameAgreesAt_inert {R : Realized C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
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

/-- The frames that wait keep agreeing when the store is as it was and every
valid reference stays valid. -/
theorem suspendedAgree_valid {R : Realized C P Ty} {m x y : Machine P} (hs : y.store = x.store)
    (valid : ∀ r, refValid x.trace r = true → refValid y.trace r = true) {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (above : Frame P),
      (R.valuedAt m).SuspendedAgree x frames holes above callers →
      (R.valuedAt m).SuspendedAgree y frames holes above callers := by
  intro callers
  induction callers with
  | nil => intro _ _ _; simp [Realized.SuspendedAgree]
  | cons g rest ih =>
    intro holes above hsa
    simp only [Realized.SuspendedAgree] at hsa ⊢
    obtain ⟨⟨fn, j, b, a, hn, hb, ha, hf⟩, hw, hp, hrest⟩ := hsa
    refine ⟨⟨fn, j, b, a, hn, hb, ha, ?_⟩, ?_, ?_, ih (holes ++ above.dests) g hrest⟩
    · rw [hs]
      exact frameAgrees_valid (fun _ hq => hq) valid hf
    · unfold Realized.WaitsHeldAt at hw ⊢
      rw [hs]
      exact hw
    · unfold Realized.PendingHeld at hp ⊢
      rw [hs]
      exact hp

theorem suspendedAgree_inert {R : Realized C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    {frames : List (Frame P)} (callers : List (Frame P)) (holes : List Place) (above : Frame P)
    (hsa : (R.valuedAt m).SuspendedAgree m frames holes above callers) :
    (R.valuedAt m).SuspendedAgree m' frames holes above callers :=
  suspendedAgree_valid hs (valid_inert hev) callers holes above hsa

theorem stackAgrees_inert {R : Realized C P Ty} {m m' : Machine P} (hs : m'.store = m.store)
    (hev : ∃ evs : List Event, m'.trace = m.trace ++ evs.toArray ∧ ∀ e ∈ evs, InertKind e.kind)
    {frames : List (Frame P)} {releasing releasing' : List Place} (hsub : ∀ q ∈ releasing, q ∈ releasing')
    (hag : (R.valuedAt m).StackAgrees m releasing frames) :
    (R.valuedAt m).StackAgrees m' releasing' frames := by
  cases frames with
  | nil => simp [Realized.StackAgrees]
  | cons f rest =>
    simp only [Realized.StackAgrees] at hag ⊢
    exact ⟨frameAgreesAt_inert hs hev hsub hag.1, suspendedAgree_inert hs hev rest [] f hag.2⟩

/-- The end of an object's life, with no receiver, keeps every strand's
frames in agreement: it changes no store, and what its strand owes grows by
the release of the object's root. -/
theorem allAgree_endOfLife {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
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
  · rw [if_pos hts] at hst''
    subst hst''
    refine stackAgrees_inert hstore hev ?_ (hall' hnem s st hst)
    intro q hq
    rw [hp, pendingPlaces_endOfLife] at hq
    show q ∈ pendingPlaces (pend ++ tail)
    rw [hpend, pendingPlaces_append]
    exact List.mem_append.mpr (Or.inr hq)
  · rw [if_neg hts] at hst''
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

/-- A frame's reference parameters' entry copies and argument temporaries
select nothing under `d`. -/
def ParamAvoid (d : Root) (s : Store) (act : ActId) (b : Body Ty) : Prop :=
  ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) →
    (b.inRow x = true → NamedAvoids d s act (entryName x)) ∧ NamedAvoids d s act (tempName "arg" i)

theorem paramAvoid_of_parameterRoots {d : Root} {s : Store} {act : ActId} {b : Body Ty}
    (hpar : ExitFacts.parameterRoots s act b)
    (hP : ∀ r, (ExitFacts.accessible act r ∧ ∀ y, r ≠ Root.binding act y) → r ≠ d) :
    ParamAvoid d s act b := by
  intro i x t hi
  refine ⟨fun _ held hheld => ?_, fun held hheld => ?_⟩
  · exact heldAvoids_of_rootsOf hP (fun ts hts =>
      hpar i x t hi (entryName x) List.mem_cons_self held ts hheld hts)
  · exact heldAvoids_of_rootsOf hP (fun ts hts =>
      hpar i x t hi (tempName "arg" i) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) held ts hheld hts)

theorem paramAvoid_of_states {d : Root} {s : Store} {act : ActId} {b : Body Ty} {a : AState Ty}
    {objects : List ObjId} (hf : ExitFacts.frameStatesHeld s objects act b a)
    (hQ : ∀ r, ExitFacts.stateHeld objects r → r ≠ d) : ParamAvoid d s act b := by
  obtain ⟨_, hpar⟩ := hf
  intro i x t hi
  obtain ⟨hin, htmp⟩ := hpar i x t hi
  exact ⟨fun hr held hheld => heldAvoids_of_rootsOf hQ (fun ts hts => hin hr held ts hheld hts),
    fun held hheld => heldAvoids_of_rootsOf hQ (fun ts hts => htmp held ts hheld hts)⟩

theorem holdersHeld_of_states {s : Store} {act : ActId} {b : Body Ty} {a : AState Ty}
    {objects : List ObjId} (hf : ExitFacts.frameStatesHeld s objects act b a) :
    ∀ h ∈ a.holders, h.invalid = none → ExitFacts.selectionHeld s objects act h.name := by
  obtain ⟨hh, _⟩ := hf
  exact hh

/-- A frame reads nothing of `d`, from the facts of its entry copies, its
holders and its live bindings, and the records of its holders. -/
theorem frameUnread_of_origins {R : Realized C P Ty} {m : Machine P} {d : Root} {g : Frame P}
    (hentN : ∀ y, Root.binding g.act (entryName y) ≠ d)
    (htmp : ∀ i, Root.binding g.act (tempName "arg" i) ≠ d)
    (hlive : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ∀ x ∈ a.live, Root.binding g.act x ≠ d)
    (hpar : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ParamAvoid d m.store g.act b)
    (hhold : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ∀ h ∈ a.holders, h.invalid = none → NamedAvoids d m.store g.act h.name)
    (hrecs : ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
      ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible g.act)) :
    FrameUnread R m d g := by
  refine ⟨hentN, htmp, fun fn j b a hn hb ha => ⟨hlive fn j b a hn hb ha, ?_, ?_,
    hhold fn j b a hn hb ha, ?_⟩⟩
  · intro x t hx hin
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact ((hpar fn j b a hn hb ha) i x t hi).1 hin
  · intro i x t hi
    exact ((hpar fn j b a hn hb ha) i x t hi).2
  · intro h hh hv held ts hheld hts i ts0 base0 hlb
    obtain ⟨_, hr2⟩ := hrecs fn j b a hn hb ha h hh hv
    obtain ⟨⟨i0, _, hlb0, _⟩, _⟩ := hr2 held ts hheld hts
    rw [hlb0] at hlb
    simp only [Option.some.injEq, Prod.mk.injEq] at hlb
    obtain ⟨-, rfl, rfl⟩ := hlb
    exact heldAvoids_roots (hhold fn j b a hn hb ha h hh hv held hheld) hts

/-- A frame that cannot reach `d` and has no binding at it reads nothing of
it, by the origins of its references (`ExitStackOrigins`). -/
theorem frameUnread_of_inaccessible {R : Realized C P Ty} {m : Machine P} {d : Root} {g : Frame P}
    (hacc : ¬ ExitFacts.accessible g.act d) (hoff : ∀ n, Root.binding g.act n ≠ d)
    (horig : ExitFacts.atFrame R g fun b a =>
      ExitFacts.parameterRoots m.store g.act b ∧
        ExitFacts.records m.store m.trace g.act a (ExitFacts.accessible g.act)) :
    FrameUnread R m d g :=
  frameUnread_of_origins (fun y => hoff _) (fun i => hoff _)
    (fun _ _ _ _ _ _ _ x _ => hoff x)
    (fun fn j b a hn hb ha => paramAvoid_of_parameterRoots (horig fn j b a hn hb ha).1
      (fun r hr h => hacc (h ▸ hr.1)))
    (fun fn j b a hn hb ha h hh hv held hheld =>
      heldAvoids_of_rootsOf (Q := ExitFacts.accessible g.act) (fun r hr h' => hacc (h' ▸ hr))
        (fun ts hts => (((horig fn j b a hn hb ha).2 h hh hv).2 held ts hheld hts).2))
    (fun fn j b a hn hb ha => (horig fn j b a hn hb ha).2)

/-- The running frame reads nothing of the binding a release of one of its
own bindings consumes (`ExitFacts.bindingRelease`). -/
theorem frameUnread_running_binding {R : Realized C P Ty} {m : Machine P} {f : Frame P} {x : String}
    (hne1 : ∀ y, x ≠ entryName y) (hne2 : ∀ i, x ≠ tempName "arg" i)
    (hat : ExitFacts.atFrame R f fun _ a => x ∉ a.live ∧ ∀ h ∈ a.holders, h.invalid = none →
      h.name ≠ x ∧ ∀ held ts, m.store.root? (.binding f.act h.name) = some held → held.targets = some ts →
        ExitFacts.rootsOf ts held.support (· ≠ Root.binding f.act x))
    (horig : ExitFacts.atFrame R f fun b a =>
      ExitFacts.parameterRoots m.store f.act b ∧
        ExitFacts.records m.store m.trace f.act a (ExitFacts.accessible f.act)) :
    FrameUnread R m (.binding f.act x) f :=
  frameUnread_of_origins (fun y h => hne1 y (Root.binding.inj h).2.symm)
    (fun i h => hne2 i (Root.binding.inj h).2.symm)
    (fun fn j b a hn hb ha y hy h =>
      (hat fn j b a hn hb ha).1 ((Root.binding.inj h).2 ▸ hy))
    (fun fn j b a hn hb ha => paramAvoid_of_parameterRoots (horig fn j b a hn hb ha).1
      (fun r hr h => hr.2 x h))
    (fun fn j b a hn hb ha h hh hv held hheld =>
      heldAvoids_of_rootsOf (Q := (· ≠ Root.binding f.act x)) (fun _ h => h)
        (fun ts hts => ((hat fn j b a hn hb ha).2 h hh hv).2 held ts hheld hts))
    (fun fn j b a hn hb ha => (horig fn j b a hn hb ha).2)

end Origins


section Unheld
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- No frame reads the binding that a release of a binding of the running
frame consumes (`bindingRelease`): the running frame by the release's own
facts, every other frame because its activation is another activation of
its strand and cannot reach this strand's bindings. -/
theorem rootUnheld_binding {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {p : Place} {tail : List Pending}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) (hfr : st.frames = f :: callers)
    (hbr : ExitFacts.bindingRelease R m.store f p tail) : RootUnheld R m s p.root := by
  obtain ⟨x, hx, hne1, hne2, _, hat⟩ := hbr
  rw [hx] at hat
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hst
  have hids : st.id = s := strand?_id hst
  have horder := StackOrder.activationOrder hreach hmem
  rw [hfr] at horder
  have hcallers : ∀ g ∈ callers, g.act.1 = f.act.1 ∧ g.act.2 < f.act.2 := (List.pairwise_cons.mp horder).1
  have hfid : f.act.1 = s :=
    (ExitHistory.frame_ids hreach hend hmem f (by rw [hfr]; exact List.mem_cons_self)).trans hids
  have hsame : ∀ t st', m.strand? t = some st' → t = s → st' = st := by
    intro t st' hst' hts
    rw [hts] at hst'
    exact Option.some.inj (hst'.symm.trans hst)
  have apart : ∀ t st', m.strand? t = some st' → ∀ g ∈ (if t = s then st'.frames.drop 1 else st'.frames),
      ¬ ExitFacts.accessible g.act p.root ∧ ∀ n, Root.binding g.act n ≠ p.root := by
    intro t st' hst' g hg
    rw [hx]
    by_cases hts : t = s
    · rw [if_pos hts, hsame t st' hst' hts, hfr] at hg
      have hg' : g ∈ callers := hg
      obtain ⟨he1, hlt⟩ := hcallers g hg'
      refine ⟨?_, ?_⟩
      · intro hacc
        obtain ⟨_, h2⟩ := hacc
        exact Nat.not_le_of_lt hlt h2
      · intro n h
        have := (Root.binding.inj h).1
        rw [this] at hlt
        exact Nat.lt_irrefl _ hlt
    · rw [if_neg hts] at hg
      have hmem' : st' ∈ m.strands := List.mem_of_find?_eq_some hst'
      have hid' : st'.id = t := strand?_id hst'
      have hgid := ExitHistory.frame_ids hreach hend hmem' g hg
      refine ⟨?_, ?_⟩
      · intro hacc
        obtain ⟨h1, _⟩ := hacc
        exact hts (hid'.symm.trans (hgid.symm.trans (h1.symm.trans hfid)))
      · intro n h
        have := (Root.binding.inj h).1
        exact hts (hid'.symm.trans (hgid.symm.trans ((congrArg Prod.fst this).trans hfid)))
  have hmemIf : ∀ (t : StrandId) (st' : Strand P) (g : Frame P),
      g ∈ (if t = s then st'.frames.drop 1 else st'.frames) → g ∈ st'.frames := by
    intro t st' g hg
    by_cases hts : t = s
    · rw [if_pos hts] at hg
      exact List.mem_of_mem_drop hg
    · rw [if_neg hts] at hg
      exact hg
  have unreadApart : ∀ t st', m.strand? t = some st' →
      ∀ g ∈ (if t = s then st'.frames.drop 1 else st'.frames), FrameUnread R m p.root g := by
    intro t st' hst' g hg
    obtain ⟨hacc, hoff⟩ := apart t st' hst' g hg
    exact frameUnread_of_inaccessible hacc hoff
      ((hO C P Ty R m t st' hreach hend hst').2.2 g (hmemIf t st' g hg))
  refine ⟨?_, ?_, fun t st' hst' g hg n => (apart t st' hst' g hg).2 n⟩
  · intro t st' hst' g hg
    by_cases hts : t = s
    · have e := hsame t st' hst' hts
      rw [e, hfr] at hg
      rcases List.mem_cons.mp hg with hgf | hgc
      · rw [hgf, hx]
        exact frameUnread_running_binding hne1 hne2 hat
          ((hO C P Ty R m s st hreach hend hst).2.2 f (by rw [hfr]; exact List.mem_cons_self))
      · exact unreadApart t st' hst' g (by rw [if_pos hts, e, hfr]; exact hgc)
    · exact unreadApart t st' hst' g (by rw [if_neg hts]; exact hg)
  · intro t st' hst' g hg q hq hqd
    have hmem' : st' ∈ m.strands := List.mem_of_find?_eq_some hst'
    obtain ⟨hacc, hnb⟩ := StackOrder.destsBelow hreach hmem' g hg q hq
    by_cases hts : t = s
    · have e := hsame t st' hst' hts
      rw [e, hfr] at hg
      rcases List.mem_cons.mp hg with hgf | hgc
      · rw [hgf] at hnb
        exact hnb x (hqd.trans hx)
      · exact (apart t st' hst' g (by rw [if_pos hts, e, hfr]; exact hgc)).1 (hqd ▸ hacc)
    · have hg' : g ∈ (if t = s then st'.frames.drop 1 else st'.frames) := by rw [if_neg hts]; exact hg
      exact (apart t st' hst' g hg').1 (hqd ▸ hacc)

/-- No frame reads a root no activation reaches and no binding is: the
frozen value or the word of an object. -/
theorem rootUnheld_inaccessible {R : Realized C P Ty} {m : Machine P} {s : StrandId} {d : Root}
    (hO : ExitStackOrigins) (hreach : R.Reached m) (hend : m.ended = none)
    (hacc : ∀ a, ¬ ExitFacts.accessible a d) (hnb : ∀ a n, Root.binding a n ≠ d) :
    RootUnheld R m s d where
  unread t st' hst' g hg :=
    frameUnread_of_inaccessible (hacc _) (fun n => hnb _ n)
      ((hO C P Ty R m t st' hreach hend hst').2.2 g hg)
  dests t st' hst' g hg q hq hqd :=
    hacc g.act
      (hqd ▸ (StackOrder.destsBelow hreach (List.mem_of_find?_eq_some hst') g hg q hq).1)
  off t st' hst' g _ n := hnb g.act n

/-- No frame reads the state of an object no strand holds: the references a
frame holds select only states its strand holds (`StateRootsHeld`). -/
theorem rootUnheld_state {R : Realized C P Ty} {m : Machine P} {s : StrandId} {o : ObjId}
    (hO : ExitStackOrigins) (hS : StateRootsHeld) (hreach : R.Reached m) (hend : m.ended = none)
    (hnh : ∀ t st', m.strand? t = some st' → o ∉ st'.holding) :
    RootUnheld R m s (.state o) where
  unread t st' hst' g hg := by
    have hSg := hS C P Ty R m t st' hreach hend hst' g hg
    have horig := (hO C P Ty R m t st' hreach hend hst').2.2 g hg
    have hQ : ∀ r, ExitFacts.stateHeld st'.holding r → r ≠ .state o :=
      fun r hr h => hnh t st' hst' (by rw [h] at hr; exact hr)
    refine frameUnread_of_origins (fun y h => nomatch h) (fun i h => nomatch h)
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
  off t st' hst' g _ n h := nomatch h

end Unheld

end ConsumeKeeps

/-! ## The statements -/

/-- A release keeps every strand's frames in agreement, under the valuation of
the machine before the step, when the place it consumes holds no reference,
no frame reads its root, and where it consumes a part the strand owes another
release under the same root (`ConsumeKeeps.allAgree_release`). -/
def ConsumeKeepsFrames : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    ConsumeKeeps.NoRef p.root m.store → (p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root) →
    ConsumeKeeps.RootUnheld R m s p.root → (R.valuedAt m).AllAgree m'

theorem consumeKeepsFrames : ConsumeKeepsFrames := by
  intro C P Ty _ _ R m m' s st p walk tail hfrom hp hnr hpart hu
  exact ConsumeKeeps.allAgree_release hfrom hp hnr hpart hu

/-- The release of a binding of the running frame, as `PendingHeadOrigin`
describes it, keeps every strand's frames in agreement, under the valuation of
the machine before the step; the place it consumes holds no reference. -/
def ReleaseOfBindingKeepsFrames : Prop :=
  ExitStackOrigins →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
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
  obtain ⟨x, hx, h1, h2, hpart, hat⟩ := hbr
  exact ConsumeKeeps.allAgree_release hfrom' hp hnr hpart
    (ConsumeKeeps.rootUnheld_binding hO hreach hend hst hfr ⟨x, hx, h1, h2, hpart, hat⟩)

/-- The root of an object whose release a strand owes first holds no
reference, and no frame reads it: the object's life has ended, no strand holds
it, and the frames select only the states their strands hold. -/
theorem ConsumeKeeps.object_unheld {C P Ty : Type} [Code C P] [DecidableEq Ty] (hO : ExitStackOrigins)
    (hS : StateRootsHeld) {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {walk : Owned → List ObjId} {tail : List Pending} (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st) {k : ObjKind} {o : ObjId}
    (hp : st.pending = Pending.release ⟨k.root o, []⟩ walk :: tail) :
    ConsumeKeeps.NoRef (k.root o) m.store ∧ ConsumeKeeps.RootUnheld R m s (k.root o) := by
  refine ⟨fun v hv =>
    StackOrder.object_owned hreach (show m.store.get? ⟨k.root o, []⟩ = some v from hv), ?_⟩
  cases k with
  | shared =>
    refine ConsumeKeeps.rootUnheld_state hO hS hreach hend ?_
    intro t st' hst' hh
    have hmemst : st ∈ m.strands := List.mem_of_find?_eq_some hst
    have hended := ExitHistory.pendingObjectsEnded hreach st hmemst
      (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [hp]; exact List.mem_cons_self) rfl
    obtain ⟨b, hb, hdead⟩ := hended
    obtain ⟨ob, hob, hlive⟩ :=
      statementObjectsLive_of_realizes hreach.1 m hreach.2.2.1 st' (List.mem_of_find?_eq_some hst') o (Or.inl hh)
    rw [hb] at hob
    have := Option.some.inj hob
    subst this
    rw [hdead] at hlive
    cases hlive
  | frozen =>
    exact ConsumeKeeps.rootUnheld_inaccessible hO hreach hend (fun a h => h) (fun a n h => nomatch h)
  | word =>
    exact ConsumeKeeps.rootUnheld_inaccessible hO hreach hend (fun a h => h) (fun a n h => nomatch h)

/-- The release of the root of an object keeps every strand's frames in
agreement, under the valuation of the machine before the step: the object's
life has ended, no strand holds it, and the frames select only the states
their strands hold (`StateRootsHeld`). -/
def ReleaseOfObjectKeepsFrames : Prop :=
  ExitStackOrigins → StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) → (R.valuedAt m).AllAgree m'

theorem releaseOfObjectKeepsFrames : ReleaseOfObjectKeepsFrames := by
  intro hO hS C P Ty _ _ R m m' s st p walk tail hfrom hp ⟨k, o, hpo⟩
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨n, e, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  subst hpo
  obtain ⟨hnr, hu⟩ := ConsumeKeeps.object_unheld hO hS hreach hend hst hp
  exact ConsumeKeeps.allAgree_release hfrom' hp hnr (fun h => absurd rfl h) hu

/-- The end of an object's life, which `PendingHeadOrigin` says has no
receiver, keeps every strand's frames in agreement, under the valuation of
the machine before the step. -/
def EndOfLifeKeepsFrames : Prop :=
  PendingHeadOrigin →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (o : ObjId) (r : Option Place) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.endOfLife o r :: tail → (R.valuedAt m).AllAgree m'

theorem endOfLifeKeepsFrames : EndOfLifeKeepsFrames := by
  intro hH C P Ty _ _ R m m' s st o r tail hfrom hp
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨n, e, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  have hr : r = none := hH C P Ty R m s st (Pending.endOfLife o r) tail hreach hend hst hp
  subst hr
  exact ConsumeKeeps.allAgree_endOfLife hfrom' hp

end Kernel
