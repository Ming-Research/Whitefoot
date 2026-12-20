import Whitefoot.OwnProofs.Interface

/-!
# What a strand's frames read of the store (#1586)

The frames of one strand read the store only at the bindings of their own
strand's activations, at named constants and at the objects the strand
holds (`Readable`). Two stores that agree there (`SameOn`) give every one of
the frame invariant's conditions the same answer. Nothing here mentions a
scope exit: a step that changes no root a strand reads keeps that strand's
frames in agreement, whatever the step is.
-/

namespace Kernel
namespace StrandLocal

/-- The roots the frames of the strand with identity `id` that holds the
objects `held` can read: bindings of activations of that strand, constants,
and the state of the held objects [SHARE-2, SHARE-3]. -/
def Readable (id : StrandId) (held : List ObjId) : Root → Prop
  | .binding a _ => a.1 = id
  | .constant _ => True
  | .state o => o ∈ held
  | .frozen _ => False
  | .word _ => False

/-- Two stores hold the same at every root `Z` names and have the same
activations at the bindings of those roots. -/
structure SameOn (Z : Root → Prop) (s s' : Store) : Prop where
  root : ∀ r, Z r → s'.root? r = s.root? r
  act : ∀ a n, Z (.binding a n) → (a ∈ s'.acts ↔ a ∈ s.acts)

variable {Z : Root → Prop} {s s' : Store}

theorem all_congr_of_mem {α : Type} {l l' : List α} {f g : α → Bool}
    (hm : ∀ x, x ∈ l' ↔ x ∈ l) (hfg : ∀ x ∈ l, g x = f x) : l'.all g = l.all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor
  · intro H x hx
    rw [← hfg x hx]
    exact H x ((hm x).mpr hx)
  · intro H x hx
    have hx' := (hm x).mp hx
    rw [hfg x hx']
    exact H x hx'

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

namespace SameOn

theorem get? (h : SameOn Z s s') {r : Root} (path : Path) (hr : Z r) :
    s'.get? ⟨r, path⟩ = s.get? ⟨r, path⟩ := by
  unfold Store.get?
  rw [h.root r hr]

theorem holds (h : SameOn Z s s') {r : Root} (path : Path) (hr : Z r) :
    s'.holds ⟨r, path⟩ = s.holds ⟨r, path⟩ := by
  unfold Store.holds
  rw [h.get? path hr]

theorem rootExists (h : SameOn Z s s') {r : Root} (hr : Z r) :
    s'.rootExists r = s.rootExists r := by
  cases r with
  | binding a n =>
    unfold Store.rootExists
    have e := h.act a n hr
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact e
  | state o => rfl
  | constant c => rfl
  | frozen o => rfl
  | word o => rfl

theorem placeExists (h : SameOn Z s s') {r : Root} (path : Path) (hr : Z r) :
    s'.placeExists ⟨r, path⟩ = s.placeExists ⟨r, path⟩ := by
  unfold Store.placeExists
  rw [h.rootExists hr]
  have hh : ∀ n, s'.holds ⟨r, path.take n⟩ = s.holds ⟨r, path.take n⟩ := fun n => h.holds _ hr
  simp only [hh, h.get? _ hr]

/-- The roots of an activation all of whose bindings are read. -/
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

theorem activationRoots (h : SameOn Z s s') (act : ActId) (hact : ∀ n, Z (.binding act n)) (r : Root) :
    r ∈ s'.activationRoots act ↔ r ∈ s.activationRoots act := by
  rw [mem_activationRoots, mem_activationRoots]
  constructor
  · rintro ⟨n, rfl, hs⟩
    refine ⟨n, rfl, ?_⟩
    rw [← h.root _ (hact n)]
    exact hs
  · rintro ⟨n, rfl, hs⟩
    refine ⟨n, rfl, ?_⟩
    rw [h.root _ (hact n)]
    exact hs

/-- A condition on every root of the store that only the roots `Z` names can
fail reads the same in two stores that agree on `Z` and have distinct roots. -/
theorem all_roots (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup) (nd' : (s'.roots.map (·.1)).Nodup)
    (f : Root × Held → Bool) (hf : ∀ x, ¬ Z x.1 → f x = true) :
    s'.roots.all f = s.roots.all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor
  · intro H x hx
    by_cases hz : Z x.1
    · have hr : s.root? x.1 = some x.2 := Store.root?_of_mem nd hx
      have hr' : s'.root? x.1 = some x.2 := by rw [h.root _ hz]; exact hr
      exact H x (mem_of_root? hr')
    · exact hf x hz
  · intro H x hx
    by_cases hz : Z x.1
    · have hr' : s'.root? x.1 = some x.2 := Store.root?_of_mem nd' hx
      have hr : s.root? x.1 = some x.2 := by rw [← h.root _ hz]; exact hr'
      exact H x (mem_of_root? hr)
    · exact hf x hz

end SameOn

/-! ## What a frame's references select -/

/-- A held value whose selection lies under roots `Z` names. -/
def HeldIn (Z : Root → Prop) : Held → Prop
  | .owned _ => True
  | .ref p => Z p.root
  | .range b es => Z b.root ∧ ∀ q ∈ es, Z q.root

/-- A selection under roots `Z` names. -/
def SelIn (Z : Root → Prop) : Option Sel → Prop
  | some (.one q) => Z q.root
  | some (.elems _ es) => ∀ q ∈ es, Z q.root
  | none => True

/-- Whatever binding `x` of activation `act` holds in `s` selects under `Z`. -/
def NamedIn (Z : Root → Prop) (s : Store) (act : ActId) (x : String) : Prop :=
  ∀ held, s.root? (.binding act x) = some held → HeldIn Z held

theorem selIn_sel? {held : Held} (h : HeldIn Z held) : SelIn Z held.sel? := by
  cases held with
  | owned v => exact trivial
  | ref p => exact h
  | range b es => exact h.2

theorem selIn_rootSel_refParam {act : ActId} {x : String} (hn : NamedIn Z s act (entryName x)) :
    SelIn Z (rootSel s act (.refParam x)) := by
  unfold rootSel
  cases hr : s.root? (.binding act (entryName x)) with
  | none => exact trivial
  | some held =>
    have hh := hn held hr
    cases held with
    | owned v => exact trivial
    | ref p => exact hh
    | range b es => exact hh.2

variable {Ty : Type} [DecidableEq Ty]

/-! ## Values of the right shape -/

theorem holdsFitExcept_congr (h : SameOn Z s s') {tc : TypeCells Ty} {t : Ty} {q : Place}
    {holes : List Place} (hq : Z q.root) :
    holdsFitExcept tc s' t q holes = holdsFitExcept tc s t q holes := by
  obtain ⟨r, path⟩ := q
  unfold holdsFitExcept
  simp only [h.get? path hq]

theorem selFitsExcept_congr (h : SameOn Z s s') {tc : TypeCells Ty} {t : Ty} {holes : List Place}
    {o : Option Sel} (ho : SelIn Z o) :
    selFitsExcept tc s' holes t o = selFitsExcept tc s holes t o := by
  cases o with
  | none => rfl
  | some sel =>
    cases sel with
    | one q =>
      unfold selFitsExcept
      exact holdsFitExcept_congr h ho
    | elems b es =>
      unfold selFitsExcept
      cases tc.rangeElem? t with
      | none => rfl
      | some e =>
        apply all_congr_of_mem (fun _ => Iff.rfl)
        intro q hq
        exact holdsFitExcept_congr h (ho q hq)

theorem liveFit_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} {a : AState Ty} (hact : ∀ n, Z (.binding act n)) :
    liveFit tc s' b act holes a = liveFit tc s b act holes a := by
  unfold liveFit
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro x _
  cases hd : b.decl? x with
  | none => rfl
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m with
    | own => exact holdsFitExcept_congr h (hact x)
    | ref => rfl

theorem entryTargetsFit_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} (hact : ∀ n, Z (.binding act n))
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x)) :
    entryTargetsFit tc s' b act holes = entryTargetsFit tc s b act holes := by
  unfold entryTargetsFit
  apply all_congr_of_mem (fun _ => Iff.rfl)
  rintro ⟨x, t, m⟩ hm
  cases m with
  | own => rfl
  | ref =>
    cases hin : b.inRow x with
    | false => simp
    | true =>
      have hroot : rootSel s' act (.refParam x) = rootSel s act (.refParam x) := by
        unfold rootSel
        rw [h.root _ (hact _)]
      have hsel := selIn_rootSel_refParam (hent x t hm hin)
      simp only [hroot, selFitsExcept_congr h hsel]

theorem temporariesFit_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} (hact : ∀ n, Z (.binding act n))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedIn Z s act (tempName "arg" i)) :
    temporariesFit tc s' b act holes = temporariesFit tc s b act holes := by
  unfold temporariesFit
  apply all_congr_of_mem (h.activationRoots act hact)
  intro r hr
  obtain ⟨n, rfl, _⟩ := (SameOn.mem_activationRoots s act r).mp hr
  simp only [h.root _ (hact n)]
  cases hrt : s.root? (.binding act n) with
  | none => simp
  | some held =>
    cases hfi : (List.range b.params.length).find? (fun i => tempName "arg" i == n) with
    | none => simp
    | some i =>
      have hn : tempName "arg" i = n := beq_iff_eq.mp (List.find?_some hfi)
      cases held with
      | owned v =>
        cases hp : b.params[i]? with
        | none => simp
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp [holdsFitExcept_congr h (hact n)]
          | ref => simp
      | ref q =>
        cases hp : b.params[i]? with
        | none => simp
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp
          | ref =>
            have hh := htemp i x t hp
            rw [hn] at hh
            have hq := hh _ hrt
            simp [selFitsExcept_congr h (selIn_sel? hq)]
      | range b' es =>
        cases hp : b.params[i]? with
        | none => simp
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp
          | ref =>
            have hh := htemp i x t hp
            rw [hn] at hh
            have hq := hh _ hrt
            simp [selFitsExcept_congr h (selIn_sel? hq)]

end StrandLocal
end Kernel
