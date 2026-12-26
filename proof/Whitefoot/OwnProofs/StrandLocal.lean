import Whitefoot.OwnProofs.ReachRoots
import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.Joins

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

theorem refl (s : Store) : SameOn Z s s := ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem trans {s'' : Store} (h1 : SameOn Z s s') (h2 : SameOn Z s' s'') : SameOn Z s s'' :=
  ⟨fun r hr => (h2.root r hr).trans (h1.root r hr),
   fun a n hn => (h2.act a n hn).trans (h1.act a n hn)⟩

end SameOn

/-! ## What a frame's references select -/

/-- A held value whose selection, and each key set it depends on, lies under
roots `Z` names. -/
def HeldIn (Z : Root → Prop) : Held → Prop
  | .owned _ => True
  | .ref p ks => Z p.root ∧ ∀ q ∈ ks, Z q.root
  | .range b es ks => (Z b.root ∧ ∀ q ∈ es, Z q.root) ∧ ∀ q ∈ ks, Z q.root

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
  | ref p => exact h.1
  | range b es => exact h.1.2

theorem selIn_places {sel : Sel} (h : SelIn Z (some sel)) : ∀ q ∈ sel.places, Z q.root := by
  cases sel with
  | one p => intro q hq; exact List.mem_singleton.mp hq ▸ h
  | elems b es => exact h

theorem heldIn_selectors {held : Held} (h : HeldIn Z held) : ∀ q ∈ held.selectors, Z q.root := by
  cases held with
  | owned v => intro q hq; simp [Held.selectors] at hq
  | ref p ks => exact h.2
  | range b es ks => exact h.2

theorem selectorRootsLive_congr (h : SameOn Z s s') {held : Held} (hk : ∀ q ∈ held.selectors, Z q.root) :
    selectorRootsLive s' held = selectorRootsLive s held :=
  selectorRootsLive_same fun q hq => h.get? q.path (hk q hq)

theorem rootSel_refParam (st : Store) (act : ActId) (x : String) :
    rootSel st act (.refParam x) =
      (match st.root? (.binding act (entryName x)) with
       | some (.ref p _) => some (Sel.one p)
       | some (.range b es _) => some (Sel.elems b es)
       | _ => none) := rfl

theorem selIn_rootSel_refParam {act : ActId} {x : String} (hn : NamedIn Z s act (entryName x)) :
    SelIn Z (rootSel s act (.refParam x)) := by
  rw [rootSel_refParam]
  cases hr : s.root? (.binding act (entryName x)) with
  | none => exact trivial
  | some held =>
    have hh := hn held hr
    cases held with
    | owned v => exact trivial
    | ref p => exact hh.1
    | range b es => exact hh.1.2

/-- Each binding of `act` is a root `Z` names, or holds no reference in either
store: what a condition that reads only the references `act`'s bindings hold
needs. A consumed root that is a binding with no reference is such a binding. -/
def BindRead (Z : Root → Prop) (s s' : Store) (act : ActId) : Prop :=
  ∀ n, Z (.binding act n) ∨
    ((∀ v, s.root? (.binding act n) = some v → v.targets = none) ∧
      ∀ v, s'.root? (.binding act n) = some v → v.targets = none)

theorem BindRead.of_all {act : ActId} (h : ∀ n, Z (.binding act n)) : BindRead Z s s' act :=
  fun n => Or.inl (h n)

theorem noRef_ne_ref {o : Option Held} (h : ∀ v, o = some v → v.targets = none) (q : Place) :
    (o == some (.ref q)) = false := by
  cases o with
  | none => rfl
  | some v =>
    cases v with
    | owned x => simp
    | ref x => have := h _ rfl; simp [Held.targets] at this
    | range b es => have := h _ rfl; simp [Held.targets] at this

theorem rootSel_refParam_noRef {st : Store} {act : ActId} {x : String}
    (h : ∀ v, st.root? (.binding act (entryName x)) = some v → v.targets = none) :
    rootSel st act (.refParam x) = none := by
  rw [rootSel_refParam]
  cases hr : st.root? (.binding act (entryName x)) with
  | none => rfl
  | some v =>
    cases v with
    | owned o => rfl
    | ref p => have := h _ hr; simp [Held.targets] at this
    | range b es => have := h _ hr; simp [Held.targets] at this

theorem rootSel_state_noRef {st : Store} {act : ActId} {x : String}
    (h : ∀ v, st.root? (.binding act x) = some v → v.targets = none) :
    rootSel st act (.state x) = none := by
  simp only [rootSel]
  cases hr : st.root? (.binding act x) with
  | none => rfl
  | some v =>
    cases v with
    | owned o => rfl
    | ref p => have := h _ hr; simp [Held.targets] at this
    | range b es => have := h _ hr; simp [Held.targets] at this

theorem rootSel_same (h : SameOn Z s s') {act : ActId} (hact : BindRead Z s s' act) (r : SRoot) :
    rootSel s' act r = rootSel s act r := by
  cases r with
  | binding x => rfl
  | constant c => rfl
  | refParam x =>
    rcases hact (entryName x) with hz | ⟨p, p'⟩
    · simp only [rootSel, h.root _ hz]
    · rw [rootSel_refParam_noRef p', rootSel_refParam_noRef p]
  | state x =>
    rcases hact x with hz | ⟨p, p'⟩
    · simp only [rootSel, h.root _ hz]
    · rw [rootSel_state_noRef p', rootSel_state_noRef p]

variable {Ty : Type} [DecidableEq Ty]

/-! ## Values of the right shape -/

omit [DecidableEq Ty] in
theorem holdsFitExcept_congr (h : SameOn Z s s') {tc : TypeCells Ty} {t : Ty} {q : Place}
    {holes : List Place} (hq : Z q.root) :
    holdsFitExcept tc s' t q holes = holdsFitExcept tc s t q holes :=
  holdsFitExcept_same (h.get? q.path hq)

omit [DecidableEq Ty] in
theorem selFitsExcept_congr (h : SameOn Z s s') {tc : TypeCells Ty} {t : Ty} {holes : List Place}
    {o : Option Sel} (ho : SelIn Z o) :
    selFitsExcept tc s' holes t o = selFitsExcept tc s holes t o := by
  cases o with
  | none => rfl
  | some sel => exact selFitsExcept_same fun q hq => h.get? q.path (selIn_places ho q hq)

omit [DecidableEq Ty] in
theorem liveFit_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} {a : AState Ty} (hlive : ∀ x ∈ a.live, Z (.binding act x)) :
    liveFit tc s' b act holes a = liveFit tc s b act holes a := by
  unfold liveFit
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro x hx
  cases hd : b.decl? x with
  | none => rfl
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m with
    | own => exact holdsFitExcept_congr h (hlive x hx)
    | ref => rfl

omit [DecidableEq Ty] in
theorem entryTargetsFit_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} (hact : BindRead Z s s' act)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x)) :
    entryTargetsFit tc s' b act holes = entryTargetsFit tc s b act holes := by
  unfold entryTargetsFit
  apply all_congr_of_mem (fun _ => Iff.rfl)
  rintro ⟨x, t, m⟩ hm
  cases m with
  | own => rfl
  | ref =>
    by_cases hin : b.inRow x = true
    · have hsel := selIn_rootSel_refParam (hent x t hm hin)
      simp only [hin, rootSel_same h hact, selFitsExcept_congr h hsel]
    · have hf : b.inRow x = false := by simpa using hin
      simp [hf]

omit [DecidableEq Ty] in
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
      have hs := List.find?_some hfi
      have hn : tempName "arg" i = n := beq_iff_eq.mp hs
      cases held with
      | owned v =>
        cases hp : b.params[i]? with
        | none => simp [hp]
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp [hp, holdsFitExcept_congr (q := Place.binding act n) h (hact n)]
          | ref => simp [hp]
      | ref q =>
        cases hp : b.params[i]? with
        | none => simp [hp]
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp [hp]
          | ref =>
            have hh := htemp i x t hp
            rw [hn] at hh
            have hq := hh _ hrt
            simp [hp, selFitsExcept_congr h (selIn_sel? hq), selectorRootsLive_congr h (heldIn_selectors hq)]
      | range b' es =>
        cases hp : b.params[i]? with
        | none => simp [hp]
        | some p =>
          obtain ⟨x, t, m⟩ := p
          cases m with
          | own => simp [hp]
          | ref =>
            have hh := htemp i x t hp
            rw [hn] at hh
            have hq := hh _ hrt
            simp [hp, selFitsExcept_congr h (selIn_sel? hq), selectorRootsLive_congr h (heldIn_selectors hq)]

omit [DecidableEq Ty] in
theorem fitsIn_congr (h : SameOn Z s s') {tc : TypeCells Ty} {b : Body Ty} {act : ActId}
    {holes : List Place} {a : AState Ty} (hact : ∀ n, Z (.binding act n))
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedIn Z s act (tempName "arg" i)) :
    fitsIn tc s' b act holes a = fitsIn tc s b act holes a := by
  unfold fitsIn
  rw [liveFit_congr h (fun x _ => hact x), entryTargetsFit_congr h (.of_all hact) hent,
    temporariesFit_congr h hact htemp]

/-! ## Owners and apart entries -/

omit [DecidableEq Ty] in
theorem ownersLive_congr (h : SameOn Z s s') {b : Body Ty} {act : ActId} {holes releasing : List Place}
    {a : AState Ty} (hact : ∀ n, Z (.binding act n)) :
    ownersLive s' b act holes releasing a = ownersLive s b act holes releasing a := by
  unfold ownersLive
  congr 1
  · apply all_congr_of_mem (h.activationRoots act hact)
    intro r hr
    obtain ⟨n, rfl, _⟩ := (SameOn.mem_activationRoots s act r).mp hr
    simp only [h.root _ (hact n)]
  · apply all_congr_of_mem (fun _ => Iff.rfl)
    intro q _
    obtain ⟨r, path⟩ := q
    rcases r with ⟨a', n⟩ | o | c | o | o
    · by_cases ha : a' = act
      · subst ha
        simp only [h.get? path (hact n)]
      · have hb : (a' != act) = true := by simpa using ha
        simp only [hb, Bool.true_or]
    all_goals rfl

omit [DecidableEq Ty] in
/-- A name among a parameter's entry and temporary bindings is one of those. -/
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

omit [DecidableEq Ty] in
/-- The row places a frame's entries hold are read from the entry and temporary
bindings of its parameters only. -/
theorem rowsApartHeld_congr (h : SameOn Z s s') {b : Body Ty} {act : ActId}
    (hact : ∀ n, ((∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i) → Z (.binding act n)) :
    rowsApartHeld s' b act = rowsApartHeld s b act := by
  simp only [rowsApartHeld]
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro e _
  congr 1
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro e' _
  congr 1
  apply all_congr_of_mem (fun _ => Iff.rfl)
  rintro ⟨n1, n2⟩ hp
  have hp' := List.of_mem_zip hp
  have h1 := h.root _ (hact n1 (mem_roots_name hp'.1))
  have h2 := h.root _ (hact n2 (mem_roots_name hp'.2))
  simp only [h1, h2]

/-! ## Typed positions -/

omit [DecidableEq Ty] in
theorem typeUnder_congr (h : SameOn Z s s') {tc : TypeCells Ty} {t : Ty} {a q : Place}
    (ha : Z a.root) : typeUnder tc s' t a q = typeUnder tc s t a q := by
  unfold typeUnder
  obtain ⟨r, path⟩ := a
  simp only [h.get? path ha]

theorem typedAt_root (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty} {want : Ty}
    {q : Place} {r : Root} (hz : Z r) :
    (match rt r with
     | some t => typeUnder tc s' t ⟨r, []⟩ q == some want
     | none => r.isFrozen) =
    (match rt r with
     | some t => typeUnder tc s t ⟨r, []⟩ q == some want
     | none => r.isFrozen) := by
  cases hrt : rt r with
  | none => rfl
  | some t => simp only [typeUnder_congr h (a := ⟨r, []⟩) hz]

theorem typedAt_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty} {want : Ty}
    {q : Place} (hq : Z q.root) : typedAt tc s' rt want q = typedAt tc s rt want q := by
  unfold typedAt
  rcases hr : q.root with ⟨a, n⟩ | o | c | o | o
  · rw [hr] at hq
    exact typedAt_root h hq
  · rw [hr] at hq
    exact typedAt_root h hq
  · rfl
  · first
    | rfl
    | (rw [hr] at hq
       exact typedAt_root h hq)
  · rw [hr] at hq
    exact typedAt_root h hq

theorem bindingTyped_noRef {tc : TypeCells Ty} {st : Store} {rt : Root → Option Ty} {act : ActId}
    {t : Ty} {x : String} (h : ∀ v, st.root? (.binding act x) = some v → v.targets = none) :
    bindingTyped tc st rt act t x = true := by
  unfold bindingTyped
  cases hr : st.root? (.binding act x) with
  | none => rfl
  | some v =>
    cases v with
    | owned o => rfl
    | ref p => have := h _ hr; simp [Held.targets] at this
    | range b es => have := h _ hr; simp [Held.targets] at this

theorem bindingTyped_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty}
    {act : ActId} {t : Ty} {x : String} (hact : BindRead Z s s' act) (hn : NamedIn Z s act x) :
    bindingTyped tc s' rt act t x = bindingTyped tc s rt act t x := by
  rcases hact x with hz | ⟨p, p'⟩
  · unfold bindingTyped
    rw [h.root _ hz]
    cases hr : s.root? (.binding act x) with
    | none => rfl
    | some held =>
      have hh := hn held hr
      cases held with
      | owned v => rfl
      | ref q => exact typedAt_congr h hh.1
      | range b es =>
        cases tc.elem t with
        | none => rfl
        | some e =>
          apply all_congr_of_mem (fun _ => Iff.rfl)
          intro q hq
          exact typedAt_congr h (hh.1.2 q hq)
  · rw [bindingTyped_noRef p', bindingTyped_noRef p]

theorem bindingWord_same (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty}
    {act : ActId} {t : Ty} {x : String} (hact : BindRead Z s s' act) (hn : NamedIn Z s act x) :
    bindingWord tc s' rt act t x = bindingWord tc s rt act t x := by
  rcases hact x with hz | ⟨p, p'⟩
  · exact bindingWord_congr (h.root _ hz) fun q ks held => ⟨rfl, h.get? [] (hn _ held).1⟩
  · have none {st : Store} (np : ∀ v, st.root? (.binding act x) = some v → v.targets = none) :
        bindingWord tc st rt act t x = false := by
      apply Bool.eq_false_iff.mpr
      intro word
      obtain ⟨q, ks, held, _⟩ := bindingWord_iff.mp word
      have := np _ held
      simp [Held.targets] at this
    rw [none p', none p]

theorem argTyped_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty} {b : Body Ty}
    {act : ActId} {y : String} {t : Ty} {x : String} (hact : BindRead Z s s' act) (hn : NamedIn Z s act x) :
    argTyped tc s' rt b act y t x = argTyped tc s rt b act y t x := by
  unfold argTyped
  rw [bindingTyped_congr h hact hn, bindingWord_same h hact hn]

theorem entriesTyped_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} (hact : BindRead Z s s' act)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedIn Z s act (tempName "arg" i)) :
    entriesTyped tc s' rt b act = entriesTyped tc s rt b act := by
  unfold entriesTyped
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro k _
  cases hp : b.params[k]? with
  | none => rfl
  | some p =>
    obtain ⟨x, t, m⟩ := p
    cases m with
    | own => rfl
    | ref =>
      have hmem : (x, t, BindMode.ref) ∈ b.params := List.mem_of_getElem? hp
      have htk := argTyped_congr (tc := tc) (rt := rt) (b := b) (y := x) (t := t) h hact (htemp k x t hp)
      cases hin : b.inRow x with
      | false => simp [hin, htk]
      | true =>
        simp [hin, htk, argTyped_congr (tc := tc) (rt := rt) (b := b) (y := x) (t := t) h hact (hent x t hmem hin)]

theorem holderTyped_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {g : Holder Ty} (hact : BindRead Z s s' act)
    (hn : NamedIn Z s act g.name) :
    holderTyped tc s' rt b act g = holderTyped tc s rt b act g := by
  unfold holderTyped
  cases hd : b.decl? g.name with
  | none => rfl
  | some d =>
    obtain ⟨t, m⟩ := d
    cases m with
    | own => rfl
    | ref =>
      show (_ || (_ && _)) = (_ || (_ && _))
      rw [bindingTyped_congr h hact hn, bindingWord_same h hact hn]

theorem refsTyped_congr (h : SameOn Z s s') {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {a : AState Ty} (hact : BindRead Z s s' act)
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedIn Z s act (tempName "arg" i))
    (hholder : ∀ g ∈ a.holders, g.invalid = none → NamedIn Z s act g.name) :
    refsTyped tc s' rt b act a = refsTyped tc s rt b act a := by
  unfold refsTyped
  rw [entriesTyped_congr h hact hent htemp]
  congr 1
  apply all_congr_of_mem (fun _ => Iff.rfl)
  intro g hg
  cases hv : g.invalid with
  | some _ => simp
  | none => simp [holderTyped_congr h hact (hholder g hg hv)]

/-! ## Well-formed references -/

theorem passedRefsOutside_congr (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup)
    (nd' : (s'.roots.map (·.1)).Nodup) {act : ActId} (hact : ∀ n, Z (.binding act n)) :
    passedRefsOutside s' act = passedRefsOutside s act := by
  unfold passedRefsOutside
  apply h.all_roots nd nd'
  rintro ⟨r, v⟩ hz
  rcases r with ⟨a', n⟩ | o | c | o | o
  · have hne : a' ≠ act := fun e => hz (by subst e; exact hact n)
    simp [passedOutside, hne]
  all_goals rfl

theorem noPreparedRefs_congr (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup)
    (nd' : (s'.roots.map (·.1)).Nodup) {act : ActId} (hact : ∀ n, Z (.binding act n)) :
    noPreparedRefs s' act = noPreparedRefs s act := by
  unfold noPreparedRefs
  apply h.all_roots nd nd'
  rintro ⟨r, v⟩ hz
  rcases r with ⟨a', n⟩ | o | c | o | o
  · have hne : a' ≠ act := fun e => hz (by subst e; exact hact n)
    simp [hne]
  all_goals rfl

theorem heldWellFormed_congr (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup)
    (nd' : (s'.roots.map (·.1)).Nodup) {act : ActId} (hact : ∀ n, Z (.binding act n))
    (hr : rangesWellFormed s' = rangesWellFormed s) :
    heldWellFormed s' act = heldWellFormed s act := by
  unfold heldWellFormed
  rw [passedRefsOutside_congr h nd nd' hact, hr]

/-! ## The trace -/

/-- An event that binds no reference into a root `Z` names and ends no
reference through one: a write or consumption of a place elsewhere, roots leaving scope
elsewhere, and the completion of a statement on another object. -/
def EvApart (Z : Root → Prop) (e : Event) : Prop :=
  (∀ q ts b, e.kind = .refBind q ts b → ¬ Z q) ∧
  (∀ a, e.kind = .access a → a.kind ≠ .read → ¬ Z a.place.root) ∧
  (∀ rs, e.kind = .scopeEnd rs → ∀ x ∈ rs, ¬ Z x) ∧
  (∀ o, e.kind = .atomicEnd o → ¬ Z (.state o))

theorem any_eq_false_of {α : Type} {l : List α} {p : α → Bool} (h : ∀ x ∈ l, p x = false) :
    l.any p = false := by
  cases hc : l.any p with
  | false => rfl
  | true =>
    obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp hc
    rw [h x hx] at hpx
    cases hpx

theorem covers_false {p q : Place} (h : q.root ≠ p.root) : p.covers q = false := by
  unfold Place.covers
  rw [beq_false_of_ne h]
  rfl

/-- What an invalidating event reaches lies outside the roots `Z` names. -/
def InvApart (Z : Root → Prop) : InvEv Place Root → Prop
  | .write w => ¬ Z w.root
  | .consume c => ¬ Z c.root
  | .scopeEnd rs => ∀ x ∈ rs, ¬ Z x
  | .other _ => False

theorem ok_of_invApart {Z : Root → Prop} {ev : InvEv Place Root} (hev : InvApart Z ev)
    {ts : List Place} {base : RefSupport} {r : Root} (hts : ∀ q ∈ ts, Z q.root)
    (hbs : ∀ q ∈ base.places, Z q.root) (hr : Z r) :
    ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
      (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false := by
  have hbase : ∀ f : Place → Bool, (∀ q, Z q.root → f q = false) → base.places.any f = false :=
    fun f hf => any_eq_false_of (fun q hq => hf q (hbs q hq))
  have hts' : ∀ f : Place → Bool, (∀ q, Z q.root → f q = false) → ts.any f = false :=
    fun f hf => any_eq_false_of (fun q hq => hf q (hts q hq))
  cases ev with
  | write w =>
    refine ⟨hts' _ (fun q hq => ?_), ?_, rfl⟩
    rotate_left
    · show base.places.any (rangePathEnds (.write w)) = false
      refine hbase _ (fun q hq => ?_)
      simp [rangePathEnds, invalidates, rangePathRel, covers_false (fun e : q.root = w.root => hev (e ▸ hq))]
    · have hne : w.root ≠ q.root := fun e => hev (by rw [e]; exact hq)
      simp [invalidates, machineRel, hne]
  | consume c =>
    refine ⟨hts' _ (fun q hq => ?_), ?_, rfl⟩
    · simp [invalidates, machineRel, covers_false (fun e : q.root = c.root => hev (e ▸ hq))]
    · show base.places.any (rangePathEnds (.consume c)) = false
      refine hbase _ (fun q hq => ?_)
      simp [rangePathEnds, invalidates, rangePathRel, covers_false (fun e : q.root = c.root => hev (e ▸ hq))]
  | scopeEnd rs =>
    refine ⟨hts' _ (fun q hq => ?_), ?_, ?_⟩
    · show rs.any (fun x => q.root == x) = false
      exact any_eq_false_of (fun x hx => beq_false_of_ne (fun e => hev x hx (by rw [← e]; exact hq)))
    · show base.places.any (rangePathEnds (.scopeEnd rs)) = false
      refine hbase _ (fun q hq => ?_)
      show rs.any (fun x => q.root == x) = false
      exact any_eq_false_of (fun x hx => beq_false_of_ne (fun e => hev x hx (by rw [← e]; exact hq)))
    · show rs.contains r = false
      cases hc : rs.contains r with
      | false => rfl
      | true => exact absurd hr (hev r (List.contains_iff_mem.mp hc))
  | other hit => exact hev.elim

theorem invApart_of_apart {Z : Root → Prop} {e : Event} (he : EvApart Z e) {ev : InvEv Place Root}
    (hev : invEvOf (fun _ => none) e = some ev) : InvApart Z ev := by
  unfold invEvOf at hev
  split at hev
  · rename_i a hk
    have hz := he.2.1 a hk
    split at hev
    · rename_i hak
      cases hev
      exact hz (by rw [hak]; decide)
    · rename_i hak
      split at hev
      · cases hev
        exact hz (by rw [hak]; decide)
      · cases hev
        exact hz (by rw [hak]; decide)
    · simp at hev
  · rename_i rs hk
    cases hev
    exact he.2.2.1 rs hk
  · simp at hev

/-- An event apart from the roots `Z` names completes no statement that a
reference through them was formed under. -/
theorem calm_of_apart {Z : Root → Prop} {e : Event} (he : EvApart Z e) {ts : List Place} {base : RefSupport}
    (r : Root) (hts : ∀ q ∈ ts, Z q.root) (hbs : ∀ q ∈ base.places, Z q.root) :
    completesState r ts base e = false := by
  unfold completesState
  split
  · rename_i o kind
    have none : ((ts ++ base.places).any fun q => q.root == .state o) = false :=
      any_eq_false_of fun q hq => beq_false_of_ne fun same => he.2.2.2 o kind (by
        rw [← same]
        exact (List.mem_append.mp hq).elim (hts q) (hbs q))
    rw [none, Bool.and_false]
  · rfl

/-- Events that no root `Z` names binds or ends keep a reference through
roots `Z` names valid, and its last binding where it is. -/
theorem valid_extend {Z : Root → Prop} {r : Root} {ts : List Place} {base : RefSupport}
    (hts : ∀ q ∈ ts, Z q.root) (hbs : ∀ q ∈ base.places, Z q.root) (hr : Z r) :
    ∀ (new : List Event) {t : History} {i : Nat}, lastBind t r = some (i, ts, base) →
      refValid t r = true → (∀ e ∈ new, EvApart Z e) →
      lastBind (t ++ new.toArray) r = some (i, ts, base) ∧ refValid (t ++ new.toArray) r = true := by
  intro new
  induction new with
  | nil => intro t i hb hv _; simpa using ⟨hb, hv⟩
  | cons e es ih =>
    intro t i hb hv hall
    have he := hall e (List.mem_cons_self ..)
    have same : lastBind (t.push e) r = lastBind t r := by
      rw [Creation.last_push]
      split
      · rename_i q ts' b' hk
        have hq : (q == r) = false :=
          beq_false_of_ne (fun e' => he.1 q ts' b' hk (by rw [e']; exact hr))
        simp [hq]
      · rfl
    have hv' := Creation.valid_push hb hv e same
      (by
        intro ev hev
        obtain ⟨h1, h2, h3⟩ := ok_of_invApart (invApart_of_apart he hev) hts hbs hr
        refine ⟨h1, h2, ?_⟩
        cases ev <;> exact h3) (calm_of_apart he r hts hbs)
    have eq : t ++ (e :: es).toArray = t.push e ++ es.toArray := by
      apply Array.ext'
      simp
    rw [eq]
    exact ih (by rw [same]; exact hb) hv' (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-! ## The frame invariant -/

theorem heldIn_targets {held : Held} {ts : List Place} (hh : HeldIn Z held)
    (ht : held.targets = some ts) : ∀ q ∈ ts, Z q.root := by
  cases held with
  | owned v => cases ht
  | ref p =>
    cases ht
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact hh.1
  | range b es =>
    cases ht
    exact hh.1.2

theorem heldIn_base {held : Held} (hh : HeldIn Z held) : ∀ q, held.base = some q → Z q.root := by
  cases held with
  | owned v => intro q hq; cases hq
  | ref p => intro q hq; cases hq
  | range b es =>
    intro q hq
    cases hq
    exact hh.1.1

omit [DecidableEq Ty] in
theorem heldFits_congr (h : SameOn Z s s') {tc : TypeCells Ty} {holes : List Place} {b : Body Ty}
    {x : String} {held : Held} (hh : HeldIn Z held) :
    heldFits tc s' holes b x held = heldFits tc s holes b x held :=
  heldFits_same
    (fun _ hs q hq => h.get? q.path (selIn_places (hs ▸ selIn_sel? hh) q hq))
    fun q hq => h.get? q.path (heldIn_selectors hh q hq)

/-- The frame invariant of a frame whose reads lie under `Z` carries over to a
store that agrees on `Z`, given the trace and the valuation answer the same.
Only the global well-formedness of range references is a premise. -/
theorem frameAgrees_local (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup)
    (nd' : (s'.roots.map (·.1)).Nodup) {tc : TypeCells Ty} {val val' : Valuation}
    {trace trace' : History} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {holes releasing : List Place} {a : AState Ty} {waiting : Option (String × Place)}
    (hact : ∀ n, Z (.binding act n))
    (hent : ∀ x t, (x, t, BindMode.ref) ∈ b.params → b.inRow x = true → NamedIn Z s act (entryName x))
    (htemp : ∀ i x t, b.params[i]? = some (x, t, BindMode.ref) → NamedIn Z s act (tempName "arg" i))
    (hholder : ∀ g ∈ a.holders, g.invalid = none → NamedIn Z s act g.name)
    (hrange : rangesWellFormed s' = rangesWellFormed s)
    (hloc : ∀ g ∈ a.holders, g.invalid = none → ∀ held ts,
      s.root? (.binding act g.name) = some held → held.targets = some ts →
      g.targets.any (fun l => locHolds tc val s act l ts held.base) = true →
      g.targets.any (fun l => locHolds tc val' s' act l ts held.base) = true)
    (htrace : ∀ g ∈ a.holders, g.invalid = none → ∀ held ts,
      s.root? (.binding act g.name) = some held → held.targets = some ts →
      refValid trace (.binding act g.name) = true → refValid trace' (.binding act g.name) = true)
    (hag : frameAgrees tc val s trace rt b act holes releasing a waiting = true) :
    frameAgrees tc val' s' trace' rt b act holes releasing a waiting = true := by
  unfold frameAgrees at hag ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hag ⊢
  obtain ⟨⟨⟨hA, hB⟩, ⟨⟨hC, hD⟩, hE⟩⟩, hF⟩ := hag
  refine ⟨⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · rw [fitsIn_congr h hact hent htemp]; exact hA
  · rw [ownersLive_congr h hact]; exact hB
  · rw [rowsApartHeld_congr h (fun n _ => hact n)]; exact hC
  · rw [refsTyped_congr h (.of_all hact) hent htemp hholder]; exact hD
  · rw [heldWellFormed_congr h nd nd' hact hrange]; exact hE
  · intro g hg
    cases hv : g.invalid with
    | some x => exact Or.inl (by simp)
    | none =>
      rcases hF g hg with hinv | hm
      · simp [hv] at hinv
      · right
        rw [h.root _ (hact g.name)]
        cases hr : s.root? (.binding act g.name) with
        | none => simp [hr] at hm
        | some held =>
          cases ht : held.targets with
          | none => simp [hr, ht] at hm
          | some ts =>
            simp only [hr, ht, Bool.and_eq_true, List.all_eq_true] at hm ⊢
            obtain ⟨⟨⟨hl, hp⟩, hrv⟩, hfit⟩ := hm
            have hh : HeldIn Z held := hholder g hg hv held hr
            have hq := heldIn_targets hh ht
            refine ⟨⟨⟨hloc g hg hv held ts hr ht hl, fun q hq' => ?_⟩, htrace g hg hv held ts hr ht hrv⟩, ?_⟩
            · exact (h.placeExists (r := q.root) q.path (hq q hq')).trans (hp q hq')
            · rw [heldFits_congr h hh]; exact hfit

/-! ## Frames that wait on a call, and the declared types of roots -/

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq Ty] in
/-- The written entry places a frame holds are read from the entry and temporary
bindings of its parameters only. -/
theorem writeEntryPlaces_congr (h : SameOn Z s s') {b : Body Ty} {act : ActId}
    (hact : ∀ n, ((∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i) → Z (.binding act n)) :
    writeEntryPlaces s' b act = writeEntryPlaces s b act := by
  unfold writeEntryPlaces
  congr 1
  funext e
  split
  · apply flatMap_congr_mem
    intro x hx
    show heldRowPlaces e.path (s'.root? (.binding act x)) = heldRowPlaces e.path (s.root? (.binding act x))
    rw [h.root _ (hact x (mem_roots_name hx))]
  · rfl

omit [DecidableEq Ty] in
theorem waitingRefs_congr (h : SameOn Z s s') {a : AState Ty} {act : ActId}
    (hact : ∀ n, Z (.binding act n)) :
    waitingRefs s' a act = waitingRefs s a act := by
  have hb : ∀ x, s'.root? (.binding act x) = s.root? (.binding act x) := fun x => h.root _ (hact x)
  unfold waitingRefs
  simp only [hb]

theorem waitsHeld_congr (h : SameOn Z s s') (nd : (s.roots.map (·.1)).Nodup)
    (nd' : (s'.roots.map (·.1)).Nodup) {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn r fa : Nat} {actg acta : ActId} {dests : List Place}
    (hg : ∀ n, Z (.binding actg n)) (ha : ∀ n, Z (.binding acta n)) :
    waitsHeld tc prog pr s' fn r actg fa acta dests = waitsHeld tc prog pr s fn r actg fa acta dests := by
  unfold waitsHeld
  simp only [noPreparedRefs_congr h nd nd' hg, writeEntryPlaces_congr h (fun n _ => hg n),
    writeEntryPlaces_congr h (fun n _ => ha n), waitingRefs_congr h hg]

omit [DecidableEq Ty] in
theorem stackRootTy_congr {P : Type} (h : SameOn Z s s') {prog : OwnProgram Ty}
    {nodeOf : P → Option (Nat × Nat)} (frames : List (Frame P))
    (hf : ∀ g ∈ frames, BindRead Z s s' g.act) :
    stackRootTy prog nodeOf frames s' = stackRootTy prog nodeOf frames s := by
  funext r
  cases r with
  | state o =>
    simp only [stackRootTy]
    apply findSome?_congr_mem
    intro g hg
    have hfind : ∀ (l : List String),
        List.find? (fun x => s'.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) l =
          List.find? (fun x => s.root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) l := by
      intro l
      congr 1
      funext x
      rcases hf g hg x with hz | ⟨p, p'⟩
      · rw [h.root _ hz]
      · rw [noRef_ne_ref p', noRef_ne_ref p]
    simp only [hfind]
  | binding a x => rfl
  | constant c => rfl
  | frozen o => rfl
  | word o => rfl

/-! ## Walks through a store

A walk (`concretize`) reads the store at the place it stands on: the binding
of its activation that a reference parameter or atomic statement names, and
the place a referent step or a descriptor step is applied to. A referent step
leaves a binding only through a reference the binding holds, and only bindings
hold references. So a walk that ends under roots a strand reads (`Z`) stood
under them at every step, and two stores that agree on `Z` give it the same
selections. -/

/-- A root that is no binding. -/
def NB (r : Root) : Prop := ∀ a n, r ≠ .binding a n

theorem NB.state (o : ObjId) : NB (.state o) := by
  intro a n h
  cases h

theorem NB.constant (c : String) : NB (.constant c) := by
  intro a n h
  cases h

theorem NB.of_frozen {r : Root} (h : r.isFrozen = true) : NB r := by
  rintro a n rfl
  cases h

/-- The root a selection lies under. -/
def selRoot : Sel → Root
  | .one q => q.root
  | .elems b _ => b.root

/-- The elements of a range lie under its base's root. -/
def SelWF : Sel → Prop
  | .one _ => True
  | .elems b es => ∀ e ∈ es, e.root = b.root

/-- A selection under a root that is read or is no binding, whose elements lie
under its base's root. -/
structure SelOk (Z : Root → Prop) (sel : Sel) : Prop where
  root : Z (selRoot sel) ∨ NB (selRoot sel)
  wf : SelWF sel

/-- The walk's starting selection, where there is one. -/
def SelOkO (Z : Root → Prop) : Option Sel → Prop
  | none => True
  | some sel => SelOk Z sel

/-- What a held value points to lies under a root that is read or is no binding. -/
def HeldClosed (Z : Root → Prop) : Held → Prop
  | .owned _ => True
  | .ref p _ => Z p.root ∨ NB p.root
  | .range b _ _ => Z b.root ∨ NB b.root

/-- What the store gives a walk: only bindings hold references; what a
binding that is read holds points under a root that is read or is no binding;
the elements of a range lie under its base's root. -/
structure WalkFacts (Z : Root → Prop) (s : Store) : Prop where
  refs : ∀ r h ts, s.root? r = some h → h.targets = some ts → ∃ a n, r = .binding a n
  closed : ∀ r h, Z r → s.root? r = some h → HeldClosed Z h
  ranges : ∀ r b es ks, s.root? r = some (.range b es ks) → ∀ e ∈ es, e.root = b.root

theorem get?_same (h : SameOn Z s s') {q : Place} (hz : Z q.root) : s'.get? q = s.get? q :=
  h.get? q.path hz

theorem wordAt_same (h : SameOn Z s s') {q : Place} (hz : Z q.root) (i : Nat) :
    wordAt s' q i = wordAt s q i := by
  unfold wordAt
  rw [get?_same h (q := q.below [i]) hz]

theorem descriptor_same (h : SameOn Z s s') {q : Place} (hz : Z q.root) :
    descriptor s' q = descriptor s q := by
  unfold descriptor
  simp only [wordAt_same h hz]

omit [DecidableEq Ty] in
theorem selStep_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} (sel : Sel) (a : StepR Ty)
    (hz : Z (selRoot sel)) : selStep tc val s' sel a = selStep tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    have hz' : Z q.root := hz
    have hg := get?_same h hz'
    have hd := descriptor_same h hz'
    cases a <;> simp only [selStep, hg, hd]

theorem selStep_ok (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} (sel : Sel) (a : StepR Ty)
    (ho : SelOk Z sel) {sel' : Sel} (hs : selStep tc val s sel a = some sel') :
    SelOk Z sel' ∧ (a ≠ .content → ¬ Z (selRoot sel) → selRoot sel' = selRoot sel) ∧
      (a = .content → (selRoot sel').isFrozen = true) := by
  by_cases hc : a = .content
  · subst hc
    rcases ov_content_shape (tc := tc) (val := val) (st := s) sel with h0 | ⟨_, o, _, _, h0⟩
    · rw [h0] at hs
      cases hs
    · rw [h0] at hs
      cases hs
      exact ⟨⟨.inr (NB.of_frozen rfl), trivial⟩, fun no => absurd rfl no, fun _ => rfl⟩
  refine (?_ : SelOk Z sel' ∧ (¬ Z (selRoot sel) → selRoot sel' = selRoot sel)).imp_right fun h =>
    ⟨fun _ => h, fun yes => absurd yes hc⟩
  by_cases hd : a = .deref
  · subst hd
    cases sel with
    | elems b es =>
      simp only [selStep, Option.some.injEq] at hs
      subst hs
      exact ⟨ho, fun _ => rfl⟩
    | one q =>
      obtain ⟨r, path⟩ := q
      cases hg : s.get? ⟨r, path⟩ with
      | none =>
        simp only [selStep, hg, Option.some.injEq] at hs
        subst hs
        exact ⟨ho, fun _ => rfl⟩
      | some held =>
        have hpath : ∀ ts, held.targets = some ts → path = [] := by
          intro ts ht
          cases path with
          | nil => rfl
          | cons x xs =>
            obtain ⟨v, rfl⟩ := ov_get_deep (q := ⟨r, x :: xs⟩) (by simp) hg
            cases ht
        have bindingOf : ∀ ts, held.targets = some ts → Z r := by
          intro ts ht
          have hp := hpath ts ht
          subst hp
          have hr : s.root? r = some held := hg
          obtain ⟨a, n, rfl⟩ := hf.refs r held ts hr ht
          rcases ho.root with hz | hnb
          · exact hz
          · exact absurd rfl (hnb a n)
        cases held with
        | owned v =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          exact ⟨ho, fun _ => rfl⟩
        | ref p ks =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hz := bindingOf [p] rfl
          have hp := hpath [p] rfl
          subst hp
          have hr : s.root? r = some (.ref p ks) := hg
          have plain : r.isFrozen = false := by
            obtain ⟨_, _, e⟩ := hf.refs _ _ _ hr rfl
            rw [e]; rfl
          simp only [plain, Bool.false_eq_true, ite_false]
          exact ⟨⟨hf.closed r _ hz hr, trivial⟩, fun hn => absurd hz hn⟩
        | range b es ks =>
          simp only [selStep, hg, Option.some.injEq] at hs
          subst hs
          have hz := bindingOf es rfl
          have hp := hpath es rfl
          subst hp
          have hr : s.root? r = some (.range b es ks) := hg
          have plain : r.isFrozen = false := by
            obtain ⟨_, _, e⟩ := hf.refs _ _ _ hr rfl
            rw [e]; rfl
          simp only [plain, Bool.false_eq_true, ite_false]
          exact ⟨⟨hf.closed r _ hz hr, hf.ranges r b es ks hr⟩, fun hn => absurd hz hn⟩
  · cases sel with
    | one q =>
      rcases ov_one_shape (tc := tc) (val := val) (st := s) q a hd hc with h0 | ⟨k, rest, h0⟩ | ⟨_, es, h0, hso⟩
      · rw [h0] at hs
        cases hs
      · rw [h0] at hs
        cases hs
        exact ⟨⟨ho.root, trivial⟩, fun _ => rfl⟩
      · rw [h0] at hs
        cases hs
        refine ⟨⟨ho.root, ?_⟩, fun _ => rfl⟩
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
        have hr : x.root = b.root := ho.wf x hx
        refine ⟨⟨?_, trivial⟩, fun _ => hr⟩
        change Z x.root ∨ NB x.root
        rw [hr]
        exact ho.root
      · rw [h0] at hs
        cases hs
        exact ⟨⟨ho.root, fun e he => ho.wf e (hsub.subset he)⟩, fun _ => rfl⟩
      · rw [h0] at hs
        cases hs
        exact ⟨⟨ho.root, trivial⟩, fun _ => rfl⟩

/-- A walk's selections: the steps' fold over a starting selection. -/
def selWalk (tc : TypeCells Ty) (val : Valuation) (st : Store) (ss : List (StepR Ty))
    (init : Option Sel) : Option Sel :=
  ss.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) init

omit [DecidableEq Ty] in
theorem concretize_selWalk (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) :
    concretize tc val st act p = selWalk tc val st p.steps (rootSel st act p.root) := rfl

omit [DecidableEq Ty] in
theorem selWalk_cons {tc : TypeCells Ty} {val : Valuation} {st : Store} (a : StepR Ty) (ss : List (StepR Ty))
    (init : Option Sel) :
    selWalk tc val st (a :: ss) init = selWalk tc val st ss (init.bind fun sel => selStep tc val st sel a) := rfl

omit [DecidableEq Ty] in
theorem selWalk_none {tc : TypeCells Ty} {val : Valuation} {st : Store} (ss : List (StepR Ty)) :
    selWalk tc val st ss none = none := by
  induction ss with
  | nil => rfl
  | cons a ss ih => exact ih

theorem selWalk_ok (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), SelOkO Z init → ∀ fin, selWalk tc val s ss init = some fin → SelOk Z fin := by
  induction ss with
  | nil =>
    intro init hi fin hw
    cases init with
    | none => cases hw
    | some i0 =>
      have e : some i0 = some fin := hw
      cases e
      exact hi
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
        exact ih (some i1) (selStep_ok hf i0 a hi hst).1 fin hw

/-- A walk stays in frozen values once it is in one. -/
theorem selWalk_frozen (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (i0 : Sel), SelWF i0 → (selRoot i0).isFrozen = true → ∀ fin, selWalk tc val s ss (some i0) = some fin →
      (selRoot fin).isFrozen = true := by
  have hf' : WalkFacts (fun r => r.isFrozen = false) s := {
    refs := hf.refs
    ranges := hf.ranges
    closed := fun r h _ _ => by
      have either (q : Place) : q.root.isFrozen = false ∨ NB q.root := by
        cases e : q.root.isFrozen with
        | false => exact .inl rfl
        | true => exact .inr (NB.of_frozen e)
      cases h with
      | owned v => exact trivial
      | ref p => exact either p
      | range b es => exact either b.toPlace }
  induction ss with
  | nil =>
    intro i0 _ frozen fin hw
    cases (hw : some i0 = some fin)
    exact frozen
  | cons a rest ih =>
    intro i0 wf frozen fin hw
    rw [selWalk_cons] at hw
    cases hst : selStep tc val s i0 a with
    | none =>
      simp only [Option.bind_some, hst] at hw
      rw [selWalk_none] at hw
      cases hw
    | some i1 =>
      simp only [Option.bind_some, hst] at hw
      obtain ⟨ok, keeps, enters⟩ := selStep_ok hf' i0 a ⟨.inr (NB.of_frozen frozen), wf⟩ hst
      refine ih i1 ok.wf ?_ fin hw
      by_cases hc : a = .content
      · exact enters hc
      · rw [keeps hc (fun no => by rw [frozen] at no; cases no)]
        exact frozen

/-- A walk that enters a frozen value ends in one. -/
theorem selWalk_content (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), SelOkO Z init → .content ∈ ss → ∀ fin, selWalk tc val s ss init = some fin →
      (selRoot fin).isFrozen = true := by
  induction ss with
  | nil => exact fun _ _ mem => absurd mem List.not_mem_nil
  | cons a rest ih =>
    intro init hi mem fin hw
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
        obtain ⟨ok, _, enters⟩ := selStep_ok hf i0 a hi hst
        by_cases hc : a = .content
        · exact selWalk_frozen hf rest i1 ok.wf (enters hc) fin hw
        · exact ih (some i1) ok ((List.mem_cons.mp mem).resolve_left fun e => hc e.symm) fin hw

/-- A walk that ends under `Z` stood under it at every step, where it also did
at each step that enters a frozen value. -/
theorem selWalk_good (hf : WalkFacts Z s) (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation}
    (ss : List (StepR Ty)) :
    ∀ (init : Option Sel), SelOkO Z init →
      (∀ n, ss[n]? = some .content → ∀ mid, selWalk tc val s (ss.take n) init = some mid → Z (selRoot mid)) →
      ∀ fin, selWalk tc val s ss init = some fin → Z (selRoot fin) →
      (∃ i0, init = some i0 ∧ Z (selRoot i0)) ∧
      ∀ n, ∃ mid, selWalk tc val s (ss.take n) init = some mid ∧ Z (selRoot mid) ∧
        selWalk tc val s' (ss.take n) init = some mid := by
  induction ss with
  | nil =>
    intro init hi _ fin hw hz
    cases init with
    | none => cases hw
    | some i0 =>
      obtain rfl : i0 = fin := Option.some.inj hw
      refine ⟨⟨i0, rfl, hz⟩, fun n => ⟨i0, ?_, hz, ?_⟩⟩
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
        have hok1 : SelOk Z i1 := (selStep_ok hf i0 a hi hst).1
        obtain ⟨⟨j1, hj1, hz1⟩, hpre⟩ := ih (some i1) hok1 (fun n hn mid hm => cross (n + 1) hn mid (by
          rw [List.take_succ_cons, selWalk_cons]
          simp only [Option.bind_some, hst]
          exact hm)) fin hw hz
        obtain rfl : i1 = j1 := Option.some.inj hj1
        have hz0 : Z (selRoot i0) := by
          by_cases hc : a = .content
          · exact cross 0 (by rw [hc]; rfl) i0 rfl
          by_cases hz0 : Z (selRoot i0)
          · exact hz0
          · have e := (selStep_ok hf i0 a hi hst).2.1 hc hz0
            rw [e] at hz1
            exact absurd hz1 hz0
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

theorem rootSel_state (st : Store) (act : ActId) (x : String) :
    rootSel st act (.state x) =
      (match st.root? (.binding act x) with
       | some (.ref ⟨.state o, []⟩ _) => some (Sel.one ⟨.state o, []⟩)
       | _ => none) := rfl

theorem rootSel_ok (hf : WalkFacts Z s) {act : ActId} (hact : ∀ n, Z (.binding act n)) (r : SRoot) :
    SelOkO Z (rootSel s act r) := by
  cases r with
  | binding x =>
    change SelOk Z (Sel.one (Place.binding act x))
    exact ⟨Or.inl (hact x), trivial⟩
  | constant c =>
    change SelOk Z (Sel.one ⟨.constant c, []⟩)
    exact ⟨Or.inr (NB.constant c), trivial⟩
  | refParam x =>
    rw [rootSel_refParam]
    cases hr : s.root? (.binding act (entryName x)) with
    | none => exact trivial
    | some held =>
      have hc := hf.closed _ held (hact _) hr
      cases held with
      | owned v => exact trivial
      | ref p => exact ⟨hc, trivial⟩
      | range b es ks => exact ⟨hc, hf.ranges _ b es ks hr⟩
  | state x =>
    rw [rootSel_state]
    split
    · exact SelOk.mk (Or.inr (NB.state _)) trivial
    · exact trivial

theorem concretize_ok (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    (hact : ∀ n, Z (.binding act n)) (p : RPlace Ty) {fin : Sel}
    (hc : concretize tc val s act p = some fin) : SelOk Z fin :=
  selWalk_ok hf p.steps _ (rootSel_ok hf hact p.root) fin hc

/-- A walk that ends under `Z` stood under it at each prefix, and the prefixes
select the same in both stores. -/
def WalkSame (Z : Root → Prop) (s s' : Store) (tc : TypeCells Ty) (val : Valuation) (act : ActId)
    (p : RPlace Ty) : Prop :=
  ∀ n, ∃ mid, concretize tc val s act (p.take n) = some mid ∧ Z (selRoot mid) ∧
    concretize tc val s' act (p.take n) = some mid

theorem concretize_good (hf : WalkFacts Z s) (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation}
    {act : ActId} (hact : ∀ n, Z (.binding act n)) (p : RPlace Ty) {fin : Sel}
    (cross : ∀ n, p.steps[n]? = some .content → ∀ mid, concretize tc val s act (p.take n) = some mid →
      Z (selRoot mid))
    (hc : concretize tc val s act p = some fin) (hz : Z (selRoot fin)) :
    WalkSame Z s s' tc val act p := by
  intro n
  obtain ⟨mid, h1, h2, h3⟩ :=
    (selWalk_good hf h p.steps _ (rootSel_ok hf hact p.root) cross fin hc hz).2 n
  refine ⟨mid, h1, h2, ?_⟩
  change selWalk tc val s' (p.steps.take n) (rootSel s' act p.root) = some mid
  rw [rootSel_same h (.of_all hact)]
  exact h3

omit [DecidableEq Ty] in
theorem lenOf_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId} {p : RPlace Ty}
    (hw : ∃ mid, concretize tc val s act p = some mid ∧ Z (selRoot mid) ∧
      concretize tc val s' act p = some mid) :
    lenOf tc val s' act p = lenOf tc val s act p := by
  obtain ⟨mid, h1, hz, h2⟩ := hw
  unfold lenOf
  rw [h1, h2]
  cases mid with
  | one q => exact wordAt_same h hz Layout.len
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem pageBound_same (h : SameOn Z s s') {tc : TypeCells Ty} {sel : Sel} (hz : Z (selRoot sel))
    (t : Ty) (k : Nat) : Sel.pageBound tc s' t k sel = Sel.pageBound tc s t k sel := by
  cases sel with
  | one q => simp only [Sel.pageBound, wordAt_same h (show Z q.root from hz)]
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem lenShaped_same (h : SameOn Z s s') {tc : TypeCells Ty} {sel : Sel} (hz : Z (selRoot sel))
    (t : Ty) : Sel.lenShaped tc s' t sel = Sel.lenShaped tc s t sel := by
  cases sel with
  | one q => simp only [Sel.lenShaped, descriptor_same h (show Z q.root from hz)]
  | elems b es => rfl

omit [DecidableEq Ty] in
theorem stepShaped_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} {sel : Sel}
    (hz : Z (selRoot sel)) (a : StepR Ty) :
    Sel.stepShaped tc val s' sel a = Sel.stepShaped tc val s sel a := by
  cases sel with
  | elems b es => cases a <;> rfl
  | one q =>
    have hz' : Z q.root := hz
    cases a <;> simp only [Sel.stepShaped, lenShaped_same h hz, descriptor_same h hz', get?_same h hz']

omit [DecidableEq Ty] in
theorem boundedIn_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {p : RPlace Ty} (hw : WalkSame Z s s' tc val act p) :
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
    | content => rfl

omit [DecidableEq Ty] in
theorem shapedAlong_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {p : RPlace Ty} (hw : WalkSame Z s s' tc val act p) :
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
theorem boundedAt_same (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {l : Loc Ty} (hw : WalkSame Z s s' tc val act l.known) :
    l.boundedAt tc val s' act = l.boundedAt tc val s act := by
  unfold Loc.boundedAt
  rw [boundedIn_same h hw, shapedAlong_same h hw]

omit [DecidableEq Ty] in
theorem rplace_take_length (p : RPlace Ty) : p.take p.steps.length = p := by
  cases p with
  | mk r ss => simp [RPlace.take]

theorem covers_root {p q : Place} (h : p.covers q = true) : q.root = p.root := (ov_covers_iff.mp h).1

theorem sel_z_of_covers {fin : Sel} {t : Place} (ho : SelWF fin) (hz : Z t.root)
    (hc : fin.holds t = true) : Z (selRoot fin) := by
  obtain ⟨e, he, hce⟩ := ov_holds_iff.mp hc
  have hr : t.root = e.root := covers_root hce
  cases fin with
  | one q =>
    obtain rfl := ov_cell_one.mp he
    change Z e.root
    rw [← hr]
    exact hz
  | elems b es =>
    have hb : e.root = b.root := by
      rcases ov_cell_elems.mp he with he | ⟨_, n, rfl⟩
      · exact ho e he
      · rfl
    change Z b.root
    rw [← hb, ← hr]
    exact hz

omit [DecidableEq Ty] in
theorem matchesCapture_z {walk : Sel} {steps : List (StepR Ty)} {ts : List Place} {base : Option RunBase}
    (hm : walk.matchesCapture steps ts base = true) (hts : ∀ q ∈ ts, Z q.root)
    (hb : ∀ q, base = some q → Z q.root) : Z (selRoot walk) := by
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

theorem locSelects_z (hf : WalkFacts Z s) {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    (hact : ∀ n, Z (.binding act n)) (l : Loc Ty) {ts : List Place} {base : Option RunBase}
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
      exact ⟨walk, hc, matchesCapture_z hl hts hb⟩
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
      have hok := concretize_ok hf hact a hc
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
        · exact sel_z_of_covers hok.wf hzb (hcov _ (out _ (.inr (by rw [hbq]; rfl))) h1)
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
          exact sel_z_of_covers hok.wf (hts q hq) (hcov q (out q (.inl hq)) (hall q hq))
        · exact absurd hbq hne

/-- What a location selects outside every frozen value it selects in a store
that agrees on `Z`. -/
theorem locHolds_local (hf : WalkFacts Z s) (h : SameOn Z s s') {tc : TypeCells Ty} {val : Valuation}
    {act : ActId} (hact : ∀ n, Z (.binding act n)) (l : Loc Ty) {ts : List Place} {base : Option RunBase}
    (hts : ∀ q ∈ ts, Z q.root) (hb : ∀ q, base = some q → Z q.root) (hne : ts ≠ [] ∨ base ≠ none)
    (out : ∀ q, q ∈ ts ∨ base.map RunBase.toPlace = some q → q.root.isFrozen = false)
    (hl : locHolds tc val s act l ts base = true) : locHolds tc val s' act l ts base = true := by
  unfold locHolds at hl ⊢
  obtain ⟨hls, hbd⟩ := Bool.and_eq_true_iff.mp hl
  have unfrozen : WalkFacts (fun r => Z r ∧ r.isFrozen = false) s := {
    refs := hf.refs
    ranges := hf.ranges
    closed := fun r x hz hr => by
      have lift {q : Root} (h : Z q ∨ NB q) : (Z q ∧ q.isFrozen = false) ∨ NB q := by
        cases e : q.isFrozen with
        | false => exact h.imp_left fun z => ⟨z, rfl⟩
        | true => exact .inr (NB.of_frozen e)
      have here := hf.closed r x hz.1 hr
      cases x with
      | owned v => exact trivial
      | ref p => exact lift here
      | range b es => exact lift here }
  obtain ⟨fin, hc, hz, plain⟩ := locSelects_z unfrozen (fun n => ⟨hact n, rfl⟩) l
    (fun q hq => ⟨hts q hq, out q (.inl hq)⟩) (fun q hq => ⟨hb q hq, out _ (.inr (by rw [hq]; rfl))⟩) hne out hls
  have none : .content ∉ l.known.steps := fun mem => by
    have frozen := selWalk_content hf l.known.steps _ (rootSel_ok hf hact l.known.root) mem fin hc
    rw [plain] at frozen
    cases frozen
  have hw := concretize_good hf h hact l.known (fun _ at_ => absurd (List.mem_of_getElem? at_) none) hc hz
  have hcc : concretize tc val s' act l.known = concretize tc val s act l.known := by
    obtain ⟨mid, h1, _, h2⟩ := hw l.known.steps.length
    rw [rplace_take_length] at h1 h2
    rw [h1, h2]
  rw [boundedAt_same h hw]
  exact Bool.and_eq_true_iff.mpr ⟨Joins.selects_moved_outside hcc out hls, hbd⟩

/-! ## The valuation a frame has after a step -/

omit [DecidableEq Ty] in
/-- The answer of the locations of a holder, under the valuation the frame has
after a step, in a store that agrees on `Z`: each valid holder of the frame
keeps the value of its symbols or, where the loop head rebinds it, still has
a valuation selecting what it holds (`CapturesCarried`). -/
theorem hloc_of_carried (h : SameOn Z s s') {tc : TypeCells Ty} {val val' : Valuation}
    {act : ActId} (hact : ∀ n, Z (.binding act n)) {rebound : List String} {a : AState Ty}
    (hcarry : CapturesCarried tc rebound a val val' s' act)
    (hloc : ∀ g ∈ a.holders, g.invalid = none → ∀ held ts, s.root? (.binding act g.name) = some held →
      held.targets = some ts → ∀ l ∈ g.targets, locHolds tc val s act l ts held.base = true →
      locHolds tc val s' act l ts held.base = true) :
    ∀ g ∈ a.holders, g.invalid = none → ∀ held ts,
      s.root? (.binding act g.name) = some held → held.targets = some ts →
      g.targets.any (fun l => locHolds tc val s act l ts held.base) = true →
      g.targets.any (fun l => locHolds tc val' s' act l ts held.base) = true := by
  intro g hg hinv held ts hr ht hany
  obtain ⟨l0, hl0, hl0'⟩ := List.any_eq_true.mp hany
  have hl1 : locHolds tc val s' act l0 ts held.base = true :=
    hloc g hg hinv held ts hr ht l0 hl0 hl0'
  by_cases hrb : g.name ∈ rebound
  · have hsel : holderSelected tc val s' act g = true := by
      unfold holderSelected
      rw [h.root _ (hact g.name), hr]
      simp only [ht]
      exact List.any_eq_true.mpr ⟨l0, hl0, hl1⟩
    have hsel' := (hcarry g hg hinv).1 hrb ⟨val, hsel⟩
    unfold holderSelected at hsel'
    rw [h.root _ (hact g.name), hr] at hsel'
    simp only [ht] at hsel'
    exact hsel'
  · have hv := ((hcarry g hg hinv).2 hrb).1
    refine List.any_eq_true.mpr ⟨l0, hl0, ?_⟩
    rw [← locHolds_congr l0 ts held.base
      (fun i hi => (hv l0 hl0 i (Loc.mem_syms_of_known hi)).symm)]
    exact hl1

end StrandLocal
end Kernel
