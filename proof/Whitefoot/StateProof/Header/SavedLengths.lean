module

public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.Interface
public import Whitefoot.OwnProofs.Store
public import Whitefoot.HeaderPaths

/-! # The length of a saved range at the path its holder was given

At a header the path a holder was delivered selects what the holder has saved,
so the path's length there is the number of the saved elements. Later stores
give the same length as long as the steps above the range still select storage. -/

@[expose] public section


namespace Kernel.HeaderPaths

variable {T : Type} {tc : TypeCells T} {val next : Valuation} {s now : Store} {act : ActId} {p : RPlace T}

/-- The whole paths by which the last visit of each header described a holder,
with the store of that visit. -/
abbrev Visits (T : Type) := Nat → String → RPlace T → Store → Prop

/-- The place the last step of a path starts from. -/
def storagePart (p : RPlace T) : RPlace T := ⟨p.root, p.steps.dropLast⟩

/-- The steps of `p` above its last still select storage in `now` as they did in
`s`: a place that holds a descriptor, or the same elements of a range that an
argument gave. It says nothing of what the last step selects. -/
structure StorageKept (tc : TypeCells T) (val : Valuation) (s now : Store) (act : ActId) (p : RPlace T) : Prop where
  place : ∀ q, concretize tc val s act (storagePart p) = some (.one q) →
    ∃ q', concretize tc val now act (storagePart p) = some (.one q') ∧ (descriptor now q').isSome = true
  run : ∀ b es, concretize tc val s act (storagePart p) = some (.elems b es) →
    concretize tc val now act (storagePart p) = some (.elems b es)

theorem concretize_last {st : StepR T} (last : p.steps.getLast? = some st) :
    concretize tc val s act p =
      (concretize tc val s act (storagePart p)).bind fun x => selStep tc val s x st := by
  obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp last
  unfold storagePart concretize
  rw [eq, List.dropLast_concat, List.foldl_append]
  rfl

/-- A range has the length it had while the storage above it is there. -/
theorem range_length (kept : StorageKept tc val s now act p) {ty : T} {lo hi : Sym} {n : Nat}
    (last : p.steps.getLast? = some (.range ty lo hi)) (before : lenOf tc val s act p = some n) :
    lenOf tc val now act p = some n := by
  unfold lenOf at before ⊢
  rw [concretize_last last] at before
  rw [concretize_last last]
  cases above : concretize tc val s act (storagePart p) with
  | none => simp [above] at before
  | some sel =>
    cases sel with
    | one q =>
      obtain ⟨q', there, has⟩ := kept.place q above
      obtain ⟨⟨m, h, c⟩, got⟩ := Option.isSome_iff_exists.1 has
      cases had : descriptor s q with
      | none => simp [above, selStep, had] at before
      | some w =>
        simp [above, selStep, had, slotPlaces, offsets] at before
        subst before
        simp [there, selStep, got, slotPlaces, offsets]
    | elems b es =>
      have there := kept.run b es above
      rw [above] at before
      rw [there]
      cases keyed : b.keyed with
      | true => simp [selStep, keyed] at before
      | false =>
        simp only [Option.bind_some, selStep, keyed, Bool.false_eq_true, ite_false] at before ⊢
        exact before

theorem length_same (same : ∀ i ∈ p.steps.flatMap StepR.syms, next i = val i) :
    lenOf tc next s act p = lenOf tc val s act p := by
  unfold lenOf
  rw [concretize_congr p same]

/-- A whole path that ends in a range has in `s` as many elements as the range
`x` holds there. -/
def Measures (tc : TypeCells T) (val : Valuation) (s : Store) (act : ActId) (x : Holder T) (L : Loc T) : Prop :=
  ∀ p ty lo hi base es ks, L = .path p → p.steps.getLast? = some (.range ty lo hi) →
    s.get? (Place.binding act x.name) = some (.range base es ks) → lenOf tc val s act p = some es.length

theorem Measures.moved {x : Holder T} {L : Loc T} (m : Measures tc val s act x L)
    (same : ∀ i ∈ L.known.steps.flatMap StepR.syms, next i = val i) : Measures tc next s act x L := by
  intro p ty lo hi base es ks whole last stored
  subst whole
  exact (length_same same).trans (m p ty lo hi base es ks rfl last stored)

/-- The path of a holder's history has the length of what the holder has saved:
it selects that reference, and no step but a page leaves elements out. -/
theorem measures_of_known [DecidableEq T] {rt : Root → Option T} {b : Body T} {x : Holder T} {w : RowSelection T}
    (known : w.Known tc val act s rt b x) : Measures tc val s act x w.loc := by
  intro p ty lo hi base es ks whole last stored
  obtain ⟨root, targets, _, holds, _, _⟩ := known
  have held : w.held = .range base es ks :=
    Option.some.inj (root.symm.trans ((Store.get?_root _ _).symm.trans stored))
  rw [held] at targets holds
  have same : es = w.targets := Option.some.inj targets
  unfold locHolds locSelects at holds
  rw [whole] at holds
  have selects := (Bool.and_eq_true_iff.1 holds).1
  cases walk : concretize tc val s act p with
  | none => simp [walk] at selects
  | some c =>
    simp only [walk] at selects
    cases c with
    | one q => simp [Sel.matchesCapture, Held.base] at selects
    | elems b' es' =>
      have plain : (p.steps.getLast?.any StepR.isPage && !b'.keyed) = false := by
        rw [last]
        rfl
      simp only [Sel.matchesCapture, plain, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at selects
      simp only [lenOf, walk]
      rw [same, selects.1]

#print axioms range_length
#print axioms measures_of_known

end Kernel.HeaderPaths
