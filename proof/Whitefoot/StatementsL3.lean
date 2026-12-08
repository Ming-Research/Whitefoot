import Whitefoot.Judgments

/-!
# The statements of part L3

The consequences chapter 6 of the draft states, and the agreement of each
computed property with its definition, each written as a closed `Prop`. Every
statement quantifies over a program's own declarations `own`, with the
prelude's and the host modules' fixed (`Inventory.of`). `theorems.txt` lists
each with its part and whether it is proved; `lake exe theorems` checks the
list against this library.
-/

namespace Kernel

/-- TYPE-12, lines 1 to 3: no two rows have one form, no host type is listed
twice in appendix B's row, and no identity is declared twice among the
prelude's and the host modules' declarations. -/
def TableNamesDistinct : Prop :=
  ((table ++ hostTable).map (·.form)).Pairwise (· ≠ ·) ∧ Rows.hostNames.Pairwise (· ≠ ·) ∧
    ((Prelude.decls ++ Host.decls).map (·.1)).Pairwise (· ≠ ·)

/-- TYPE-12, line 3: a row names a nominal type exactly when it is one of the
prelude's opaque structs or one of the host modules' fieldless opaque
structs, and appendix B's row names exactly those; every other type takes the
row of its class. -/
def EveryTypeOneRow : Prop :=
  (∀ (d : DeclId) (cs : List CArg), (namedRow d cs).isSome = true ↔
      ((∃ n, d = .prelude n ∧ n ∈ Prelude.opaqueNames) ∨ (∃ p, d = .host p ∧ p ∈ Rows.hostNames))) ∧
    ∀ p, p ∈ Rows.hostNames ↔ ∃ decl, (DeclId.host p, decl) ∈ Host.decls ∧ decl.fields = []

/-- TYPE-12, line 6: a type that is not a type parameter takes the same row
at any arguments, so each instance reads its cells at its own arguments. -/
def CellsCommuteWithSubstitution : Prop :=
  ∀ (own : List (String × Decl)) (t : Ty) (σ : List Ty) (ρ : List CArg),
    (∀ k, t ≠ .param k) → rowOf (Inventory.of own) (t.subst σ ρ) = rowOf (Inventory.of own) t

/-- OWN-1, as the columns Copy and Drop give it: a copy type has drop. -/
def CopyImpliesDrop : Prop :=
  ∀ (own : List (String × Decl)) (ctx : List Bound) (t : Ty),
    HasCopy (Inventory.of own) ctx t → HasDrop (Inventory.of own) ctx t

/-- OP-16, line 1: every equality type is copy. -/
def EqualityTypeIsCopy : Prop :=
  ∀ (own : List (String × Decl)) (ctx : List Bound) (t : Ty),
    IsEqType (Inventory.of own) ctx t → HasCopy (Inventory.of own) ctx t

/-- OP-16, line 2: for two values of one equality type, `a == b` exactly when
they are the same value, so the relation is reflexive, symmetric and
transitive. -/
def EqValueIsIdentity : Prop :=
  ∀ (own : List (String × Decl)) (t : Ty) (a b : Owned),
    HasType (Inventory.of own) t a → HasType (Inventory.of own) t b →
    IsEqType (Inventory.of own) [] t → (eqValue a b = true ↔ a = b)

/-- TYPE-9, line 1: a type argument takes, in each instance, every place its
parameter takes in the declaration's fields: where the generic form reaches
its parameter `k` at a place, the instance reaches its `k`-th argument at that
place. -/
def PlacementHoldsInInstances : Prop :=
  ∀ (own : List (String × Decl)) (d : DeclId) (σ : List Ty) (cs : List CArg) (s s' : ValuePlace) (k : Nat),
    (Inventory.of own).WellFormed → (Inventory.of own).Applies (.named d σ cs) → k < σ.length →
    PlaceReach (Inventory.of own) (.named d ((List.range σ.length).map Ty.param) cs) s (.param k) s' →
    PlaceReach (Inventory.of own) (.named d σ cs) s (σ.getD k .unit) s'

/-- OP-9, lines 5 to 8: every ceiling pair has an alignment of at least one
and a size that is a multiple of it. -/
def CeilingWellFormed : Prop :=
  ∀ (own : List (String × Decl)) (t : Ty) (size align : Nat),
    layoutOf (Inventory.of own) t = some (size, align) → 0 < align ∧ size % align = 0

/-- OP-9, lines 2 and 3: every count is admitted, and the size computed is the
exact product within the target's greatest allocation or heap exhaustion;
the size of segmented storage is the target's block for the number of its
lengths and their sum, and a sum that wraps `u64` is heap exhaustion. -/
def AllocSizeTotal : Prop :=
  (∀ target count stride : Nat,
    (count * stride ≤ target → allocSize target count stride = .size (count * stride)) ∧
      (target < count * stride → allocSize target count stride = .exhausted)) ∧
    ∀ (target : Nat) (block : Nat → Nat → Nat) (lengths : List Nat),
      (∀ n, segmentsSize target block lengths = .size n →
        n = block lengths.length (lengths.foldl (· + ·) 0) ∧ n ≤ target) ∧
      (u64Max < lengths.foldl (· + ·) 0 → segmentsSize target block lengths = .exhausted)

/-- CONST-2, line 3: the value a const's `cvalue` defines is a value of its
type, when the consts of other modules it may name hold values of theirs. -/
def ConstEvalTyped : Prop :=
  ∀ (own : List (String × Decl)) (seed : ConstEnv) (items : List ConstItem) (name : String) (t : Ty)
    (v : Owned),
    (Inventory.of own).WellFormed → (∀ c ∈ items, (Inventory.of own).Applies c.ty) →
    (∀ e ∈ seed, HasType (Inventory.of own) e.2.1 e.2.2) →
    (name, t, v) ∈ evalConsts (Inventory.of own) seed items → HasType (Inventory.of own) t v

/-- TYPE-12, the column Release does work: where it says a type's release
does no work, releasing any value of the type does none [EXEC-1]. -/
def ReleaseCellCovers : Prop :=
  ∀ (own : List (String × Decl)) (t : Ty) (v : Owned),
    (Inventory.of own).WellFormed → HasType (Inventory.of own) t v →
    ¬ ReleaseWorks (Inventory.of own) [] t → v.releaseWork = false

/-- TYPE-12, the column Subscript: a window's slot map is injective below its
length when the length is at most the capacity. -/
def SlotMapInjective : Prop :=
  ∀ (head : Option Nat) (cap len : Nat), 0 < cap → len ≤ cap → SlotsInjective (slotOf head (some cap)) len

/-- TYPE-12, the column Subscript: the slot map of a contiguous base and of a
reference's run sends consecutive offsets to adjacent slots. -/
def OffsetsContiguous : Prop :=
  ∀ len : Nat, SlotsContiguous (slotOf none none) len ∧ ∀ start, SlotsContiguous (runSlot start) len

/-- TYPE-12, the value `page`: distinct offsets select distinct slots of
distinct or equal pages. -/
def PageMapInjective : Prop :=
  ∀ b i j : Nat, 0 < b → pageOf b i = pageOf b j → i = j

/-- The computed copy decides `HasCopy` under a well-formed inventory: its
rounds reach a fixed point within `roundBound`, and the result decides the
property for every type applied as its declarations ask. -/
def CopyDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → round copyFollow inv (summaries copyFollow inv) = summaries copyFollow inv ∧
      ∀ (ctx : List Bound) (t : Ty), inv.Applies t → (decideCopy inv ctx t = true ↔ HasCopy inv ctx t)

/-- The computed drop decides `HasDrop`, as `CopyDecides` says of copy. -/
def DropDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → round dropFollow inv (summaries dropFollow inv) = summaries dropFollow inv ∧
      ∀ (ctx : List Bound) (t : Ty), inv.Applies t → (decideDrop inv ctx t = true ↔ HasDrop inv ctx t)

/-- The computed equality type decides `IsEqType`, as `CopyDecides` says of copy. -/
def EqTypeDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → round eqFollow inv (summaries eqFollow inv) = summaries eqFollow inv ∧
      ∀ (ctx : List Bound) (t : Ty), inv.Applies t → (decideEq inv ctx t = true ↔ IsEqType inv ctx t)

/-- The computed release decides `ReleaseWorks`, as `CopyDecides` says of copy. -/
def ReleasePartsDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → round releaseFollow inv (summaries releaseFollow inv) = summaries releaseFollow inv ∧
      ∀ (ctx : List Bound) (t : Ty), inv.Applies t → (decideReleaseWorks inv ctx t = true ↔ ReleaseWorks inv ctx t)

/-- The computed const admission decides `ConstAdmitted`, as `CopyDecides` says of copy. -/
def ConstAdmittedDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → round constFollow inv (summaries constFollow inv) = summaries constFollow inv ∧
      ∀ (t : Ty), inv.Applies t → (decideConstAdmitted inv t = true ↔ ConstAdmitted inv t)

/-- The computed placement decides `PlacementHolds`, as `CopyDecides` says of
copy, its rounds reaching a fixed point within `roundBoundBy` at the width of
the places; each changing round finds a key's refused type or adds a pair to
its `needs`. -/
def PlacementDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → placeRound inv (placeSummaries inv) = placeSummaries inv ∧
      ∀ (t : Ty) (s : ValuePlace), inv.Applies t → (decidePlacement inv t s = true ↔ PlacementHolds inv t s)

/-- TYPE-9's payload: the type a rejection names is one at or below the
question's type, at the place it would take there, and its Placement cell
refuses that place. -/
def PlaceFaultReached : Prop :=
  ∀ (own : List (String × Decl)) (t u : Ty) (s s' : ValuePlace), let inv := Inventory.of own
    inv.WellFormed → inv.Applies t → (placeSumAt inv t s).refused = some (u, s') →
      PlaceReach inv t s u s' ∧ (rowOf inv u).placement.admits s' = false

/-- The computed ceiling pair decides `HasLayout`: `layoutOf` gives a type's
pair exactly when `layoutPair` reaches it at some depth, so its bound on the
walk loses no pair. -/
def LayoutDecides : Prop :=
  ∀ own : List (String × Decl), let inv := Inventory.of own
    inv.WellFormed → ∀ (t : Ty) (p : Nat × Nat), inv.Applies t → (layoutOf inv t = some p ↔ HasLayout inv t p)

end Kernel
