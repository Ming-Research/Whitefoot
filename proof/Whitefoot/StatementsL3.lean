import Whitefoot.TypeProof.Domains

/-!
# The statements of part L3

The consequences chapter 6 of the draft states, and the agreement of each
computed property with its definition, each written as a closed `Prop`. Both
bundle and multi-module inventories have fixed prelude and host declarations.
`theorems.txt` lists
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
  ∀ (inv : Inventory) (t : Ty) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (φ : List FnTy),
    (∀ k, t ≠ .param k) → rowOf inv (t.subst σ ρ φ φ) = rowOf inv t

/-- OWN-1, as the columns Copy and Drop give it: a copy type has drop. -/
def CopyImpliesDrop : Prop :=
  ∀ (inv : Inventory) (ctx : List Bound) (t : Ty), L3.ProgramInventory inv →
    HasCopy inv ctx t → HasDrop inv ctx t

/-- OP-16, line 1: every equality type is copy. -/
def EqualityTypeIsCopy : Prop :=
  ∀ (inv : Inventory) (ctx : List Bound) (t : Ty), L3.ProgramInventory inv →
    IsEqType inv ctx t → HasCopy inv ctx t

/-- OP-16, line 2: for two values of one equality type, `a == b` exactly when
they are the same value, so the relation is reflexive, symmetric and
transitive. -/
def EqValueIsIdentity : Prop :=
  ∀ (inv : Inventory) (t : Ty) (a b : Owned), L3.ProgramInventory inv →
    HasType inv t a → HasType inv t b → IsEqType inv [] t → (eqValue a b = true ↔ a = b)

/-- TYPE-9, line 1: a type argument takes, in each instance, every place its
parameter takes in the declaration's fields: where the generic form reaches
its parameter `k` at a place, the instance reaches its `k`-th argument at that
place. -/
def PlacementHoldsInInstances : Prop :=
  ∀ (inv : Inventory) (d : DeclId) (σ : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (s s' : ValuePlace) (k : Nat),
    L3.Declarations inv → L3.Applied inv (.named d σ cs fs) → k < σ.length →
    PlaceReach inv (.named d ((List.range σ.length).map Ty.param) cs fs) s (.param k) s' →
    PlaceReach inv (.named d σ cs fs) s (σ.getD k .unit) s'

/-- OP-9, lines 5 to 8: every ceiling pair has an alignment of at least one
and a size that is a multiple of it. -/
def CeilingWellFormed : Prop :=
  ∀ (inv : Inventory) (t : Ty) (size align : Nat),
    layoutOf inv t = some (size, align) → 0 < align ∧ size % align = 0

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
  ∀ (inv : Inventory) (seed : ConstEnv) (items : List ConstItem) (name : String) (t : Ty)
    (v : Owned),
    L3.Declarations inv → (∀ c ∈ items, L3.Applied inv c.ty) →
    (∀ e ∈ seed, HasType inv e.2.1 e.2.2) →
    (name, t, v) ∈ evalConsts inv seed items → HasType inv t v

/-- TYPE-12, the column Release does work: where it says a type's release
does no work, releasing any value of the type does none [EXEC-6]. -/
def ReleaseCellCovers : Prop :=
  ∀ (inv : Inventory) (t : Ty) (v : Owned),
    L3.Declarations inv → HasType inv t v →
    ¬ ReleaseWorks inv [] t → v.releaseWork = false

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
  ∀ inv : Inventory, L3.Declarations inv → round copyFollow inv (summaries copyFollow inv) = summaries copyFollow inv ∧
      ∀ ctx nc t, L3.ArgumentType inv ctx nc t → (decideCopy inv ctx t = true ↔ HasCopy inv ctx t)

/-- The computed drop decides `HasDrop`, as `CopyDecides` says of copy. -/
def DropDecides : Prop :=
  ∀ inv : Inventory, L3.Declarations inv → round dropFollow inv (summaries dropFollow inv) = summaries dropFollow inv ∧
      ∀ ctx nc t, L3.ArgumentType inv ctx nc t → (decideDrop inv ctx t = true ↔ HasDrop inv ctx t)

/-- The computed equality type decides `IsEqType`, as `CopyDecides` says of copy. -/
def EqTypeDecides : Prop :=
  ∀ inv : Inventory, L3.Declarations inv → round eqFollow inv (summaries eqFollow inv) = summaries eqFollow inv ∧
      ∀ ctx nc t, L3.ArgumentType inv ctx nc t → (decideEq inv ctx t = true ↔ IsEqType inv ctx t)

/-- Release follows the parts a value can hold. Only this walk omits
elements at zero capacity. Check the capacity after substitution, including
the case where a nonzero parameter makes an expression zero. -/
def ReleasePartsDecides : Prop :=
  ∀ inv : Inventory, L3.Regular inv →
    (∀ ctx nc t, L3.ArgumentType inv ctx nc t →
      (decideReleaseWorks inv ctx t = true ↔ ReleaseWorks inv ctx t)) ∧
    ∀ t σ ρ φ φ,
      let u := Ty.subst σ ρ φ φ t
      (rowOf inv u).parts = .elementsOwned →
      holdingStepTys inv u = (if zeroCapacity u then [] else ownedStepTys inv u) ∧
      ∀ e ∈ ownedStepTys inv u, e ∈ dropStepTys inv u

/-- The computed const admission decides `ConstAdmitted`, as `CopyDecides` says of copy. -/
def ConstAdmittedDecides : Prop :=
  ∀ inv : Inventory, L3.Declarations inv → round constFollow inv (summaries constFollow inv) = summaries constFollow inv ∧
      ∀ (t : Ty), L3.Applied inv t → (decideConstAdmitted inv t = true ↔ ConstAdmitted inv t)

/-- The computed placement decides `PlacementHolds`, as `CopyDecides` says of
copy, its rounds reaching a fixed point within `roundBoundBy` at the width of
the places; each changing round finds a key's refused type or adds a pair to
its `needs`. -/
def PlacementDecides : Prop :=
  ∀ inv : Inventory, L3.Declarations inv → placeRound inv (placeSummaries inv) = placeSummaries inv ∧
      ∀ (t : Ty) (s : ValuePlace), L3.Applied inv t → (decidePlacement inv t s = true ↔ PlacementHolds inv t s)

/-- TYPE-9's payload: the type a rejection names is one at or below the
question's type, at the place it would take there, and its Placement cell
refuses that place. -/
def PlaceFaultReached : Prop :=
  ∀ (inv : Inventory) (t u : Ty) (s s' : ValuePlace), L3.Declarations inv → L3.Applied inv t → (placeSumAt inv t s).refused = some (u, s') →
      PlaceReach inv t s u s' ∧ (rowOf inv u).placement.admits s' = false

/-- The computed ceiling pair decides `HasLayout`: `layoutOf` gives a type's
pair exactly when `layoutPair` reaches it at some depth, so its bound on the
walk loses no pair. -/
def LayoutDecides : Prop :=
  (∀ inv : Inventory, L3.Regular inv →
    ∀ (t : Ty) (p : Nat × Nat), L3.Applied inv t → (layoutOf inv t = some p ↔ HasLayout inv t p)) ∧
  ∀ n size align : Nat, 0 < align → size % align = 0 →
    seqRule (List.replicate n (size, align)) = (n * size, if n = 0 then 1 else align)

namespace L3

/-- Each bit denotes a fact about one key. A changing round adds a fact
without losing any. The number of unused bits is a descent measure. -/
def FiniteGrowth {α : Type} [BEq α] (step : α → α) (seed : α) (bound : Nat) : Prop :=
  ∃ facts : α → Fin bound → Prop, ∀ n : Nat,
    let s := iterateRounds step n seed
    (∀ k, facts s k → facts (step s) k) ∧
    (step s ≠ s → (step s == s) = false ∧ ∃ k, ¬ facts s k ∧ facts (step s) k)

def Stable {α : Type} [BEq α] (step : α → α) (seed : α) (bound : Nat) : Prop :=
  let last := iterateRounds step bound seed
  step last = last ∧ ∀ n, bound ≤ n → iterateRounds step n seed = last

end L3

/-- The finite-domain argument applies equally to a table of obligations
and a table of refused placements. Release can specialize a different
domain at the actual arguments. -/
def SummaryFixedPoint : Prop :=
  (∀ (α : Type) [BEq α] (step : α → α) (seed : α) (bound : Nat),
    L3.FiniteGrowth step seed bound → L3.Stable step seed bound) ∧
  ∀ inv : Inventory, L3.Declarations inv →
    (∀ f ∈ [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow],
      L3.FiniteGrowth (round f inv) (initTable inv) (roundBound inv)) ∧
    L3.FiniteGrowth (placeRound inv) ((keys inv).map fun k => (k, ({} : PlaceSum)))
      (roundBoundBy inv siteCount)

end Kernel
