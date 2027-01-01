module

public import Whitefoot.InvariantDomains
public import Whitefoot.CoverCheck
public import Whitefoot.ReadProgram.Carries

/-! REL-3 at a named constant's construction. The value table comes from
CONST-2. A closed integer selection has just one possible value [STATE-2].
The relation itself is still asked of the ordinary derivation. -/

@[expose] public section

namespace Kernel.ReadProgram

def Built.constantFrame (b : Built) : RelFrame b.relationInput.relSetting :=
  let s : Store := { roots := b.constants.map fun c => (.constant (constantName c.id), .owned c.value) }
  { entry := s, now := s, history := [], roots := [] }

/-- Only closed projections are singletons. In particular an index
depending on a range variable cannot use a value from another tuple. -/
def Built.closedSelection (b : Built) (t : Term) : Option Stated :=
  if t.hasStep && t.names.all (fun x => (constantNamed b.constants x).isSome) then
    match evalVal b.relationInput.relSetting b.constantFrame t with
    | some (.int z) => some (.rel (.cmp .eq t (.lit 128 true z)))
    | _ => none
  else none

theorem Built.closedSelection_holds (b : Built) (t : Term) (s : Stated)
    (h : b.closedSelection t = some s) : Holds b.relationInput.relSetting b.constantFrame s := by
  unfold closedSelection at h
  split at h
  · split at h
    · next z value =>
      cases h
      simp [Holds, evalRel, value, evalVal, Cmp.eval]
    · cases h
  · cases h

/-- At a variable index, [STATE-2] gives the extrema over the array.
A range premise keeps both bounds conditional on an in-range selection.
In particular neither bound can make an absent element defined. -/
def Built.arrayBounds (b : Built) (base : Term) : Option Stated := do
  let σ := b.relationInput.relSetting
  let f := b.constantFrame
  guard (base.names.all fun x => (constantNamed b.constants x).isSome)
  let length ← evalInt σ f (.measure base "len")
  let zs ← (List.range length.toNat).mapM fun j =>
    evalInt σ f (.index base (.lit 64 false (Int.ofNat j)))
  let z :: rest := zs | none
  let x := "constant offset"
  let elem := Term.index base (.name x)
  return .range {
    name := "constant bounds"
    binders := [{ var := x, lo := .lit 64 false 0, hi := .lit 64 false length }]
    guards := []
    concl := [.cmp .le (.lit 128 true (rest.foldl min z)) elem,
      .cmp .le elem (.lit 128 true (rest.foldl max z))] }

def Built.selectionFact (b : Built) (t : Term) : Option Stated :=
  match b.closedSelection t with
  | some s => some s
  | none =>
    match t with
    | .index base _ =>
      (b.arrayBounds base).filter (decideStated b.relationInput.relSetting b.constantFrame)
    | _ => none

theorem Built.selectionFact_holds (b : Built) (t : Term) (s : Stated)
    (h : b.selectionFact t = some s) : Holds b.relationInput.relSetting b.constantFrame s := by
  unfold selectionFact at h
  cases found : b.closedSelection t with
  | some body =>
    simp [found] at h
    subst s
    exact b.closedSelection_holds _ _ found
  | none =>
    simp only [found] at h
    split at h
    · exact decideStated_holds (Option.filter_eq_some_iff.mp h).2
    · cases h

/-- Supply constants to the very state of the obligation. Only the
declaration table supplies values. Ordinary reads still need their own
domain proofs and the other facts of the arrival. -/
def Built.deriveAt (b : Built) {σ : StateSetting} (st : State σ) (o : Obligation) : Bool :=
  let (ps, g) : List Stated × Stated := match o with
    | .holds _ _ g _ | .routed _ _ g => ([], g)
    | .entails ps g => (ps, g)
    | .defined _ _ t => ([], .rel (.paired t t))
    | .scopedDefined _ _ bs t => ([], ObligationProblem.definedQuestion st bs t)
  let clauses := g :: ps
  let names := (clauses.flatMap Stated.names).eraseDups
  let lookup := fun x => (constantNamed b.constants x).map (·.value)
  let v := names.foldl (fun (v : InvariantDomains.View σ) x => v.bind lookup x) { state := st }
  if v.replacements.isEmpty then ObligationProblem.derives st o else
    let facts := (clauses.flatMap Stated.reads).eraseDups.filterMap b.selectionFact
    ObligationProblem.derivesHeld v.state ((ps ++ facts).map (·.substMany v.replacements))
      (g.substMany v.replacements)

def Built.derivedConstant (b : Built) (g : Stated) : Bool :=
  b.deriveAt (σ := b.relationInput.chapterSetting) {} (.holds .typeInvariant 0 g none)

/-- Keep the constant's identity and the carried clause ordinal. A failed
carrying computation cannot establish that a type has no obligations. -/
def Built.constantFailures (b : Built) : Option (List (ConstId × Nat)) := do
  let groups ← b.constants.mapM fun c => do
    let items ← (b.carrying.judged (.owned c.type)).toOption
    return items.zipIdx.filterMap fun (item, k) =>
      let (x, s) := item.clause
      if b.derivedConstant (s.substMany [(x, .name (constantName c.id))]) then none
      else some (c.id, k)
  return groups.flatten

end Kernel.ReadProgram
