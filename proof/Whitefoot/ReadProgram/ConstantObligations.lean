module

public import Whitefoot.InvariantDomains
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

def Built.derivedConstant (b : Built) (g : Stated) : Bool :=
  let lookup := fun x => (constantNamed b.constants x).map (·.value)
  let v := g.names.foldl (fun (v : InvariantDomains.View b.relationInput.chapterSetting) x =>
    v.bind lookup x) { state := {} }
  v.derived (g.reads.filterMap b.closedSelection) g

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
