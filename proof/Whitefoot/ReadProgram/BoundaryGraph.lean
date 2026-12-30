import Whitefoot.ReadProgram.ComponentsProof
import Whitefoot.ReadRecords.GraphsProof

/-! # Declared boundaries at a parallel call (PAR-1, TYPE-12)

The callable nodes include the instantiated signatures of function parameters
and interface members. Each signature keeps its concrete function argument
so a walk can follow that argument's own bindings. A missing signature or type leaves
the graph unread. No edge comes from an implementation body.
-/

namespace Kernel.ReadProgram

structure BoundaryGraph where
  names : List String
  edges : List (BNode × List BNode)
  words : List Bool

namespace BoundaryGraph

private abbrev Formal := List Ty × FnTy

private structure Links where
  types : List Ty
  formals : List Formal := []

private def formalTypes (sc : NameScope) (ts : List Ty) (cs : List CArg) (fs : List FnTy) :
    Option (List Formal) := do
  let n := (fnBinders sc).length
  guard (n == fs.length)
  (List.range n).mapM fun k => do
    let sig ← fnFormalSignature sc k []
    let types ← (sig.types.1 ++ sig.types.2).mapM fun t => (t.subst ts cs fs).referent?
    let actual ← fs[k]?
    return (types, actual)

private def callable (b : Built) (c : Callable) : Option Links := do
  let (m, f, d) ← declarationOf b.parts.raw c.inst.fn
  let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
  let (ts, cs) ← instanceArgs b.parts.inv (typeBinders d.header.generics).length c.inst.tys
  let fs ← instanceFns b.parts.inv c.inst.fns
  let types ← (c.params ++ c.results).mapM fun x => x.2.referent?
  return { types, formals := ← formalTypes sc ts cs fs }

private def below (b : Built) (t : Ty) : Option Links := do
  let parts := ownedStepTys b.inv t
  match t with
  | .named id ts cs fs =>
    let types := (ts ++ parts).eraseDups
    if fs.isEmpty then return { types }
    let .program m n := id | none
    let (f, d) ← (moduleDecls b.parts.raw m).find? (·.2.name == n)
    let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
    return { types, formals := ← formalTypes sc ts cs fs }
  | .run _ elem => return { types := [elem] }
  | .param _ => none
  | _ => return { types := parts }

private def binding (b : Built) (a : Formal) : Option Links := do
  let .fn r ts cs fs := a.2 | none
  if fs.isEmpty then return { types := a.1 }
  let (m, f, d) ← declarationOf b.parts.raw r
  let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
  return { types := a.1, formals := ← formalTypes sc ts cs fs }

private abbrev Key := Sum Ty Formal

private def targets (l : Links) : List Key :=
  l.types.map Sum.inl ++ l.formals.map Sum.inr

/-- A type can bind a function and a bound function can mention that type.
Visit each concrete key once in the finite instance inventory (FN-6). -/
private def walk (b : Built) (seen : List (Key × Links)) (pending : List Key) :
    Option (List (Key × Links)) :=
  match pending.dropWhile (fun k => seen.any (·.1 == k)) with
  | [] => some seen
  | k :: rest => do
    let l ← match k with
      | .inl t => below b t
      | .inr a => binding b a
    walk b ((k, l) :: seen) (targets l ++ rest)
partial_fixpoint

/-- Number the declared callables first, then the bound signatures. -/
def read (b : Built) (o : Outer) : Option BoundaryGraph := do
  let source ← b.callables.mapM (callable b)
  let supplied := o.apps.map fun (_, s) =>
    let bd := s.fn.boundary
    ({ types := bd.params.map (·.type) ++ bd.results } : Links)
  let calls := source ++ supplied
  let nodes ← walk b [] (calls.flatMap targets)
  let types := nodes.filterMap fun (k, l) => k.getLeft?.map (·, l)
  let bindings := nodes.filterMap fun (k, l) => k.getRight?.map (·, l)
  let ts := types.map Prod.fst
  let sigs := bindings.map Prod.fst
  let number := fun (l : Links) => do
    let types ← l.types.mapM fun t => (ts.findIdx? (· == t)).map BNode.type
    let fns ← l.formals.mapM fun sig => (sigs.findIdx? (· == sig)).map fun i => BNode.callable (calls.length + i)
    return types ++ fns
  let fs ← (calls ++ bindings.map Prod.snd).zipIdx.mapM fun (l, i) => do
    return (BNode.callable i, ← number l)
  let us ← (types.map Prod.snd).zipIdx.mapM fun (l, i) => do
    return (BNode.type i, ← number l)
  return { names := b.callables.map (·.name) ++ o.apps.map (·.1.id), edges := fs ++ us,
           words := ts.map fun t => (rowOf b.inv t).shared == .oneWordCell }

/-- #2266 supplies each resolved call name once, in member order. -/
def calls (g : BoundaryGraph) (names : List String) : Option (List BNode) :=
  names.mapM fun n => (g.names.findIdx? (· == n)).map BNode.callable

def judges {Q : Type} (g : BoundaryGraph) (J : Judges Q) : Judges Q :=
  { J with
    nodes := g.edges.map Prod.fst
    next := fun x => (g.edges.lookup x).getD []
    oneWord := fun i => g.words[i]?.getD false }

theorem reach {Q : Type} (g : BoundaryGraph) (J : Judges Q) (start : List BNode) {a b : BNode}
    (ha : a ∈ start) (path : Relation.TransGen (fun x y => y ∈ (g.judges J).next x) a b) :
    b ∈ (g.judges J).reach start := by
  refine boundary_reach _ _ ?_ ha path
  intro x y hy
  change y ∈ (g.edges.lookup x).getD [] at hy
  cases h : g.edges.lookup x with
  | none => simp [h] at hy
  | some ys => exact List.mem_map.mpr ⟨(x, ys), ReadRecords.mem_of_lookup h, rfl⟩

end BoundaryGraph
end Kernel.ReadProgram
