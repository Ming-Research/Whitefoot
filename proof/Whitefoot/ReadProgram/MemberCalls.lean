module

public import Whitefoot.ReadProgram.IndexNames
public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.ReadRecords.GraphsProof

/-! Recover the accesses of a particular continuation from its incoming actions. -/

@[expose] public section

namespace Kernel.ReadProgram
open CallPlaces

variable {σ : StateSetting}

/-- Read the action producing an actual value, with all the offset reads
in evaluation order. Only a literal has no source. A reference temporary
is consumed by the following read of the referent. -/
def actionOperand (acts : List (Act σ)) (formal name : String) : Option Operand := do
  let mut offsets : List SourcePlace := []
  let mut source : Option (Option SourcePlace) := none
  let mut move := false
  for a in acts do
    match a with
    | .read n x path =>
      if n == name then source := some (some (x, path))
      else if n.startsWith (name ++ " offset ") && !n.endsWith " reference" then
        offsets := offsets ++ [(x, path)]
    | .lit n .. => if n == name then source := some none
    | .readThrough n .. =>
      if n == name || n.startsWith (name ++ " offset ") then failure
    | .write _ _ .consumed version => if version == name ++ " consumed" then move := true
    | _ => pure ()
  return ⟨formal, move, ← source, offsets⟩

def actualAccesses (acts : List (Act σ)) (info : CallInfo σ) : Option (List ValueAccess) := do
  let ops ← info.values.mapM fun (formal, name) => actionOperand acts formal name
  return ops.flatMap Operand.accesses

/-- A missing index capture fails the observation. An argument without
a source, such as a literal, still has a successful empty list. -/
def Parallel.namesFor (r : Parallel) (body : FunctionReading) (j : Nat) (pt : SourcePt)
    (acts : List (Act σ)) (info : CallInfo σ) (xs : List ValueAccess) : Option (List IndexName) :=
  if xs.any (fun a => a.path.any fun s => s matches .index _) then r.indexNames body j pt acts info
  else some []

def dataOf (a : ValueAccess) := (a.argument, a.root, a.path, a.consumes)

private theorem data_injective {xs ys : List ValueAccess} (h : xs.map dataOf = ys.map dataOf) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj h
      cases x
      cases y
      cases a
      rw [ih b]

def foundAt {α : Type} (o : Option α) : Option { x // o = some x } :=
  match o with
  | some x => some ⟨x,rfl⟩
  | none => none

/-- Distinguish two calls to the same function. Refuse an ambiguous
phase rather than matching by callee across statements. -/
def matchingNodes (ps : Points) (body : FunctionReading) (i : Nat) (pt : SPt) (callee : String) :=
  (List.range body.view.nodes.length).filter fun j =>
    ((body.view.node j).callSite?.map (·.callee) == some callee) &&
    (ps.sourcePoint i j).map SPt.of == some pt

/-- The node and the incoming transfer are looked up in one program.
Keep the raw transfer to use with programCall. -/
structure NodeTransfer (r : Parallel) (fn : String) (j : Nat) (q : SPt) where
  body : FunctionReading
  site : CallSite
  boundary : Boundary Ty RelClause
  index : Nat
  pt : SourcePt
  before : List (Act r.input.chapterSetting)
  info : CallInfo r.input.chapterSetting
  after : List (Act r.input.chapterSetting)
  found : r.calls.readings.lookup fn = some body
  node : (body.view.node j).callSite? = some site
  declared : boundaryOf r.calls.functions site.callee = some boundary
  numbered : r.calls.points.bodies.parts.findIdx? (·.1 == fn) = some index
  point : r.calls.points.sourcePoint index j = some pt
  row : r.symbolic.table.lookup q = some (.continuation (SPt.of pt) before info after)
  callee : site.callee = info.callee
  values : info.values.map Prod.fst = boundary.valueParams
  refs : info.refs.map Prod.fst = boundary.refParams
  unique : matchingNodes r.calls.points body index (SPt.of pt) site.callee = [j]
  aligned : (List.range site.args.length).all (agrees boundary site.args) = true
  raw : List ValueAccess
  names : List IndexName
  decoded : actualAccesses before info = some raw
  occurrences : r.namesFor body j pt before info raw = some names
  recovered : raw.mapM (translateAccess names) = some (observedCall boundary site.args info).valueAccesses

/-- Failure retains atNode's original call footprint. In particular a
non-projectable path never produces a successful empty annotation. -/
def Parallel.transferAt (r : Parallel) (fn : String) (j : Nat) (q : SPt) :
    Option (NodeTransfer r fn j q) := do
  let ⟨body, found⟩ ← foundAt (r.calls.readings.lookup fn)
  let ⟨site, node⟩ ← foundAt (body.view.node j).callSite?
  let ⟨b, declared⟩ ← foundAt (boundaryOf r.calls.functions site.callee)
  let ⟨index, numbered⟩ ← foundAt (r.calls.points.bodies.parts.findIdx? (·.1 == fn))
  let ⟨pt, point⟩ ← foundAt (r.calls.points.sourcePoint index j)
  match row : r.symbolic.table.lookup q with
  | some (.continuation p acts info after) => do
    let ⟨raw, decoded⟩ ← foundAt (actualAccesses acts info)
    let ⟨names, occurrences⟩ ← foundAt (r.namesFor body j pt acts info raw)
    let ⟨xs, got⟩ ← foundAt (raw.mapM (translateAccess names))
    if h : p = SPt.of pt ∧ site.callee = info.callee ∧
        info.values.map Prod.fst = b.valueParams ∧ info.refs.map Prod.fst = b.refParams ∧
        matchingNodes r.calls.points body index (SPt.of pt) site.callee = [j] ∧
        (List.range site.args.length).all (agrees b site.args) = true ∧
        xs.map dataOf = (observedCall b site.args info).valueAccesses.map dataOf then
      let ⟨hp,hc,hv,hr,hu,ha,eq⟩ := h
      return ⟨body,site,b,index,pt,acts,info,after,found,node,declared,numbered,point,
        hp ▸ row,hc,hv,hr,hu,ha,raw,names,decoded,occurrences,got.trans (congrArg some (by exact data_injective eq))⟩
    else none
  | _ => none

namespace NodeTransfer
variable {r : Parallel} {fn : String} {j : Nat} {q : SPt} (x : NodeTransfer r fn j q)

theorem member :
    (q, Into.continuation (SPt.of x.pt) x.before x.info x.after) ∈ r.symbolic.table :=
  ReadRecords.mem_of_lookup x.row

theorem evaluation :
    Evaluated x.boundary (observedCall x.boundary x.site.args x.info)
      x.site.args operandPath (operand x.boundary x.site.args) :=
  evaluated x.info x.aligned

/-- Annotate only with the result of decoding the incoming actions.
The proof also covers an empty result, for instance a literal argument. -/
theorem actualEvaluation {xs : List ValueAccess}
    (got : (actualAccesses x.before x.info).bind (List.mapM (translateAccess x.names)) = some xs) :
    Evaluated x.boundary { x.info with valueAccesses := xs }
      x.site.args operandPath (operand x.boundary x.site.args) := by
  rw [x.decoded] at got
  rw [Option.some.inj (got.symm.trans x.recovered)]
  exact x.evaluation

/-- The same continuation and action indices in the independent judgment. -/
theorem solo {g : Given} {source : SourceProgram}
    (read : readParallel g source = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (indexed : MemberEntry.Indexed r.code pt s k f m)
    {e : SymEdge r.input.chapterSetting} (dest : q = e.callPoint)
    (pred : SPt.of x.pt = SPt.of e.src) (inside : m.holds s.fn (SPt.of e.src) = true) :
    ∃ xs c ys, (e.callPoint, Into.continuation (SPt.of e.src) xs c ys) ∈
        (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])).table ∧
      xs.map (action id) = x.before.map (action encodedMT) ∧ arguments id c = arguments encodedMT x.info ∧
      ys.map (action id) = x.after.map (action encodedMT) := by
  apply programCall read complete indexed inside
  have row := x.member
  rw [pred] at row
  rw [← dest]
  exact row

theorem accesses (ctx : MemberCtx) (same : ctx.f.name = fn) :
    ∃ xs, actualAccesses x.before x.info = some x.raw ∧
    x.raw.mapM (translateAccess x.names) = some xs ∧
    let locate := fun i : Nat => locateAt r.calls ctx j x.site.args[i]?
    let emit := fun e : CallEffect => MemberAccess.mk j (some e.arg)
      (CallPlaces.footprint x.boundary x.info.callee locate e)
    r.calls.readings.lookup ctx.f.name = some x.body ∧
    atNode r.calls ctx x.body.view j =
      (x.body.view.contributes j).map (fun a =>
        MemberAccess.mk j none (ordinary (locateAt r.calls ctx j none) a)) ++
      ((x.boundary.substRow x.site.args).map emit ++
        xs.map (emit ∘ valueEffect x.boundary operandPath) ++
        x.site.selectors.map fun (i,p) => ⟨j, some i, ordinary (locate i) ⟨false,p⟩⟩) :=
  ⟨_, x.decoded, x.recovered, by rw [same]; exact x.found, nodeCall x.info x.node x.declared x.callee x.aligned⟩

end NodeTransfer

#print axioms NodeTransfer.accesses
end Kernel.ReadProgram
