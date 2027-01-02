module

public import Whitefoot.ReadProgram.Functions
public import Whitefoot.CallOperands
public import Whitefoot.ViewsProof.Arguments

/-! Accesses of a member, indexed by the ownership and call readers' common nodes. -/

@[expose] public section


namespace Kernel.ReadProgram
open CallPlaces

/-- Only paths representable in the symbolic language have a projection.
The original call footprint is retained also when this projection fails. -/
def symbolicPlace (p : CodePath) : Option SourcePlace := do
  let x ← match p.root with
    | .binding x => some x
    | .refParam x => some (referentName x)
    | .constant _ | .state _ => none
  return (x, ← plainSteps p.steps)

def operandPath (p : SourcePlace) : CodePath :=
  let root := match referentBinding p.1 with
    | some x => SRoot.refParam x
    | none => .binding p.1
  ⟨root, p.2.map SStep.code⟩

variable {T K : Type} {σ : StateSetting}

def operand (b : Boundary T K) (args : List CallArg) (i : Nat) : Option Operand := do
  let .byValue move place offsets _ ← args[i]? | none
  let formal ← b.params[i]?
  let source ← match place with
    | some p => (symbolicPlace p).map some
    | none => some none
  return ⟨formal.name, move, source, ← offsets.mapM symbolicPlace⟩

def agrees (b : Boundary T K) (args : List CallArg) (i : Nat) : Bool :=
  match args[i]?, operand b args i with
  | some (.byValue m p os _), some a =>
    b.params.findIdx? (·.name == a.formal) == some i &&
      m == a.move && p == a.source.map operandPath && os == a.offsets.map operandPath
  | some (.ref _), none | none, none => true
  | _, _ => false

/-- Attach the access record to the actual transfer. The transfer itself
carries the value names and types, but leaves this field empty. -/
def observedCall (b : Boundary T K) (args : List CallArg) (info : CallInfo σ) : CallInfo σ :=
  { info with valueAccesses := (List.range args.length).flatMap fun i =>
      (operand b args i).toList.flatMap Operand.accesses }

theorem evaluated {b : Boundary T K} {args : List CallArg} (info : CallInfo σ)
    (read : (List.range args.length).all (agrees b args) = true) :
    Evaluated b (observedCall b args info) args operandPath (operand b args) := by
  refine ⟨fun i => ?_, rfl⟩
  have check : agrees b args i = true := by
    by_cases lt : i < args.length
    · exact List.all_eq_true.mp read i (List.mem_range.mpr lt)
    · simp [agrees, operand, List.getElem?_eq_none (Nat.le_of_not_lt lt)]
  unfold agrees at check
  cases a : args[i]? with
  | none =>
    cases h : operand b args i <;> simp [a, h] at check ⊢
  | some arg =>
    cases arg with
    | ref ps => cases h : operand b args i <;> simp [a, h] at check ⊢
    | byValue m p os v =>
      cases h : operand b args i with
      | none => simp [a, h] at check
      | some op =>
        simp only [a, h, Bool.and_eq_true, beq_iff_eq] at check
        exact ⟨check.1.1.1, v, by rw [check.1.1.2, check.1.2, check.2]⟩

/-- Formations and destinations come from RecordBody.contributions.
Each selector has its own argument number. No pass over the argument
trees is made after the call row and value sources have been emitted. -/
structure MemberAccess (Q : Type) where
  node : Nat
  argument : Option Nat
  foot : FootAccess Q

variable {Q : Type}

def ordinary (atPath : CodePath → Option (Located Q)) (a : PathAccess) : FootAccess Q :=
  match atPath a.path with
  | none => { place := none, use := if a.write then .write else .read }
  | some q =>
    { place := some q.place, own := q.own, use := match q.cell with
        | some i => if a.write then .markWrite i "" false else .cellRead i q.onlyOld
        | none => if a.write then .write else .read }

def callPart (j : Nat) (b : Boundary T K) (site : CallSite)
    (locate : Nat → CodePath → Option (Located Q)) : List (MemberAccess Q) :=
  (callFootprint b site.callee site.args locate).map (fun (i, a) => ⟨j, some i, a⟩) ++
    site.selectors.map fun (i, p) => ⟨j, some i, ordinary (locate i) ⟨false, p⟩⟩

theorem callPart_eq {b : Boundary T K} {site : CallSite} (info : CallInfo σ)
    (callee : site.callee = info.callee)
    (read : (List.range site.args.length).all (agrees b site.args) = true)
    (j : Nat) (locate : Nat → CodePath → Option (Located Q)) :
    let emit := fun e : CallEffect => MemberAccess.mk j (some e.arg) (CallPlaces.footprint b info.callee locate e)
    callPart j b site locate =
      (b.substRow site.args).map emit ++
      (observedCall b site.args info).valueAccesses.map (emit ∘ valueEffect b operandPath) ++
      site.selectors.map fun (i, p) => ⟨j, some i, ordinary (locate i) ⟨false, p⟩⟩ := by
  have eq := callFootprint_eq (evaluated info read) locate
  simp only [callPart, callee, show (observedCall b site.args info).callee = info.callee from rfl] at eq ⊢
  rw [eq, List.map_append, List.map_map, List.map_map]
  rfl

/-- Keep the location in the state at this node. A forwarded reference
must be a whole argument, before substitution of the callee's steps. -/
def locateAt (r : CallReading) (ctx : MemberCtx) (j : Nat) (arg : Option CallArg) (p : CodePath) :
    Option (Located (Loc Ty)) := do
  let loc ← (r.nodeStates ctx.f.name j).resolve p
  let cell := ctx.isCell loc.root
  let own := match loc.root with
    | .binding x => ctx.inner.contains x
    | _ => false
  let forwarded := match arg with
    | some (.ref [q]) => q.root == p.root && q.steps.isEmpty
    | _ => false
  return { place := if cell.isSome then .path ⟨loc.root, []⟩ else loc, own, cell, forwarded }

def atNode (r : CallReading) (ctx : MemberCtx) (body : BodyView Ty) (j : Nat) :
    List (MemberAccess (Loc Ty)) :=
  let localReads := (body.contributes j).map fun a =>
    MemberAccess.mk j none (ordinary (locateAt r ctx j none) a)
  localReads ++ match (body.node j).callSite? with
    | none => []
    | some site =>
      match boundaryOf r.functions site.callee with
      | none => [⟨j, none, { place := none, use := .write }⟩]
      | some b => callPart j b site fun i => locateAt r ctx j site.args[i]?

/-- A missing body or point is not an empty footprint. -/
def memberAccesses (r : CallReading) (ctx : MemberCtx) : Option (List (MemberAccess (Loc Ty))) := do
  let body ← r.readings.lookup ctx.f.name
  let part ← (r.points.bodies.parts.lookup ctx.f.name).join
  let points := part.points.filter fun x => ctx.member.region.isPrefixOf x.1.1
  let groups ← points.mapM fun ((pos, phase), _) => do
    let (_, js) ← r.points.bodies.nodesOf { fn := ctx.f.name, pos, phase }
    return js
  return groups.flatten.eraseDups.flatMap (atNode r ctx body.view)

#print axioms evaluated
#print axioms callPart_eq

/-- Recover the two lookups from the very call occurrence that produced
the node. Marking a start or a tail transfer preserves both names. -/
theorem RecordBody.callNode_names {r : RecordBody} {ps : Points} {o : Outer}
    {prog : Prog Ty RelClause} {I : ChapterInput} {flow : ReferenceFacts}
    {pt : SourcePt} {i : Nat} {stmt : Modules.StmtW} {tree : Tree} {c : Modules.CallW}
    {use : CallUse} {node : NodeView Ty}
    (read : r.callNode ps o prog I flow pt i stmt tree c use = some node) :
    ∃ site, node.callSite? = some site ∧
      callTarget r.built o r.caller.inst c = some site.targetName ∧
      site.callee = judgedBy r.built o r.caller.inst c site.targetName ∧
      (boundaryOf prog site.callee).isSome = true := by
  unfold RecordBody.callNode at read
  obtain ⟨target, found, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b, lookup, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨site, made, read⟩ := Option.bind_eq_some_iff.mp read
  have name : site.callee = judgedBy r.built o r.caller.inst c target := by
    unfold callAt at made
    simp only [bind, Option.bind] at made
    split at made
    · cases made
    split at made
    · cases made
    cases made
    rfl
  have names : ∀ starts : Bool,
      let s := { (site.withTarget target) with starts := starts }
      callTarget r.built o r.caller.inst c = some s.targetName ∧
      s.callee = judgedBy r.built o r.caller.inst c s.targetName ∧
      (boundaryOf prog s.callee).isSome = true := by
    intro starts
    change callTarget r.built o r.caller.inst c = some (site.withTarget target).targetName ∧
      site.callee = judgedBy r.built o r.caller.inst c (site.withTarget target).targetName ∧
      (boundaryOf prog site.callee).isSome = true
    rw [CallSite.targetName_withTarget, name, lookup]
    exact ⟨found, rfl, rfl⟩
  obtain ⟨⟨tail, sole, direct⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases tail with
  | false =>
    cases read
    exact ⟨_, rfl, names ((spawnBinding? tree).isSome || (spawnStatement? tree).isSome)⟩
  | true =>
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    exact ⟨_, rfl, names ((spawnBinding? tree).isSome || (spawnStatement? tree).isSome)⟩

/-- For the ordinary call or update at this node, the ownership index
selects the implementation and its write declaration selects exactly
the boundary read at the written call's site. -/
theorem RecordBody.callNode_judgedBy {r : RecordBody} {ps : Points} {o : Outer}
    {prog : Prog Ty RelClause} {I : ChapterInput} {flow : ReferenceFacts}
    {pt : SourcePt} {i : Nat} {stmt : Modules.StmtW} {tree : Tree} {c : Modules.CallW}
    {use : CallUse} {v : BodyView Ty} {n : Nat} {bs : OwnProgram Ty} {vm : ViewMap}
    {fn actual : Nat} {e : Ev Ty} {ws : List (RPlace Ty)} {formal : Option Nat}
    (read : r.callNode ps o prog I flow pt i stmt tree c use = some (v.node n))
    (same : sameNode vm fn (v.node n) e = true)
    (decl : sameWriteDeclaration bs vm formal (v.node n) e = true)
    (called : e.callee = some (actual, ws)) :
    callTarget r.built o r.caller.inst c = some (vm.name actual) ∧
      vm.name (formal.getD actual) = judgedBy r.built o r.caller.inst c (vm.name actual) ∧
      (boundaryOf prog (vm.name (formal.getD actual))).isSome = true := by
  obtain ⟨site, atNode, found, name, lookup⟩ := callNode_names read
  have target := ViewsProof.target_of_event same atNode called
  have judged : site.callee = vm.name (formal.getD actual) := by
    have check : (v.node n).callSite?.any (fun s =>
        formal.getD actual < bs.length && s.callee == vm.name (formal.getD actual)) = true := by
      cases e with
      | call _ _ _ _ tail =>
        cases tail <;> simp [Ev.callee] at called
        obtain ⟨rfl, rfl⟩ := called
        exact decl
      | update =>
        simp [Ev.callee] at called
        obtain ⟨rfl, rfl⟩ := called
        exact decl
      | _ => simp [Ev.callee] at called
    rw [atNode, Option.any_some] at check
    exact eq_of_beq (Bool.and_eq_true_iff.mp check).2
  rw [← target, ← judged]
  exact ⟨found, name, lookup⟩

/-- Recover the actual operand evaluations in parameter order, including
the spelling of each value passed and the numbered key-set dependencies. -/
theorem evaluatedAt {σ : StateSetting} {tc : TypeCells Ty} {concrete : Bool} {target : String}
    {b : Boundary Ty RelClause} {c : Modules.CallW} {places : Modules.PlaceW → Option ActualPlaces}
    {value : Modules.AtomW → Option String} {site : CallSite}
    (made : callAt tc concrete target b c places value = some site)
    (info : CallInfo σ) (read : (List.range site.args.length).all (agrees b site.args) = true) :
    ∃ inputs : List (CallArg × List CodePath),
      (b.params.zip c.args).mapM (fun (formal, _, a) => argumentAt tc concrete places value formal a) = some inputs ∧
      site.callee = target ∧ site.args = inputs.map Prod.fst ∧
      site.selectors = (Modules.indexed inputs).flatMap (fun (i, _, sets) => sets.map (i, ·)) ∧
      Evaluated b (observedCall b site.args info) site.args operandPath (operand b site.args) := by
  unfold callAt at made
  simp only [bind, Option.bind] at made
  split at made
  · cases made
  split at made
  · cases made
  rename_i inputs ok
  cases made
  exact ⟨inputs, ok, rfl, rfl, rfl, evaluated info read⟩

theorem nodeCall {σ : StateSetting} {body : BodyView Ty} {site : CallSite} {r : CallReading}
    {ctx : MemberCtx} {j : Nat} {b : Boundary Ty RelClause} (info : CallInfo σ)
    (node : (body.node j).callSite? = some site)
    (boundary : boundaryOf r.functions site.callee = some b) (callee : site.callee = info.callee)
    (read : (List.range site.args.length).all (agrees b site.args) = true) :
    let locate := fun i : Nat => locateAt r ctx j site.args[i]?
    let emit := fun e : CallEffect => MemberAccess.mk j (some e.arg) (CallPlaces.footprint b info.callee locate e)
    atNode r ctx body j =
      (body.contributes j).map (fun a => MemberAccess.mk j none (ordinary (locateAt r ctx j none) a)) ++
      ((b.substRow site.args).map emit ++
        (observedCall b site.args info).valueAccesses.map (emit ∘ valueEffect b operandPath) ++
        site.selectors.map fun (i, p) => ⟨j, some i, ordinary (locate i) ⟨false, p⟩⟩) := by
  simp only [atNode, node, boundary]
  exact congrArg (_ ++ ·) (callPart_eq info callee read _ _)

/-- Compare the parts common to the numbered accesses and the site
view. Keep both detailed paths. A cover also names the loop which made
it and the site records the separate reads of its offsets. -/
structure AccessKey where
  location : Option (SPos × SRoot)
  writes : Bool
  cell : Option Nat
  forwarded : Option (String × String)
  deriving DecidableEq

def accessKey (place : Option (SPos × SRoot)) (u : Use) : AccessKey :=
  ⟨place, u.writes, u.cell?, match u with
    | .callWrite _ callee param => some (callee,param)
    | _ => none⟩

def viewKey (a : FootAccess SitePlace) : AccessKey :=
  accessKey (a.place.map fun p => (p.here, p.place.root)) a.use

def nodeKey (r : CallReading) (fn : String) (a : MemberAccess (Loc Ty)) : Option AccessKey := do
  let i ← r.points.bodies.parts.findIdx? (·.1 == fn)
  let pt ← r.points.sourcePoint i a.node
  return accessKey (a.foot.place.map fun p => (pt.pos, p.root)) a.foot.use

/-- Extras such as declaration writes and reads of reference variables
must be distinguishable from every numbered occurrence. What the join of a
site inside the member accesses is no node's, and may have the key of one, as at
the first statement of a run. It is counted by itself (`MemberCtx.joins`). -/
def spare (keys extra : List AccessKey) : Bool :=
  extra.all fun k => k.forwarded.isNone && !keys.contains k

def consumeKeys (all : List AccessKey) : List AccessKey → List AccessKey → Bool
  | [], remaining => spare all remaining
  | k :: ks, available => available.contains k && consumeKeys all ks (available.erase k)

def account (keys available : List AccessKey) (joins : List AccessKey := []) := consumeKeys keys (keys ++ joins) available

def accountsFor (r : CallReading) (ctx : MemberCtx) : Bool :=
  ((memberAccesses r ctx).bind (List.mapM (nodeKey r ctx.f.name))).any fun ks =>
    account ks (ctx.view.accesses.map viewKey) (ctx.joins.map viewKey)

private theorem consumed {all keys available : List AccessKey} (ok : consumeKeys all keys available = true) :
    ∃ extra, (keys ++ extra).Perm available ∧ spare all extra = true := by
  induction keys generalizing available with
  | nil => exact ⟨available, .refl _, ok⟩
  | cons k ks ih =>
    obtain ⟨mem, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨extra, perm, clean⟩ := ih rest
    exact ⟨extra, (List.Perm.cons k perm).trans
      (List.perm_cons_erase (List.contains_iff_mem.mp mem)).symm, clean⟩

theorem account_perm {keys joins available : List AccessKey} (ok : account keys available joins = true) :
    ∃ extra, (keys ++ joins ++ extra).Perm available ∧ spare keys extra = true :=
  consumed ok

theorem noExtra {keys extra : List AccessKey} (ok : spare keys extra = true) {k : AccessKey}
    (mem : k ∈ extra) : k.forwarded = none ∧ k ∉ keys := by
  simpa using List.all_eq_true.mp ok k mem

theorem accounted {r : CallReading} {ctx : MemberCtx} (ok : accountsFor r ctx = true) :
    ∃ accesses keys extra, memberAccesses r ctx = some accesses ∧
      accesses.mapM (nodeKey r ctx.f.name) = some keys ∧
      (keys ++ ctx.joins.map viewKey ++ extra).Perm (ctx.view.accesses.map viewKey) ∧ spare keys extra = true := by
  unfold accountsFor at ok
  cases h : memberAccesses r ctx with
  | none => simp [h] at ok
  | some xs =>
    cases mapped : xs.mapM (nodeKey r ctx.f.name) with
    | none => simp [h, mapped] at ok
    | some keys =>
      have test : account keys (ctx.view.accesses.map viewKey) (ctx.joins.map viewKey) = true := by simpa [h, mapped] using ok
      obtain ⟨extra, perm, clean⟩ := account_perm test
      exact ⟨xs, keys, extra, rfl, mapped, perm, clean⟩

end Kernel.ReadProgram
