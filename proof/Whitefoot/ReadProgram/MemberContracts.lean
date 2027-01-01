module

public import Whitefoot.ReadProgram.Parallel

@[expose] public section

namespace Kernel.ReadProgram

/-- The record retains the member signature even when no binding makes a
call to it. Keep its own scope when resolving names in the contract. -/
structure MemberInput where
  scope : NameScope
  member : Modules.MemberView
  tree : Tree
  terminator : Tok
  inst : Option (Modules.Inst × List Ty × List CArg × List FnTy) := none

def Built.memberInputs (b : Built) : Option (List MemberInput) := do
  let .ok u := Modules.boundUnit b.parts.raw | return []
  let mut members := []
  for m in u.modules do
    for (f,d) in moduleDecls b.parts.raw m do
      if !d.members.isEmpty then
        let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
        let t ← declarationNode b.parts.trees f d
        for a in d.members do
          let n ← t.kids.find? fun k => k.prod == "fn_sig" && ReadRecords.nodeSpan f k == a.site
          let .leaf tok :: _ := (t.kids.dropWhile (fun k => ReadRecords.nodeSpan f k != a.site)).drop 1 | none
          guard (tok.text == ";")
          members := members ++ [⟨sc,a,n,tok,none⟩]
  return members

def MemberInput.block (x : MemberInput) (b : Built) : Option ContractBlock := do
  let some t := ReadRecords.child? x.tree "contract_block" | return ⟨[],[],[]⟩
  let out := rewrite { scope := x.scope, name := b.parts.name, inst := x.inst } (ReadRecords.steps t) {} t
  guard out.unread.isEmpty
  -- A contract block ends before the semicolon in the containing declaration.
  -- Parse the resolved tokens with that follower, as for a function without a body.
  let ts := (x.tree.kids.takeWhile (·.prod != "contract_block")).flatMap Tree.tokens
  let .ok decl := derive "fn_decl" (ts ++ out.toks ++ [x.terminator]) | none
  writtenBlock decl

/-- The declaration checks use the same diagnostics channel as type
invariants. Keep the chapter and the declaration in the diagnostic. -/
def declarationFailure (k : PlaceKind) (rule name : String) : Failure :=
  { place := k, condition := 1, form := rule ++ " " ++ name, stage := .semantic }

def factNames (c : Contract) : List String :=
  (c.requires ++ c.ensures.map (·.body)).filterMap fun
    | .range rc => some rc.name
    | .rel _ => none

def duplicateFacts (k : PlaceKind) (xs : List String) : List Failure :=
  (repeatedNames xs).map fun name =>
    { place := k, condition := 4, form := "TYPE-6 " ++ name, stage := .inventory }

/-- A loop header introduces its names at once. A local name becomes
visible in subsequent statements of its block, including their children.
The record of executable statements omits invariant statements. -/
def invariantNames (f : SourceFn) (signature : List String) : List Failure :=
  let declarations := (statementsOf f).filterMap fun (pos,t) =>
    let s := t.stmt
    if s.prod == "invariant_stmt" then
      (RelRead.localInvariant s).map fun inv => (pos, false, [inv.name])
    else
      let headers := (s.kids.filter (·.prod == "header_invariant")).filterMap RelRead.headerInvariant
      if headers.isEmpty then none else
        some (pos, true, headers.map fun
          | .rel name _ => name
          | .range c => c.name)
  declarations.flatMap fun (p, header, names) =>
    let k := if header then PlaceKind.headerInvariant else .localInvariant
    let earlier := declarations.filter fun (q, loop, _) =>
      if loop then (enclosing p).contains q else
        let block := q.dropLast
        block.isPrefixOf p && (p[block.length]?).any fun i => q.getLast?.any (· < i)
    let live := signature ++ earlier.flatMap (·.2.2)
    duplicateFacts k names ++ (names.filter (live.contains ·)).map fun name =>
      { place := k, condition := 5, form := "TYPE-6 " ++ name, stage := .inventory }

/-- Read the arguments of the declaration call at the formal entry. Reference
parameters already have captures. Read by-value parameters in that same
state and associate the actual's names by position. -/
def declarationCall {σ : StateSetting} (formal actual : EntrySig σ) (ty : σ.Ty) :
    State σ × CallInfo σ := Id.run do
  let mut st := stateAtEntry σ formal
  let mut values := []
  let mut refs := []
  for ((x,_,ref),y) in formal.params.zip actual.contract.params do
    if ref then
      refs := refs ++ [(y,(formalReads σ formal x).capture)]
    else
      let arg := st.unused ("argument " ++ x)
      st := st.readInto arg x []
      values := values ++ [(y,st.canon arg)]
  return (st, { callee := actual.fn, contract := actual.contract, values, refs
                result := st.unused "declaration result", resultTy := ty, ctx := actual.ctx
                site := "declaration call" })

/-- Use the ordinary continuation's result invariants and changes of
version. In particular, writing x can establish x^ = entry(x)^ + 1. -/
def routeConflict {σ : StateSetting} (derives : State σ → Obligation → Bool)
    (sig : EntrySig σ) (ty : σ.Ty) : Bool :=
  let (st,info) := declarationCall sig sig ty
  if sig.ctx.written.isEmpty && info.carriedPosts.isEmpty then
    !sig.contract.ensures.isEmpty && (call6Rejection σ derives sig ty).isSome
  else if Uninhabited derives st then false else
    (routesOf sig.contract).any fun (route,posts) =>
      let select := { info with contract := { info.contract with ensures := posts } }
      let (after,m) := callReadMap σ st select
      let after := match route with
        | some tag => after.onRoute info.result tag [] info.site
        | none => after
      let complete := select.returnClauses.zipIdx.foldl (fun (s : State σ) (clause,i) =>
        s.addMapped s!"declaration post {i}" clause.1 m .call) after
      contradictoryIn derives complete

/-- REL-6 judges the actual at the formal's entry and the promises at
the exit of just that call. No facts escape into any function body. -/
def bindingFailures {σ : StateSetting} (derives : State σ → Obligation → Bool)
    (formal actual : EntrySig σ) (ty : σ.Ty) : List Failure :=
  let (st,info) := declarationCall formal actual ty
  let (before,after) := bindingOwed formal.contract actual.contract
  if !before.all (derives st) then [declarationFailure .requirement "REL-6" actual.fn]
  else if after.isEmpty then [] else
    let out := callContinuation σ st info
    after.filterMap fun (_,obs) =>
      if obs.all fun o => derives (exitState formal out info.result o) o then none
      else some (declarationFailure .postcondition "REL-6" formal.fn)

def signatureFailures {σ : StateSetting} (derives : State σ → Obligation → Bool)
    (sig : EntrySig σ) (ty : σ.Ty) : List Failure :=
  let rs := σ.toRelSetting
  let requires := sig.contract.requires.filterMap (statedFailure rs sig.ctx .requirement)
  let posts := sig.contract.ensures.filterMap fun e =>
    match e.route with
    | none => statedFailure rs sig.ctx .postcondition e.body
    | some rt => (routeFailure rs sig.ctx rt).orElse fun _ =>
        statedFailure rs (routedCtx rs sig.ctx rt) .postcondition e.body
  let conflict := if routeConflict derives sig ty then
      [declarationFailure .postcondition "CALL-6" sig.fn] else []
  duplicateFacts .requirement (factNames sig.contract) ++ requires ++ posts ++ conflict

def MemberInput.param (x : MemberInput) (p : Modules.Param) : MT :=
  let t := paramMT x.scope p
  match x.inst with
  | none => t
  | some (_, ts, cs, fs) => t.subst ts cs fs

def memberParam (x : MemberInput) (p : Modules.Param) : Option (BoundaryParam Ty) :=
  match x.param p with
  | .owned type => some { name := p.name, mode := .owned, type }
  | .ref (.one type) => some { name := p.name, mode := .ref, type }
  | .ref (.run pg e) => some { name := p.name, mode := .rangeRef, type := .run pg e }
  | _ => none

/-- Select the binding by the resolved interface declaration, the member
by its name within it and the actual by FN-3 expansion. -/
def MemberInput.targets (x : MemberInput) (b : Built) : List Callable :=
  match Modules.boundUnit b.parts.raw with
  | .reject _ | .input _ => []
  | .ok u => u.modules.flatMap fun m => (moduleDecls b.parts.raw m).flatMap fun (f,d) =>
    match d.bindsTo with
    | none => []
    | some (q,_) =>
      let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
      match lookup sc (bindUse q d.site) with
      | .ok (.target (.decl ir _) _) =>
        if ir != .decl x.scope.m x.scope.d.name then [] else
        d.entries.filterMap fun e => do
          guard (e.member == x.member.name)
          let some [.entry fn [] _] := (resolveFns sc none e.site [entryItem e]).run' [] | none
          b.callables.find? fun c => c.inst.fn == fn && c.inst.tys.isEmpty && c.inst.fns.isEmpty
      | _ => []

/-- A member is not a source function. Its declaration call must still
see its own read and write regions in the entry's formal reads. -/
def memberInput (base : ChapterInput) (name : String) (es : List ReadProgram.RowEntry) : ChapterInput :=
  { base with
    rowWrites := fun n => if n == name then
        (es.filter (·.entry.cat == .writes)).map fun e => (e.entry.root,e.region)
      else base.rowWrites n
    rowPaths := fun n x => if n == name then
        (es.filter fun e => e.entry.cat == .reads && e.entry.root == x).map (·.region)
      else base.rowPaths n x }

/-- Do not drop an entry when a value parameter was used as a row root.
EFF-1 checks the mode even for a whole root with no suffix. -/
def MemberInput.failures (x : MemberInput) (r : Parallel) (targets : List Callable) : Option (List Failure) := do
  let b := r.built
  let _ := b.typeSys
  let s := x.member.sig
  let name := x.scope.d.name ++ "::" ++ x.member.name
  let ps ← s.params.mapM (memberParam x)
  let params := s.params.map fun p => (p.name,x.param p)
  let entries := writtenEntries s.row
  let row ← entries.mapM fun (cat, root, suffixes) => do
    if suffixes.isEmpty then return ({ cat, root, steps := [] } : Entry)
    return (← readEntry b.inv params (cat,root,suffixes)).entry
  let faults := if (eff1Check ps row).isSome then [declarationFailure .requirement "EFF-1" name] else []
  let block ← x.block b
  if !faults.isEmpty then return faults
  if block.requires.isEmpty && block.ensures.isEmpty && targets.isEmpty then return []
  let [res] := s.results | none
  let ty := x.param res
  guard (!(ty matches .unread _))
  let es ← entries.mapM (readEntry b.inv params)
  let I := memberInput r.input name es
  let σ := I.chapterSetting
  let contract := (block.contract (params.map Prod.fst) res.name).measures σ.toRelSetting params (some ty)
  let sig : EntrySig σ := {
    fn := name, contract, params := params.map fun (n,t) => (n,t,t.isRef)
    ranges := writtenRanges x.tree
    ctx := { params, written := (row.filter (·.cat == .writes)).map (·.root)
             consts := b.constantNames, results := [(res.name,ty)] } }
  let d := localDerives b r.outer r.code.base.params I
  let reads := (owedAtEntry contract).filterMap fun (earlier,o) =>
    let st := stateAtEntry σ { sig with ctx := {}, contract := { contract with requires := earlier, ensures := [] } }
    if d st o then none else some (declarationFailure .requirement "REL-6" name)
  let actuals ← targets.mapM (signatureOf b r.outer σ some)
  let bound := actuals.flatMap fun a => bindingFailures d sig a ty
  return signatureFailures d sig ty ++ reads ++ bound

/-- FN-4 binds a raw argument even when the function never calls it.
Use the expanded binder order (including interface groups) and the whole
instance of the argument. Group entries are checked at their declaration. -/
def rawBindingFailures (r : Parallel) (c : Callable) : Option (List Failure) := do
  if c.inst.fns.isEmpty then return []
  let b := r.built.parts
  let (m, f, d) ← declarationOf b.raw c.inst.fn
  let gs := d.header.generics
  if !gs.any (·.kind == "fn") then return []
  let sc := NameScope.of b.given.modules b.given.types b.raw m f d
  let names := fnBinders sc
  let (ts, cs) ← instanceArgs b.inv (typeBinders gs).length c.inst.tys
  let fs ← instanceFns b.inv c.inst.fns
  let decl ← declarationNode b.trees f d
  let params ← ReadRecords.child? decl "generics"
  let mut failures := []
  for g in gs do
    if g.kind == "fn" then
      let k ← names.findIdx? (· == g.name)
      let key ← c.inst.fns[k]?
      let actual ← r.built.callables.find? (·.inst == key)
      let site ← g.site
      let sig ← g.fnSig
      let param ← (ReadRecords.children params "gparam").find? (fun t => ReadRecords.nodeSpan f t == site)
      let tree ← ReadRecords.child? param "fn_sig"
      -- Supply the declaration follower for reparsing the resolved contract.
      let last ← tree.tokens.getLast?
      let input : MemberInput := ⟨sc, ⟨g.name, sig, site⟩, tree,
        ⟨.punct, ";", last.stop, last.stop + 1⟩, some (c.inst, ts, cs, fs)⟩
      failures := failures ++ (← input.failures r [actual])
  return failures

def Parallel.memberFailures (r : Parallel) : Option (List Failure) := do
  let ms ← r.built.memberInputs
  let groups ← ms.mapM fun x => x.failures r (x.targets r.built)
  let raw ← r.built.callables.mapM (rawBindingFailures r)
  return groups.flatten ++ raw.flatten

/-- REL-5 condition 7 is a question about all exits of one body. Checking
what each exit owes separately cannot detect an unselected route. -/
def bodySelectionFailures {σ : StateSetting} (derives : State σ → Obligation → Bool)
    (sig : EntrySig σ) (ends : List ExitInfo) : List Failure :=
  let posts := ((invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .postcondition)).length
  let variants := sig.contract.ensures.map fun e => e.route.bind fun rt =>
    sig.ctx.results.findSome? fun (x,ty) =>
      if rt.result.all (· == x) then (σ.variants ty).bind (indexIn rt.variant) else none
  match selectionFailure false ends variants posts with
  | none => []
  | some failure => if Uninhabited derives (stateAtEntry σ sig) then [] else [failure]

/-- A named constant forms its value even when no body uses the name.
Check INV-2 at that type before relying on its carried invariants. -/
def Built.constantLimits (b : Built) : List Failure :=
  let c := b.carrying
  b.constants.filterMap fun x =>
    match x.id with
    | .parameter .. => none
    | .named decl =>
      match c.judged (.owned x.type) with
      | .ok _ => none
      | .error e =>
        some (declarationFailure .typeInvariant "INV-2"
          s!"{decl.text} carries {e.item.inv.name} on more than {16 * e.ways} paths")

def Parallel.contractFailures (r : Parallel) : List Failure :=
  let exits := r.symbolic.exits
  let derives := localDerives r.built r.outer r.code.base.params r.input
  r.built.constantLimits ++ r.built.callables.flatMap fun c =>
    if !c.bodied then [] else
    match signatureOf r.built r.outer r.input.chapterSetting some c with
    | none => []
    | some sig =>
      let names := (r.built.source.fn? c.name).toList.flatMap (invariantNames · (factNames sig.contract))
      let ends := (exits.filter (·.point.fn == sig.fn)).map (·.info)
      names ++ signatureFailures derives sig (c.result r.built.parts).2 ++
        bodySelectionFailures derives sig ends

end Kernel.ReadProgram
