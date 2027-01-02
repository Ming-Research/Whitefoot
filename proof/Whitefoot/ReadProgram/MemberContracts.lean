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

/-- The signature as a declaration of its own, its contract in the names of the
source, where it writes one. -/
def MemberInput.written (x : MemberInput) (b : Built) : Option (Option Tree) := do
  let some t := ReadRecords.child? x.tree "contract_block" | return none
  let out := rewrite { scope := x.scope, name := b.parts.name, inst := x.inst } (ReadRecords.steps t) {} t
  guard out.unread.isEmpty
  -- A contract block ends before the semicolon in the containing declaration.
  -- Parse the resolved tokens with that follower, as for a function without a body.
  let ts := (x.tree.kids.takeWhile (·.prod != "contract_block")).flatMap Tree.tokens
  let .ok decl := derive "fn_decl" (ts ++ out.toks ++ [x.terminator]) | none
  return some decl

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

/-- A call of a declared function at its own entry. Reference parameters
already have captures. Read by-value parameters in that same state. -/
def declarationCall {σ : StateSetting} (sig : EntrySig σ) (ty : σ.Ty) : State σ × CallInfo σ := Id.run do
  let mut st := stateAtEntry σ sig
  let mut values := []
  let mut refs := []
  for ((x,_,ref),y) in sig.params.zip sig.contract.params do
    if ref then
      refs := refs ++ [(y,(formalReads σ sig x).capture)]
    else
      let arg := st.unused ("argument " ++ x)
      st := st.readInto arg x []
      values := values ++ [(y,st.canon arg)]
  return (st, { callee := sig.fn, contract := sig.contract, values, refs
                result := st.unused "declaration result", resultTy := ty, ctx := sig.ctx
                site := "declaration call" })

/-- Use the ordinary continuation's result invariants and changes of
version. In particular, writing x can establish x^ = entry(x)^ + 1. -/
def routeConflict {σ : StateSetting} (derives : State σ → Obligation → Bool)
    (sig : EntrySig σ) (ty : σ.Ty) : Bool :=
  let (st,info) := declarationCall sig ty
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

/-- The const parameters of the declaration that writes the signature, each
with its type. At an instance each is its argument instead. Without one a
clause holds for every value, so the parameter is a value given at the entry. -/
def MemberInput.constants (x : MemberInput) : List (String × MT) :=
  if x.inst.isSome then [] else
    (constBinders x.scope.d.header.generics).filterMap fun n => (constParamTy x.scope n).map fun t => (n,.owned t)

/-- What a signature without a body owes by itself: the form of its row and its
clauses, and that its clauses can hold together. What a function bound to it
owes is asked of each binding (`bindingRejections`).

Do not drop an entry when a value parameter was used as a row root.
EFF-1 checks the mode even for a whole root with no suffix. -/
def MemberInput.failures (x : MemberInput) (r : Parallel) : Option (List Failure) := do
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
  let written ← x.written b
  if !faults.isEmpty then return faults
  let some tree := written | return []
  let block ← writtenBlock tree
  if block.requires.isEmpty && block.ensures.isEmpty then return []
  -- A route of one result of several is unread, as at a function's own (`unreadContract`).
  guard (s.results.length == 1 || block.ensures.all (·.route.isNone))
  let es ← entries.mapM (readEntry b.inv params)
  let I := memberInput r.input name es
  let σ := I.chapterSetting
  let params := x.constants ++ params
  let call : Callable := {
    inst := { fn := .decl x.scope.m x.scope.d.name, tys := [], fns := [] }, name, site := x.member.site
    bodied := false, formal := true, params, results := s.results.map fun p => (p.name,x.param p)
    waits := s.waits, row := es, tree := some tree, unread := [] }
  guard (!call.results.any fun p => p.2 matches .unread _)
  let contract ← call.contract b.parts σ.toRelSetting some
  let (result,ty) := call.result b.parts
  let sig : EntrySig σ := {
    fn := name, contract, params := params.map fun (n,t) => (n,t,t.isRef)
    ranges := writtenRanges x.tree
    ctx := { params, written := (row.filter (·.cat == .writes)).map (·.root)
             consts := b.constantNames, results := [(result,ty)] } }
  let d := localDerives b r.outer r.code.base.params I
  let reads := (owedAtEntry contract).filterMap fun (earlier,o) =>
    let st := stateAtEntry σ { sig with ctx := {}, contract := { contract with requires := earlier, ensures := [] } }
    if d st o then none else some (declarationFailure .requirement "REL-6" name)
  return signatureFailures d sig ty ++ reads

/-- The same of each function parameter a function writes, at an instance of it.
The members of a group are asked at their interface. -/
def formalFailures (r : Parallel) (c : Callable) : Option (List Failure) := do
  if c.inst.fns.isEmpty then return []
  let b := r.built.parts
  let (m, f, d) ← declarationOf b.raw c.inst.fn
  let gs := d.header.generics
  if !gs.any (·.kind == "fn") then return []
  let sc := NameScope.of b.given.modules b.given.types b.raw m f d
  let (ts, cs) ← instanceArgs b.inv (typeBinders gs).length c.inst.tys
  let fs ← instanceFns b.inv c.inst.fns
  let decl ← declarationNode b.trees f d
  let params ← ReadRecords.child? decl "generics"
  let mut failures := []
  for g in gs do
    if g.kind == "fn" then
      let site ← g.site
      let sig ← g.fnSig
      let param ← (ReadRecords.children params "gparam").find? (fun t => ReadRecords.nodeSpan f t == site)
      let tree ← ReadRecords.child? param "fn_sig"
      -- Supply the declaration follower for reparsing the resolved contract.
      let last ← tree.tokens.getLast?
      let input : MemberInput := ⟨sc, ⟨g.name, sig, site⟩, tree,
        ⟨.punct, ";", last.stop, last.stop + 1⟩, some (c.inst, ts, cs, fs)⟩
      failures := failures ++ (← input.failures r)
  return failures

def Parallel.memberFailures (r : Parallel) : Option (List Failure) := do
  let ms ← r.built.memberInputs
  let groups ← ms.mapM fun x => x.failures r
  let raw ← r.built.callables.mapM (formalFailures r)
  return groups.flatten ++ raw.flatten

def Parallel.contractFailures (r : Parallel) : List Failure :=
  r.built.callables.flatMap fun c =>
    if !c.bodied then [] else
    match signatureOf r.built r.outer r.input.chapterSetting some c with
    | none => []
    | some sig =>
      let names := (r.built.source.fn? c.name).toList.flatMap (invariantNames · (factNames sig.contract))
      names ++ signatureFailures (localDerives r.built r.outer r.code.base.params r.input)
        sig (c.result r.built.parts).2

end Kernel.ReadProgram
