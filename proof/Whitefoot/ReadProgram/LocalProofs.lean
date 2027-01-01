module

public import Whitefoot.ReadProgram.Calls
public import Whitefoot.LocalRanges

@[expose] public section


namespace Kernel.ReadProgram

def sameUse : ProofUse → ProofUse → Bool
  | .cmp o x y, .cmp p u v => o == p && x == u && y == v
  | .named n xs, .named m ys => n == m && xs == ys
  | .scaled n o x y, .scaled m p u v => n == m && o == p && x == u && y == v
  | _, _ => false

def afterProducts {σ : StateSetting} (sp : SourceStateParams σ)
    (st : State σ) (acts : List (Act σ)) (made : HeldProducts) : HeldProducts := Id.run do
  let mut here := st
  let mut acc := made
  for act in acts do
    let next := here.perform act
    if let .row name r [a,b] _ := act then
      let x := here.canon a
      let y := here.canon b
      if (rowKeyParts r).1 == "*" && !acc.hasPair x y &&
          (judgeRowAct sp ObligationProblem.derives here r [a,b]).isEmpty then
        acc := (x,y,next.canon name) :: acc
    here := next
  return acc

def incomingProducts {σ : StateSetting} (sp : SourceStateParams σ)
    (states : List (SPt × State σ)) (available : List (SPt × HeldProducts))
    (into : Into σ SPt) : HeldProducts :=
  let arms : List HeldProducts := into.edges.map fun (q, acts) =>
    match states.lookup q with
    | none => []
    | some st =>
      let made := afterProducts sp st acts ((available.lookup q).getD [])
      match into with
      | .continuation _ _ info after =>
        afterProducts sp (callContinuation _ (st.applyAll acts) info) after made
      | _ => made
  match arms with
  | [] => []
  | first :: rest => first.filter fun (x,y,_) => rest.all fun arm => HeldProducts.hasPair arm x y

/-- Match the actual plain entry and delivery facts with their lifted
declarations. Bind the saved values, including indices of copied parts. -/
def capturedRanges (b : Built) (o : Outer) (prm : RowParams)
    (f : SourceFn) {σ : StateSetting} (st : State σ) : Option (List LaunchRange) := do
  if !st.facts.any (fun g => g.plain && (g.source == .entry || g.source == .call) &&
      (g.stated matches .range _)) then return []
  let J := chapterInput b o prm
  let sp := stateParams b o prm J
  let code := srcCode prm sp b.source
  let positions := fun (ctx : PlaceCtx J.chapterSetting.toRelSetting) k =>
    (invariantPositions J.chapterSetting.toRelSetting ctx).filter (·.2.2 == k)
  let entries := (sp.entry f).toList.flatMap fun sig =>
    ((positions sig.ctx .requirement).zip (entryInvariants J.chapterSetting sig)).zipIdx.map fun ((p, body), i) =>
      RangeOrigin.mk .entry s!"entry invariant {i}" p.1 p.2.1 body
  let origins := entries ++ code.continuations.flatMap fun (_, _, info) =>
    ((positions info.ctx .postcondition).zip info.carriedPosts).zipIdx.map fun ((p, body), i) =>
      RangeOrigin.mk .call s!"{info.site} invariant {i}" p.1 p.2.1 body
  let pairs := origins.flatMap fun origin => match origin.lifted.inv with
    | .rel .. => []
    | .range .. =>
      (st.facts.filter fun g => g.source == origin.source && g.id == origin.id && g.plain).map (origin, ·)
  pairs.mapM fun (origin,g) => do
    guard (g.stated.names.all st.isVal)
    let receiver ← g.stated.names.find? fun v =>
      let value := fun x => if x == origin.root then some v else none
      g.stated.same (origin.written.toValues { name := value, deref := value })
    let owner ← origin.lifted.owner.ownedTy?
    let live := (b.carrying.declared owner).zipIdx.filter fun (i,_) => !b.carrying.inactive owner i
    let (i,rank) ← live[origin.lifted.rank]?
    let inv := origin.lifted.inv
    guard (i.name == inv.name && i.binder == inv.binder && i.stated.same inv.stated)
    return { origin, rank, receiver, fact := g }

def localBase (made : HeldProducts) (b : Built) (I : ChapterInput)
    (ctx : PlaceCtx I.chapterSetting.toRelSetting) (ranges : List LaunchRange) :
    CertSetting I.chapterSetting.toRelSetting (stateDerivation I.chapterSetting ObligationProblem.derives) where
  basis := fun (st : State I.chapterSetting) => basisDecides st
  outcome := fun _ _ => (.unproved, "")
  products := fun _ => made.map fun (x,y,v) => (.name x,.name y,.name (heldName v))
  same := fun (st : State I.chapterSetting) => sameValue st
  declared := fun t : MT => (t.ownedTy?.map b.carrying.declared).getD []
  held := fun (st : State I.chapterSetting) fact vals => do
    let .typeRange binder c := fact | none
    let v :: args := vals | none
    let t ← typeOf I.chapterSetting.toRelSetting (ctx.rootTy .localInvariant []) v
    ranges.findSome? fun h => h.instanceOf st t binder c v args

/-- Keep the first certificate failure distinct from an unproved target. -/
structure LocalResult where
  passed : Bool
  failure : Option PrfRejection := none
  stepsPassed : Bool := false

/-- Resolve the certificate's source offset before looking up any saved
facts. Also check that the target and uses are the ones at that point. -/
def judgeWithProducts (made : HeldProducts) (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput)
    (st : State I.chapterSetting) (ob : Obligation) : LocalResult :=
  match ob with
  | .holds .localInvariant offset target (some steps) =>
    let sp := stateParams b o prm I
    let checks : List LocalResult := b.source.fns.flatMap fun f => (statementsOf f).filterMap fun (pos,_) => do
      let inv ← sp.localInvariant f pos
      guard (inv.proofOffset == offset)
      let uses ← inv.certificate
      guard (target.same (.rel inv.rel) && uses.length == steps.length &&
        (uses.zip steps).all fun (x,y) => sameUse x y)
      let l := LocalScope.atPoint sp f pos
      let gone := ((b.callable? f.name).map fun c => b.parts.inactiveNames c.inst).getD []
      let sc := l.scope (rs := I.chapterSetting.toRelSetting)
        { ctx := { st.placeCtx target with consts := b.constantNames, pending := pendingAt f pos }
          concrete := if gone.isEmpty then none else some fun
            | .named n _ => gone.contains n
            | _ => false }
      let ranges ← capturedRanges b o prm f st
      let cfg := l.setting (localBase made b I sc.ctx ranges)
      let names := made.map (·.2.2) ++ ranges.flatMap (·.fact.stated.names) ++ CertifiedAt.copiedOffsets st ranges
      let bound := names.eraseDups.foldl (init := l.bindReads st) fun t v =>
        if st.isVal v then boundTo t (heldName v) v else t
      let judge := StepJudge.at cfg sc bound
      let inactive := fun (s : FormedStep) => match s.named with
        | some (fact, v :: _) =>
          (typeOf I.chapterSetting.toRelSetting (sc.ctx.rootTy .localInvariant []) v).any fun t =>
            t.ownedTy?.any fun u => match fact with
            | .typeRel n x r => b.carrying.inactive u (.rel n x r)
            | .typeRange x c => b.carrying.inactive u (.range x c)
            | .range _ => false
        | _ => false
      let form := fun us => (judge.form us).map fun ss => ss.filter fun s => !inactive s
      return match judgeProofSteps { judge with form } (cfg.basis bound target) steps with
      | .ok rels => { passed := ObligationProblem.derives bound (.entails rels target), stepsPassed := true }
      | .error e => { passed := false, failure := some e }
    (checks.find? (!·.passed)).getD { passed := !checks.isEmpty }
  | _ => { passed := ObligationProblem.derives st ob }

def withProducts (made : HeldProducts) (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput)
    (st : State I.chapterSetting) (ob : Obligation) : Bool :=
  (judgeWithProducts made b o prm I st ob).passed

/-- Walk the same transfers as statesOf, carrying the products alongside.
Earlier proved invariants can establish the domain of later products. -/
def localResult (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput) :
    State I.chapterSetting → Obligation → LocalResult :=
  let sp := stateParams b o prm I
  let c := srcCode prm sp b.source
  let products := Thunk.mk fun _ => Id.run do
    let mut states : List (SPt × State I.chapterSetting) := []
    let mut available : List (SPt × HeldProducts) := []
    let mut proofs := []
    for p in c.order do
      let into := SymCode.into c p
      let made := incomingProducts sp states available into
      if let .invariant q acts inv _ := into then
        if let some st := states.lookup q then
          proofs := ((inv.proofOffset, productHistory (st.applyAll acts)), made) :: proofs
      if let some st := transfer I.chapterSetting (withProducts made b o prm I) (fun q => states.lookup q) into then
        states := (p, st) :: states
        available := (p, made) :: available
    return proofs
  fun st ob =>
    match ob with
    | .holds .localInvariant offset _ (some steps) =>
      if steps.any (fun | .scaled .. => true | _ => false) then
        match products.get.lookup (offset, productHistory st) with
        | some made => judgeWithProducts made b o prm I st ob
        | none => { passed := false }
      else judgeWithProducts [] b o prm I st ob
    | _ => { passed := ObligationProblem.derives st ob }

def localDerives (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput) :
    State I.chapterSetting → Obligation → Bool :=
  let judge := localResult b o prm I
  fun st ob => (judge st ob).passed

/-- A missing interpretation of an unconditional type range at a
certificate leaves the program outside the reader's domain. -/
def certificatesRead (b : Built) (o : Outer) (prm : RowParams) : Bool :=
  let I := chapterInput b o prm
  let sp := stateParams b o prm I
  let c := srcCode prm sp b.source
  let states := Thunk.mk fun _ => statesOf c (localDerives b o prm I)
  c.table.all fun (q,into) => match into with
    | .invariant p acts inv _ =>
      inv.certificate.isNone || (b.source.fn? q.fn).any fun f =>
        (states.get.lookup p).any fun st => (capturedRanges b o prm f (st.applyAll acts)).isSome
    | _ => true

end Kernel.ReadProgram
