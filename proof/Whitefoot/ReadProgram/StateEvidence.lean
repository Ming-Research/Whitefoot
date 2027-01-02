module

public import Whitefoot.ReadProgram.ReadingEvidence
public import Whitefoot.ReadProgram.OperationNames
public import Whitefoot.ReadProgram.LiteralOrigins
public import Whitefoot.ReadProgram.JudgedKeys

/-! # Assembly of the state reading for an accepted body and judged transfers -/

@[expose] public section


namespace Kernel.ReadProgram.Laws

/-- The projections outside the expression, place and operation reading. -/
structure OtherState {σ : StateSetting} (src : Source) (prm : RowParams) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : Prop where
  /-- `Reader.CallsDirect`, a condition of the whole-run statements, gives it.
  The proof of the other runs removes it (S5-PREMISES/2267.md). -/
  direct : ∀ caller e, sp.formalOf caller e = none
  instanceResults : InstanceResultsRead src prm sp
  parts : PartsMovedDirectly src
  returned : ∀ f ∈ src.fns, ∀ x ∈ statementsOf f, x.2.stmt.prod = "return_stmt" →
    ∀ e ∈ x.2.stmt.kids.filter (·.prod == "expr"), borrowedOutright e = none
  derived : ∀ d ∈ src.decls, d.Readable
  functions : ∀ f ∈ src.fns, ∃ d ∈ src.decls, d.prod = "fn_decl" ∧ readFn d = f
  functionKeys : (src.fns.map (·.name)).Nodup
  keys : ∀ f ∈ src.fns, (bindingRoots f).Nodup
  entry : ∀ f ∈ src.fns, ∃ sig, sp.entry f = some sig ∧ sig.fn = f.name ∧
    sig.params.map (·.1) = f.params ∧ ∀ p ∈ sig.params, p.2.2 = f.refParams.contains p.1
  contract : ∀ d ∈ src.decls, d.prod = "fn_decl" → (readFn d).results.length = 1 →
    (sp.entry (readFn d)).map (·.contract) = readContract sp d ∧ (writtenContract d).isSome = true ∧
      (sp.declared (readFn d).name).isSome = true
  declared : ∀ f ∈ src.fns, ∀ d, sp.declared f.name = some d → ∃ sig, sp.entry f = some sig ∧
    d.params = f.params ∧ d.contract = sig.contract ∧
    d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy]
  listed : ∀ f ∈ src.fns, ∀ sig, sp.entry f = some sig → sig.formed = true → sig.ListsRuns
  routeNames : ∀ name d, sp.declared name = some d → RouteNamesApart σ d.contract
  rows : RowsRead src prm sp
  known : ReferencesRead src prm
  carried : (∀ d ∈ src.decls, (writtenInvariants d).isSome = true) ∧
    ((∀ d ∈ src.decls, writtenInvariants d = some []) → ∀ t : σ.Ty, σ.carries t = [])
  carriers : StructCarriers σ
  headers : HeadersRead src prm sp
  locals : LocalsRead src prm sp
  separations : SeparationsRead src prm sp
  constants : ∀ (x : String) (ty : σ.Ty) (k : Option Int), σ.constant x = some (ty, k) →
    σ.referent ty = none ∧ ∃ w, (x, w) ∈ bound ∧ σ.typed w ty = true ∧
      ∀ z, k = some z → ∃ bits signed, w = .int bits signed z
  words : ∀ z : Int, σ.typed (.int 64 false z) (σ.int 64 false) = true → inRange 64 false z = true
  step : sp.litTy (.int 64 false 1) = some (σ.int 64 false)
  arguments : ArgumentsWritten src prm
  parameters : ∀ f ∈ src.fns, ∀ x ∈ f.params, referentBinding x = none ∧ declaredInBody x = false
  required : ∀ f ∈ src.fns, ∀ sig d, sp.entry f = some sig → sp.declared f.name = some d → ∀ x c,
    (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx →
      (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting d.ctx

variable {g : Given} {program : SourceProgram} {r : Parallel}
local notation "prm" => r.code.base.params
local notation "src" => r.built.source
local notation "sp" => r.params
open ReadBodies
local instance stateDecEq : DecidableEq Ty := Ty.decEq

structure StateLinks (program : SourceProgram) (derives : State r.input.chapterSetting → Obligation → Bool) : Prop where
  boundary : ∀ ⦃pt : SourcePt⦄ ⦃f : SourceFn⦄ ⦃pi : PosInfo⦄ ⦃marked : Option String⦄ ⦃e : Tree⦄
      ⦃t : CallTarget⦄ ⦃as : List Tree⦄, (src).fn? pt.fn = some f → posInfo f pt.pos = some pi →
        InstanceExpression prm src pt pi marked e → instanceOf? prm src pt.fn marked e = some (t,as) →
        AtStatement r.built r.calls f pt.pos (BoundaryCall r.built r.input t as)
  keys : ∀ f ∈ (src).fns, ∀ p ∈ typedExprs f, ∀ ck name,
    p.2.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) = .operation name →
    KeySite r derives name (callTargs ck)
  operands : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ atom ∈ valueOperands prm src x.2,
    ∃ (a : At Ty), ∃ before after v, a.f = f ∧ a.pos = x.1 ∧
      (atomOf a (fuelOf atom) atom).run before = .ok (.val v,after)
  empty : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ ck k, x.2.kids = [.node "call" ck] →
    resolveCall prm src (.node "call" ck) = .construction k [] →
    AtStatement r.built r.calls f x.1 (∃ a : At Ty, a.inp.prm = prm ∧ a.inp.src = src ∧ Finishes (valueOf a x.2))
  literals : ∀ d ∈ (src).decls, ∀ t ∈ d.tokens, ∀ v, literalValue t = .ok v →
    Copied r.built program t ∨ (literalShape? t).any LiteralShape.legal = true ∨ ConstOrigin v

structure OtherTypes : Prop where
  signatures : ∃ typeAt : Tree → Option MT, ∀ d ∈ (src).decls, d.prod = "fn_decl" →
      (∀ n ∈ (writtenParams d).map (·.2.1) ++ (writtenResults d).map (·.2), (typeAt n).isSome = true) ∧
        Fixes (signatureEquations sp typeAt d)
  entries : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ (p m set : Tree) (ty : MT),
      borrowedOutright x.2 = some p → entriesBorrow? ((prm).key src) p = some (m,set) →
      (sp).exprTy f x.1 x.2 = some ty → EntriesTyped sp f x.1 m set ty

/-- Release information changes the walk of places. Formal lookup reads
only the token, the formal table and the declarations. -/
private theorem releasedFormal (b : Built) (o : Outer) (base : RowParams)
    (bs : ReadBodies.ReadBodies Ty) (tc : TypeCells Ty) (caller : String) (e : Tree) :
    (stateParams b o (bs.params tc base) (chapterInput b o (bs.params tc base))).formalOf caller e =
      (stateParams b o base (chapterInput b o base)).formalOf caller e := by
  unfold SourceStateParams.formalOf
  split <;> rfl

/-- Installing the ownership release functions preserves call resolution
and the declarations selected by the state reader. -/
theorem operationsDirect (read : readParallel g program = .ok r) :
    DescribeProof.OperationsDirect prm sp src := by
  obtain ⟨_, params⟩ := releases read
  unfold Parallel.params Parallel.input
  rw [params, (parallelSource read).2.1, (parallelSource read).1]
  intro e ck row d kids op declared caller
  rw [releasedFormal]
  exact Declarations.operationsDirect (g := g) (p := program) e ck row d kids op declared caller

/-- Completeness gives a listed chain at each formal token. In particular
the formal denotes a callable rather than a supplied operation. -/
theorem formalRows (read : readParallel g program = .ok r) (complete : r.unread = []) :
    (sp).FormalRows := by
  obtain ⟨built, outer, _, _, _, clear⟩ := parallelSource read
  have data := (clear complete).1
  simp only [unreadData, Built.unread, List.append_eq_nil_iff] at data
  have linked : (outerOf (builtOf g program)).unread = [] := data.2.1.1.1.1.1.2
  obtain ⟨_, params⟩ := releases read
  unfold Parallel.params Parallel.input
  rw [params, outer, built]
  intro caller e name d found
  rw [releasedFormal] at found
  exact Declarations.formalRows (g := g) (p := program) linked caller e name d found

theorem stateReading (read : readParallel g program = .ok r)
    (derives : State r.input.chapterSetting → Obligation → Bool)
    (ok : letI := r.built.typeSys; Accepted r.calls.functions r.calls.nodeStates)
    (states : stateRejections sp src r.symbolic derives = [])
    (t : TypeLinks (r := r)) (p : PlaceLinks (r := r)) (s : StateLinks (r := r) program derives)
    (types : OtherTypes (r := r)) (places : OtherPlaces (r := r))
    {bound : List (String × Owned)} (other : OtherState src prm sp bound) :
    Kernel.StateReading src prm sp bound := by
  refine {
    other with
    operationsDirect := operationsDirect read
    formalRows := fun caller e _ _ found => by
      rw [other.direct caller e] at found
      cases found
    table := ?_
    operation := ?_
    instanceArguments := StateReading.instanceArguments _ _ _ r.calls ok s.boundary
    rowKeys := StateReading.rowKeys r derives read states s.keys
    borrows := StateReading.borrows _ _ s.operands
    nullary := StateReading.nullary _ _ r.calls ok s.empty
    total := ?_
    occurrence := StateReading.occurrence r.built r.outer prm r.input
    always := StateReading.always r.built r.outer prm r.input
    lengths := StateReading.lengths r.input
    literals := StateReading.literals r.built r.outer prm r.input ?_
    types := typesRead read ok t types.signatures types.entries
    places := placesRead read ok t p places
    references := StateReading.references r.built r.outer prm r.input
    states := StateReading.states r.built r.outer prm r.input
    counts := StateReading.counts r.input
    integers := StateReading.integers r.input
    unmeasured := StateReading.unmeasured r.input
    cells := StateProof.chapterCells r.input
    least := rfl }
  · obtain ⟨tc,h⟩ := releases read
    rw [h]
    exact StateReading.table r.built r.outer (selectedOf r.built)
  · obtain ⟨tc,h⟩ := releases read
    rw [h]
    exact StateReading.operation r.built r.outer (selectedOf r.built) r.input
  · obtain ⟨tc,h⟩ := releases read
    unfold Parallel.params
    rw [h,(parallelSource read).2.1,(parallelSource read).1]
    exact StateReading.total g program _ r.input
  · intro d hd tok ht v eq
    exact (s.literals d hd tok ht v eq).elim (fun copy => .inl (copiedLegal copy eq)) id

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws

/-- Package dependent parameters together so that one equality identifies
the code and the state judgment of the abstract reader. -/
structure StateView where
  setting : StateSetting
  source : Source
  params : RowParams
  state : SourceStateParams setting
  derives : State setting → Obligation → Bool

def StateView.judged (v : StateView) : Prop :=
  stateRejections v.state v.source (srcCode v.params v.state v.source) v.derives = []

def StateView.reads (bound : List (String × Owned)) (v : StateView) : Prop :=
  Kernel.StateReading v.source v.params v.state bound

structure CallView where
  T : Type
  eq : DecidableEq T
  sys : TypeSys T
  C : Type
  clauses : ContractReads C
  functions : Prog T C
  nodes : String → Nat → OverlapAt T

def CallView.judged (v : CallView) : Prop :=
  letI := v.eq
  letI := v.sys
  letI := v.clauses
  Accepted v.functions v.nodes

variable (R : Reader) {g : Given} {program : SourceProgram} {r : Parallel}
local instance concreteEq : DecidableEq Ty := Ty.decEq

def stateView (p : SourceProgram) : StateView :=
  ⟨R.setting p,R.source p,R.params p,R.stateParams p,R.derives p⟩

def callView (p : SourceProgram) : CallView :=
  ⟨R.BodyTy,R.bodyTyEq,R.bodyTypes p,R.Clause,R.clauseReads,R.functions p,R.nodeStates p⟩

/-- Supply the reading premise of SitePremises. The calls and transfers are
judged by acceptance, once on the tables of the same program. -/
theorem readsOfAccepted (read : readParallel g program = .ok r)
    (accepts : R.Accepts program)
    (derives : State r.input.chapterSetting → Obligation → Bool)
    (code : stateView R program =
      ⟨r.input.chapterSetting,r.built.source,r.code.base.params,r.params,derives⟩)
    (calls : callView R program =
      ⟨Ty,Ty.decEq,r.built.typeSys,RelClause,inferInstance,r.calls.functions,r.calls.nodeStates⟩)
    (t : TypeLinks (r := r)) (p : PlaceLinks (r := r)) (s : StateLinks (r := r) program derives)
    (types : OtherTypes (r := r)) (places : OtherPlaces (r := r))
    (other : OtherState r.built.source r.code.base.params r.params
      (Code.consts (P := SourcePt) (R.code program))) :
    R.Reads program := by
  have ok : (callView R program).judged := accepts.calls
  have judged : (stateView R program).judged := accepts.states
  change StateView.reads (Code.consts (P := SourcePt) (R.code program)) (stateView R program)
  rw [calls] at ok
  rw [code] at judged ⊢
  exact stateReading read derives ok judged t p s types places other

end Kernel.ReadProgram.Laws
