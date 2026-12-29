import Whitefoot.DescribeProof.CalleeEnds.Produced
import Whitefoot.DescribeProof.Expressions.StageRows
import Whitefoot.DescribeProof.RootTypes.Stmt

/-!
# Typing the expression a function returns (part L8, #2189)

Use the equation for the original statement even when the row reads
held parts. For a forwarded call this identifies the callee's result
type with the enclosing declaration's. For a constructor it identifies
the type of the newly allocated value.
-/

namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {s0 s e : Tree} {m : PartMove}
  {rd : ActReads σ} {P : Prop} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

theorem return_evals (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) (here : pos ∈ fnPositions f)
    (stands : stmtAt f.body pos = some s0) (back : Back s0 m s) (row : RowReads prm sp src f pos m P rd)
    (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    {ty : σ.Ty} (result : (sp.declared f.name).map (·.resultTy) = some ty) :
    (pos, m.written e) ∈ typedExprs f ∧ Evals prm sp src f.name P rd (nameTy sp f pos m rootTy) e ty := by
  have original := back.prod.symm.trans kind
  have expr : s0.stmt.kids.filter (·.prod == "expr") = [m.written e] := by
    rw [back.kids, filter_back back.atoms, one]
    rfl
  have mem : m.written e ∈ s0.stmt.kids.filter (·.prod == "expr") := by rw [expr]; exact List.mem_cons_self
  obtain ⟨kid, is⟩ := List.mem_filter.1 mem
  have typed := CallPoints.returned_typed reads hf stands original kid (eq_of_beq is)
  refine ⟨typed, evals reads laws hf map row typed ?_⟩
  refine reads.types.passed f hf ((sp.declared f.name).map (·.resultTy), sp.exprTy f pos (m.written e)) ?_ ty result
  unfold passedEquations statementsOf
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨(pos, s0),
    List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩))
  simp [original, expr]

variable {B : String → Option σ.Ty} {st : State σ} {ty : σ.Ty} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {x : String} {acts : List (Act σ)}

theorem returned_call (laws : StateLaws σ) (wf : WF st) (ev : Evals prm sp src f.name P rd B e ty)
    {dc : DeclaredCall σ} (declared : declaredCall? prm sp src f.name e = some dc)
    {value : String → Tree → Option (List (Act σ) × String)} {nm : String → String}
    {site : String} {before : List (Act σ)} {info : CallInfo σ}
    (call : callInfoBy value dc nm x site = some (before, info)) (formed : info.formedIn st = true)
    {input : ArrivalAt σ} {result : RootEntry σ.toRelSetting} (given : ResultEntry σ info result)
    (after : (callContinuation σ st info).actsFormed acts = true)
    (taken : ActsTaken σ (callContinuation σ st info) acts a b (FromCall st info input a result.held prior) out) :
    Produced ((callContinuation σ st info).applyAll acts) out x ty := by
  obtain ⟨name, type⟩ := info_result call
  rw [← name, ← ev.decl declared, ← type]
  exact produced_call laws wf formed given after taken

theorem returned_constructor (laws : StateLaws σ) (wf : WF st) (ev : Evals prm sp src f.name P rd B e ty)
    {ck : List Tree} {k : Nat} {fields : List String} (call : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .construction k fields)
    {fuel : Nat} {v : String} (eval : exprActs prm sp src rd σ.truth fuel x e = some (acts, v))
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out) :
    Produced (st.applyAll acts) out x ty ∧ Tagged (st.applyAll acts) x k := by
  obtain ⟨act, mem, made⟩ := construction_makes call resolved eval
  refine ⟨?_, makes_in laws wf formed mem made⟩
  cases fields with
  | nil =>
    simp only [exprActs, call, resolved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at eval
    obtain ⟨_, read, rfl, _⟩ := eval
    obtain rfl := Option.some.inj (read.symm.trans ev.reads)
    exact allocated_in laws wf formed taken List.mem_cons_self (.literal _)
  | cons field fields =>
    simp only [exprActs, call, resolved, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at eval
    obtain ⟨_, _, t, read, fs, _, rfl, _⟩ := eval
    obtain rfl := Option.some.inj (read.symm.trans ev.reads)
    exact allocated_in laws wf formed taken (List.mem_append_right _ List.mem_cons_self) (.construct k fs)

end Kernel.DescribeProof.CalleeEnds
