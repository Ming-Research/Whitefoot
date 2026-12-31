module

public import Whitefoot.DescribeProof.CalleeEnds.Produced
public import Whitefoot.DescribeProof.Expressions.StageRows
public import Whitefoot.DescribeProof.RootTypes.Stmt

/-!
# Typing the expression a function returns (part L8, #2189)

Use the equation for the original statement even when the row reads
held parts. The equation identifies the type of a forwarded
call or of the value allocated by a constructor.
-/

@[expose] public section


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
