module

public import Whitefoot.DescribeProof.CalleeEnds.Operation
public import Whitefoot.DescribeProof.CalleeEnds.ReturnTypes
public import Whitefoot.DescribeProof.Expressions.Values

/-!
# The type of a returned expression (part L8, #2189)

A move can leave a write after the act that read its value. The same
argument that types the operands of a row applies to that earlier read.
An exchange instead gives a unit literal after both writes.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend LedAlike

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos : SPos} {e : Tree} {m : PartMove}
  {rd : ActReads σ} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {st : State σ} {ty : σ.Ty} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
  {x v : String} {acts : List (Act σ)} {fuel : Nat}

theorem returned_exchange (laws : StateLaws σ) (wf : WF st) {ck : List Tree}
    (call : e.kids = [.node "call" ck]) (resolved : resolveCall prm src (.node "call" ck) = .exchange)
    (unit : rd.litTy .unit = some ty)
    (eval : exprActs prm sp src rd σ.truth fuel x e = some (acts, v))
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out) :
    Produced (st.applyAll acts) out x ty := by
  simp only [exprActs, call, resolved] at eval
  obtain ⟨⟨one, two⟩, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  unfold exchangeActs at eval
  obtain ⟨_, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨⟨_, _⟩, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨⟨_, _⟩, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨t, type, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨_, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨_, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨_, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  obtain ⟨_, _, eval⟩ := Option.bind_eq_some_iff.1 eval
  cases eval
  obtain rfl := Option.some.inj (type.symm.trans unit)
  refine allocated_in laws wf formed taken ?_ (.literal .unit)
  exact List.mem_append_right _ (by simp)

theorem returned_expression (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (counts : CountsFit σ) (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy)
    (walk : WalkReads prm sp src f pos m rd) (mem : (pos, m.written e) ∈ typedExprs f)
    (result : rd.exprTy e = some ty) (wf : WF st) (roots : Rooted rd (nameTy sp f pos m rootTy) st)
    (eval : exprActs prm sp src rd σ.truth fuel x e = some (acts, v))
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out) :
    Produced (st.applyAll acts) out x ty := by
  have row : RowReads prm sp src f pos m True rd := ⟨walk.exprs, walk.atoms, fun _ => walk⟩
  have ev := evals reads laws hf map row mem ((walk.exprs e).symm.trans result)
  have node := ev.value laws True.intro eval wf roots formed
  rcases expression_form (ev.typed True.intro).expr eval with
    ⟨ak, rfl⟩ | ⟨r, args, applied⟩ | ⟨ck, k, fields, call, resolved⟩ | ⟨ck, call, resolved⟩
  · rw [exprActs_atom] at eval
    obtain ⟨rfl, supplied⟩ := supplied_atom eval
    exact ⟨node, fun read _ held =>
      supplied_value_typed laws counts supplied wf.wellFormed formed taken held read⟩
  · obtain ⟨operands, typed, _⟩ := applied_typed (rd := rd) (written := m.written) (q := pos) reads hf
      ⟨m, walk.atoms, fun _ => rfl, walk.exprs, walk.lits⟩ mem applied
    refine returned_operation laws counts wf roots applied eval ?_ node
      (fun ts ws w => typed ty ts ws w result) formed taken
    intro n hn
    obtain ⟨is, arg⟩ := operands n hn
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    apply atom_typed reads laws hf map walk.types
    rwa [← written_expr]
  · exact (returned_constructor laws wf ev call resolved eval formed taken).1
  · exact returned_exchange laws wf call resolved
      (((ev.typed True.intro).exchange ck call resolved).symm.trans result) eval formed taken

end Kernel.DescribeProof.CalleeEnds
