module

public import Whitefoot.StateTypes

/-! # Typing obligations specific to exchange operands [OP-11] -/

@[expose] public section

namespace Kernel

variable {σ : StateSetting}

/-- The type of the place an exchange argument names [OP-11]. A borrow
writes the place itself. A reference binding supplies its referent type
without inventing a dereference expression for the reader to type. -/
def exchangedTy (sp : SourceStateParams σ) (f : SourceFn) (pos : SPos) (a : Tree) : Option σ.Ty :=
  match borrowedOutright (atomExpr a) with
  | some p => sp.exprTy f pos (placeExpr p)
  | none => (operandTy sp f pos a).bind σ.referent

def exchangeEquations (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    List (Option σ.Ty × Option σ.Ty) :=
  (typedExprs f).flatMap fun (pos, e) =>
    match e.kids with
    | [.node "call" ck] =>
      match resolveCall prm src (.node "call" ck) with
      | .exchange =>
        match callArgs ck with
        | [(_, a), (_, b)] =>
          let x := exchangedTy sp f pos a
          let y := exchangedTy sp f pos b
          [(x, y), (y, x)]
        | _ => []
      | _ => []
    | _ => []

def ExchangeTyping (src : Source) (prm : RowParams) (sp : SourceStateParams σ) : Prop :=
  ∀ f ∈ src.fns, Fixes (exchangeEquations prm sp src f)

/-- Either exchange destination determines the type of the other operand. -/
theorem ExchangeTyping.exchange {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn}
    (types : ExchangeTyping src prm sp) (hf : f ∈ src.fns) {pos : SPos} {e : Tree} (mem : (pos, e) ∈ typedExprs f)
    {ck : List Tree} (kids : e.kids = [.node "call" ck]) (swap : resolveCall prm src (.node "call" ck) = .exchange)
    {n m : Option String} {a b : Tree} (args : callArgs ck = [(n, a), (m, b)]) :
    exchangedTy sp f pos a = exchangedTy sp f pos b := by
  have both : Fixes [(exchangedTy sp f pos a, exchangedTy sp f pos b),
      (exchangedTy sp f pos b, exchangedTy sp f pos a)] := by
    intro x hx
    apply types f hf x
    unfold exchangeEquations
    refine List.mem_flatMap.mpr ⟨(pos, e), mem, ?_⟩
    simp only [kids, swap, args]
    exact hx
  cases left : exchangedTy sp f pos a with
  | some t => exact (both _ List.mem_cons_self t left).symm
  | none =>
    cases right : exchangedTy sp f pos b with
    | none => rfl
    | some t => exact left.symm.trans (both _ (List.mem_cons_of_mem _ List.mem_cons_self) t right)

end Kernel
