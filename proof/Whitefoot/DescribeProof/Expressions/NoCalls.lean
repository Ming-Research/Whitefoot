module

public import Whitefoot.StateSource

/-!
# An expression with acts of its own calls no function

`exprActs` gives acts for the expressions whose value a row evaluates where they
stand. A call of a function ends its row, so it has none; a guard with acts is
therefore a test of its statement's header (`no_guard_call`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the acts `symEdgesOf` gives.
-/

@[expose] public section


namespace Kernel.FormsProof

/-- An expression with acts of its own calls no function of the source. -/
theorem no_call {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) : callOf prm src e = none := by
  unfold callOf
  split
  · rename_i ck kids
    split
    · rfl
    · split
      · rename_i callee resolved
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, resolved])
      · rfl
  · rfl

/-- An expression with acts of its own calls no function without a source
body. -/
theorem no_instance {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) (caller : String) (marked : Option String) :
    instanceOf? prm src caller marked e = none := by
  unfold instanceOf?
  split
  · rename_i ck kids
    split
    · rfl
    · split
      · rename_i external
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, external])
      · rfl
  · rfl

/-- Neither kind of function is called by an expression with acts of its own. -/
theorem no_function {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) (caller : String) :
    callsFunction prm src caller e = false := by
  simp only [callsFunction, no_call gives, no_instance gives caller none, Option.isSome_none, Bool.or_self]

/-- A guard that calls no function is tested by its statement's header. -/
theorem no_guard_call {prm : RowParams} {src : Source} {caller : String} {s g : Tree} (guard : atomicGuard? s = some g)
    (plain : callsFunction prm src caller g = false) : guardCall? prm src caller s = none := by
  simp [guardCall?, callsGuard, guard, Option.filter, plain]

end Kernel.FormsProof
