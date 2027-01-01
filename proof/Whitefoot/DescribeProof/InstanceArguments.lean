module

public import Whitefoot.StateReading
public import Whitefoot.DescribeProof.DeclaredCalls

/-!
# The full operand list of an instance (#2154)

The reading compares the two lengths before evaluation, including when a
later argument stops. A successful transfer of the values is not needed.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

/-- Before passing values, the instance's argument names preserve every
operand and each name when the lists have equal lengths. -/
theorem instance_operands {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {caller : String} {e : Tree} {dc : DeclaredCall σ} {t : CallTarget} {as : List Tree}
    (direct : sp.formalOf caller e = none) (inst : instanceOf? prm src caller none e = some (t, as))
    (read : declaredCall? prm sp src caller e = some dc) (arity : as.length = t.params.length) :
    dc.args.map (·.2) = as ∧ dc.args.map (·.1) = t.params.map (·.1) := by
  rcases declared_direct direct read with ⟨_, _, _, called, _⟩ | ⟨_, _, _, _, inst', _, rfl⟩ | ⟨_, _, _, _, _, none_, _⟩
  · rw [callOf_instance (caller := caller) called] at inst
    cases inst
  · rw [inst] at inst'
    cases inst'
    exact ⟨List.map_snd_zip (by simp [arity]), List.map_fst_zip (by simp [arity])⟩
  · rw [inst] at none_
    cases none_

/-- For a call, including a result-list stage or an update, the row and
the symbolic reading see the same operands in the same order. -/
theorem instance_operands_of_reading {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {e : Tree}
    {dc : DeclaredCall σ} {t : CallTarget} {as : List Tree}
    (arity : InstanceArgumentsWritten src prm) (fn_ : src.fn? pt.fn = some f)
    (pos : posInfo f pt.pos = some pi) (at_ : InstanceExpression prm src pt pi none e)
    (direct : sp.formalOf pt.fn e = none) (inst : instanceOf? prm src pt.fn none e = some (t, as))
    (read : declaredCall? prm sp src pt.fn e = some dc) :
    dc.args.map (·.2) = as ∧ dc.args.map (·.1) = t.params.map (·.1) :=
  instance_operands direct inst read (arity fn_ pos at_ inst)

/-- A start pairs the instance's names with all of its operands as well. -/
theorem start_operands_of_reading {prm : RowParams} {src : Source} {pt : SourcePt} {f : SourceFn}
    {pi : PosInfo} {e : Tree} {t : CallTarget} {as : List Tree}
    (arity : InstanceArgumentsWritten src prm) (fn_ : src.fn? pt.fn = some f)
    (pos : posInfo f pt.pos = some pi) (at_ : InstanceExpression prm src pt pi (some "spawn") e)
    (inst : instanceOf? prm src pt.fn (some "spawn") e = some (t, as)) :
    let pairs := (t.params.map (·.1)).zip as
    pairs.map (·.2) = as ∧ pairs.map (·.1) = t.params.map (·.1) := by
  have count := arity fn_ pos at_ inst
  exact ⟨List.map_snd_zip (by simp [count]), List.map_fst_zip (by simp [count])⟩

end Kernel.DescribeProof.CallTaken
