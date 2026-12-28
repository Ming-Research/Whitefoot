import Whitefoot.StateReading

/-!
# The full operand list of a started instance (#2154)

The reading compares the two lengths before evaluation, including when a
later argument stops. A successful transfer of the values is not needed.
-/

namespace Kernel.DescribeProof.CallTaken

/-- A start pairs the instance's parameter names with all of its operands, in order. -/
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
