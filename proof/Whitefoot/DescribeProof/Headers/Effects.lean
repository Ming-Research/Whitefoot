module

public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.ListedActs
public import Whitefoot.DescribeProof.Others.Nesting

/-!
# No act of a point's edge writes a call's effect (part L8, #2265)

A call's effects are among the versions its return gives the state
(`callWritten`), and no act the code lists at a point is a write of one. So what
such an act writes is a value the state has, or nothing.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open _root_.Kernel.DescribeProof.Formed
open FormsProof (closed_no_effect)
open ListedActs (act_edge)
open AtomicPoints (symEdges_first symEdges_inside not_nested)

/-- An act the code lists writes a value or consumes one. -/
theorem no_effect {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {p : SPt} {st : Option (State (R.setting src))}
    {acts : List (Act (R.setting src))} (mem : (p, st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∀ act ∈ acts, writesEffect act = false := by
  obtain ⟨g, hg, from_⟩ := act_edge accepts reads laws mem
  intro act here
  rcases from_ act here with ⟨_, _, rfl⟩ | ⟨e, he, _, _, _, makes⟩
  · rfl
  rcases makes with made | ⟨c, called, after⟩
  · by_cases first : prodAt g.body e.src.pos = some "atomic_stmt" ∧ e.src.phase = 0
    · obtain ⟨s0, stands, kind⟩ := Option.map_eq_some_iff.1 first.1
      obtain ⟨_, _, all, _⟩ := symEdges_first stands first.2 kind e he
      rcases all act made with shut | ⟨_, _, _, _, _, _, is⟩
      · exact closed_no_effect shut
      · rw [is]
        rfl
    · exact closed_no_effect
        (Opening.symEdges_shut _ _ _ (fun kind zero => first ⟨kind, zero⟩) e he act made)
  · exact closed_no_effect ((symEdges_inside _ _ _ (not_nested accepts.contexts hg) e he).2 c called act after)

end Kernel.DescribeProof.Headers
