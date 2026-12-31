module

public import Whitefoot.FormedRows.Source

/-! # Calls launched as members of a run

The launch checks for part moves before selecting the call. Thus the
arguments proved ready in the effective statement are the ones read here.
-/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.RootTypes (node_of)

theorem member_call_ends {prm : RowParams} {src : Source} (formed : SourceFormed prm src)
    (pt : SourcePt) (caller : ActId) :
    Flows src True (fun q => q.fn = pt.fn ∧ q.pos = pt.pos ∧
      q.caller = some (.call caller) ∧ q.returnsMember = true)
      (memberCallRow prm src pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _ (by decide +kernel)
  · next pi found =>
    obtain ⟨f, fn, info⟩ := Option.bind_eq_some_iff.mp found
    split
    · next expr =>
      split
      · exact .outside _ (by decide +kernel)
      · next moves =>
        obtain ⟨s, atPos, eq⟩ := Option.map_eq_some_iff.mp info
        have stmt : s.stmt = pi.stmt := congrArg PosInfo.stmt eq
        have mem : f ∈ src.fns := List.mem_of_find?_eq_some fn
        obtain ⟨syntaxOk, placed⟩ := syntax_at formed mem atPos
        rw [stmt] at syntaxOk placed
        obtain ⟨ks, shape⟩ := node_of (eq_of_beq expr) (by decide)
        obtain ⟨_, ck, rest, kids, args⟩ :=
          expression_after shape (within_info info (syntaxOk.checked placed))
        simp only [effective, moves, Option.map_none, Option.getD_none] at kids
        rw [kids]
        simp only [List.head?_cons, Option.bind_some]
        split
        · next g as call =>
          have ready : Expression pi.fuel (.node "expr" [.node "call" ck]) := .call args
          apply (ready.call_of call).ends
          intro q resume
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resume
          exact ⟨rfl, rfl, rfl, memberReturn_returns ..⟩
        · exact .outside _ (by decide +kernel)
    · exact .outside _ (by decide +kernel)

end Kernel.FormedRows
