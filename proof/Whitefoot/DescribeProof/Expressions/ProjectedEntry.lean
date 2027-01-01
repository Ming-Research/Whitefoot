module

public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowAgrees

/-! # Reserved projection names at entry to a row (#2272) -/

@[expose] public section

namespace Kernel.DescribeProof

/-- A projected base is reserved in the machine, and its last character
excludes the alternative placement for an opened state. -/
theorem projected_binding (name : String) :
    ("%" ++ name ++ " base").startsWith "%" = true ∧ referentBinding ("%" ++ name ++ " base") = none := by
  constructor
  · rw [String.startsWith_string_iff, String.append_assoc, String.toList_append]
    exact ⟨_, rfl⟩
  · unfold referentBinding
    rw [String.toList_append, List.reverse_append,
      show " base".toList.reverse = ['e', 's', 'a', 'b', ' '] by decide] <;> rfl

/-- Distinct operand names, including those of a nested endpoint and
its enclosing slice, cannot acquire the same projection name. -/
theorem projected_binding_inj {x y : String} (eq : "%" ++ x ++ " base" = "%" ++ y ++ " base") :
    x = y := by
  have same := congrArg String.toList eq
  rw [String.toList_append, String.toList_append (s := "%" ++ y)] at same
  exact (String.append_right_inj "%").mp (String.toList_injective (List.append_cancel_right same))

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
  {s : StrandId} {f : Frame SourcePt}

theorem projected_at_machine (runs : Kernel.RunsAt w permits src env start received m)
    (active : EvaluatingFrame m s f) (name : String) :
    m.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  have present : m.ended = none ∧ ∃ strand, m.strand? s = some strand ∧ f ∈ strand.frames := by
    rcases active with ready | ⟨live, strand, callers, _, _, _, _, found, _, _, frames⟩
    · obtain ⟨live, strand, found, _, _, _, callers, frames⟩ := ready
      exact ⟨live, strand, found, by rw [frames]; exact List.mem_cons_self⟩
    · exact ⟨live, strand, found, by rw [frames]; exact List.mem_cons_self⟩
  obtain ⟨live, strand, found, frame⟩ := present
  rw [Others.read_own runs.toLandsAt found frame]
  exact noPercentHeld (R := (w.realized src env start received).run)
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    (fun m' reach' => (allAgree_of_agreeing returnAgrees _ m' reach').agree)
    runs.source live (List.mem_of_find?_eq_some found) frame (projected_binding name).1

end Kernel.DescribeProof
