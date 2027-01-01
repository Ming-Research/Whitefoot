module

public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.DescribeProof.Others
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.RowAgrees
public import Whitefoot.DescribeProof.Expressions.WaitingRecords
public import Whitefoot.DescribeProof.EntryRecords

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

open Others FormsProof

variable {prior : List (Machine SourcePt)}

private theorem evaluating_outside (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior) (active : EvaluatingFrame m s f) :
    EntryRecords.OutsideRefs (R.reading src m prior s f).entry f.readAct := by
  rcases active with ready | ⟨live, st, callers, _, _, _, _, found, calm, _, frames⟩
  · exact EntryRecords.reading_outside h so.execution ready
  have mem : f ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  have read := read_own h found mem
  rcases frames_arrived prior m (fun _ _ sub => never_overlaps (h.earlier so.execution sub))
    so.execution live st (List.mem_of_find?_eq_some found) f mem with
    ⟨_, _, g, sub, ready, same⟩ | ⟨due, _⟩
  · rw [ExitOthers.strand_id found] at ready
    exact EntryRecords.outside_since_act h so.execution sub ready
      ((read_ready (h.suffix so.execution sub) ready).trans (same.trans read.symm))
  · exact (due calm).elim

theorem projected_apart (runs : Kernel.RunsAt w permits src env start received m)
    (covered : RunsCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (active : EvaluatingFrame m s f) : ProjectedApart R src m prior s f := by
  have outside := evaluating_outside runs.toLandsAt so active
  intro root ref p placed name eq
  have own : p = Place.binding f.readAct root → False := by
    intro same
    rw [same] at eq
    exact ref (by rw [(Root.binding.inj eq).2]; exact (projected_binding name).2)
  obtain ⟨x, refer⟩ := Option.ne_none_iff_exists'.mp ref
  let rec? := recordOf R src (m :: prior) s f.readAct
  change placesAt (R.reading src m prior s f).entry ((rec?.map (·.opened)).getD [])
    f.readAct referentBinding root = some p at placed
  unfold placesAt at placed
  rw [refer] at placed
  dsimp only at placed
  split at placed
  · rename_i q found
    cases placed
    cases hit : rec? with
    | none => simp [hit] at found
    | some r =>
      simp only [hit, Option.map_some, Option.getD_some] at found
      obtain ⟨o, state⟩ := WaitingCuts.recorded_states runs.toLandsAt covered so
        (fun _ ready => ready_plain runs ready) hit root p found
      rw [state] at eq
      cases eq
  · split at placed
    · exact own (Option.some.inj placed).symm
    · have away : outsideAct f.readAct p = true := by
        unfold referredPlace at placed
        split at placed
        · rename_i q ks get
          cases placed
          exact List.all_eq_true.1 (outside x _ [p] get rfl).1 p List.mem_cons_self
        · rename_i c es ks get
          cases placed
          exact List.all_eq_true.1 (outside x _ es get rfl).2 c.toPlace
            (by simp [Held.support, RefSupport.places, Held.base])
        · cases placed
      simp [outsideAct, eq] at away

end Kernel.DescribeProof
