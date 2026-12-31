module

public import Whitefoot.CalleeSteps
public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.SafetyProof.SourceBirth

/-! # The starter's visible activations before a member launch -/

@[expose] public section


namespace Kernel.CalleeRows

variable {c : Started SiteCode} {env : Env} {ty : SourceTyping} {m : Machine SourcePt}

/-- Use the member ledger at the cut, including when the execution continues. -/
theorem Inputs.alignedAt (inputs : Inputs c ty) {ms : Nat → Machine SourcePt} {p j : Nat}
    (run : RunTo c env ms p) (le : j ≤ p) : Aligned (ms j).members c (ms j) := by
  have along : ∀ i, i ≤ p → Ready (ms j).members c (ms i) := by
    intro i
    induction i with
    | zero => intro _; rw [run.1]; exact inputs.ready
    | succ i ih =>
      intro bound
      obtain ⟨src, step⟩ := run.2 i bound
      exact (ih (Nat.le_of_succ_le bound)).step inputs step
  exact (along j le).2 (Future.refl _)

/-- Each waiting starter owns the origin that started the next strand.
Thus the climb terminates even with in-order members between taken sites. -/
theorem Aligned.homeLive (aligned : Aligned m.members c m)
    (reach : Reaches c env (Machine.start c) m) (name : String) :
    ∀ (x : Strand SourcePt) (g : Frame SourcePt) (fs : Frames),
      m.strand? x.id = some x → x.completed = false → x.frames = g :: fs →
      homeIn g.point.inside g.act name ∈ m.store.acts := by
  suffices climb : ∀ depth : Nat, ∀ (x : Strand SourcePt) (g : Frame SourcePt) (fs : Frames),
      x.id.length < depth → m.strand? x.id = some x → x.completed = false → x.frames = g :: fs →
      homeIn g.point.inside g.act name ∈ m.store.acts from
    fun x g fs => climb _ x g fs (Nat.lt_succ_self _)
  intro depth
  induction depth with
  | zero => intro x _ _ lt; exact (Nat.not_lt_zero _ lt).elim
  | succ depth ih =>
    intro x g fs bound look active frames
    obtain ⟨p, wait, stack, _⟩ := aligned _ _ look
    have homes := stack.homes
    rw [frames] at homes
    rcases homes.resolve name with ⟨f, mem, eq⟩ | ⟨h, parent, eq⟩
    · rw [← eq]
      rw [← frames] at mem
      exact (FrameReach.struct_reaches reach).alive x (List.mem_of_find?_eq_some look) _
        (List.mem_append_left _ (List.mem_map.mpr
          ⟨FrameReach.key f, List.mem_map.mpr ⟨f, mem, rfl⟩, rfl⟩))
    · have member : x.member = true := by
        cases flag : x.member with
        | true => rfl
        | false => cases (wait.1 flag).symm.trans parent
      obtain ⟨_, z, h', rest, ids, cells, next, get, live, _, head, same, joining, child⟩ :=
        wait.2 member active
      cases Option.some.inj (parent.symm.trans same)
      have kid : x.id ∈ StrandOrigins.kidsOf z.frames z.mode := by
        rw [joining]
        exact List.mem_append_right _ child
      obtain ⟨o, i, id, owner⟩ := (StepKeeps.sound reach _ _ get).kids _ kid
      have shorter : z.id.length < x.id.length := by
        have le := Lineage.lengthLe owner.under
        rw [found_id get, id, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [← eq]
      exact ih z _ rest (by omega) (by rw [found_id get]; exact get) live head

end Kernel.CalleeRows

namespace Kernel.MemberEntry
open CallProof

/-- The source operand for either object finish. The proof uses only
the prefix ending at the starter, before its children run. -/
theorem launchHomes {c : Started SiteCode} {env : Env} {ty : SourceTyping}
    {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
    {es : Launch.Entries SourcePt} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g es cs q y k) :
    ∀ w, g.point.inside = some w → ∀ name, w.home g.act name ∈ (ms j).store.acts := by
  intro w inside name
  obtain ⟨fs, _, _, ready⟩ := L.running
  have ok := inputs.alignedAt run (Nat.le_of_lt L.begins.lt)
  have live := ok.homeLive L.begins.begins.running.1 name st g fs ready.lookup ready.active ready.frames
  rw [inside] at live
  exact live

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.launchHomes
