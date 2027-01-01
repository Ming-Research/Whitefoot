module

public import Whitefoot.ReadProgram.Parallel

/-! The entry signature of the program and of the independent judgment. The
kernel takes long to check this proof, and nothing else waits for it here. -/

@[expose] public section


namespace Kernel.ReadProgram

theorem indexedEntry {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    ∃ a z, r.params.entry f = some a ∧
      (siteStateParams r.code.base.source r.code.base.params).entry f = some z ∧
      (a.params : List (String × MT × Bool)).map (fun p => (p.1, encodedMT p.2.1, p.2.2)) = z.params ∧ a.fn = z.fn ∧
      (a.ctx.params : List (String × MT)).map (fun p => (p.1, encodedMT p.2)) = z.ctx.params := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (indexedChecks read complete h)).1).2
  change entriesMatch r.built r.outer r.code.base.params f = true at ok
  have src : r.code.base.source = r.built.source := by
    obtain ⟨b,_,s,_,_,_⟩ := parallelSource read
    rw [b,s]
  rw [src]
  unfold entriesMatch at ok
  dsimp only at ok
  split at ok
  · rename_i a z ha hz
    simp only [equalParams, equalContext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨a,z,ha,hz,ok.1.1,ok.1.2,ok.2⟩
  · contradiction

end Kernel.ReadProgram
