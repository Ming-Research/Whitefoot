module

public import Whitefoot.ReadProgram.SuppliedHistory
public import Whitefoot.DescribeProof.SuppliedClose
public import Whitefoot.StateProof.Basics

/-! # The close step before a supplied return on the specified history -/

@[expose] public section

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude

/-- A successful return rules out the unscheduled branch. The close
itself wrote None before consuming the handle. The final row reads the
private result after the intervening work on this very history. -/
theorem closeTurn {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {c : LinkedSites} {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
    {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {before later : List (Machine SourcePt)} {i : Nat} {app : Application}
    {sel : Specialization} {param : BoundaryParam Ty}
    {store : Store} {evs : List RowEvent} {rs : List Owned}
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : Execution (⟨c, start, formed⟩ : Started LinkedSites) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f)
    (point : f₀.point = suppliedPt i)
    (index : (R.library src).applications[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts (R.library src).inventory = some sel)
    (name : sel.fn.name = "shared_close") (params : sel.fn.boundary.params = [param])
    (returned : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret rs)) :
    ∃ a b earlier fs out events z value,
      (m₀ :: before) <:+ (a :: earlier) ∧ (b :: a :: earlier) <:+ (m :: later) ∧
      BeforeDispatch c env s₀ st₀ m₀ before a earlier ∧ RowTurn c env a b s₀ st₀ f₀ fs ∧
      execRow st₀.reach (Code.rowAt c f₀.point f₀.act) a.store [] = .ok out events
        (.close (Place.binding f₀.act param.name) (resultPlace f₀.act) (resumePt i)) ∧
      out.get? ((resultPlace f₀.act).redirectBy st₀.reach.redirect) = some (.owned (.agg false 0 .nil)) ∧
      b.strand? s₀ = some z ∧ ToRow c env s₀ f fs m later b (a :: earlier) z ∧
      f = { f₀ with point := resumePt i } ∧ rs = [value] ∧
      m.store.get? ((resultPlace f.act).redirectBy st.reach.redirect) = some (.owned value) ∧
      execRow st.reach (takeResult f.act) m.store [] = .ok store evs (Control.ret (P := SourcePt) rs) := by
  have ex := (executionFrom_started (c := (⟨c, start, formed⟩ : Started LinkedSites)) _).mpr history
  obtain ⟨enter, resume⟩ := LinkedSites.close_rows (c := c)
    (Reader.execution_parts prepared).1 index chosen name params
  rcases h.phasesOfRun formed prepared ex same with ⟨_, _, frame⟩ |
    ⟨a, b, earlier, fs, j, _, out, events, ctl, z, left, right, prior, turn,
      entry, _, ran, _, found, frame, scan, _⟩
  · rw [frame, point, enter] at returned
    simp only [execRow] at returned
    split at returned <;> cases returned
  have indices : i = j := by
    have eq := congrArg SourcePt.pos (point.symm.trans entry)
    exact (List.cons.inj (show [i] = [j] from eq)).1
  subst j
  rw [show f.point = resumePt i from congrArg Frame.point frame, resume] at returned
  obtain ⟨value, eq, got, _⟩ := takeResult_ran returned
  have read := ran
  rw [point, enter] at read
  simp only [execRow] at read
  split at read
  · rename_i u _ put
    cases read
    exact ⟨a, b, earlier, fs, _, _, z, value, left, right, prior, turn, ran,
      StateProof.get?_put_self put, found, scan, frame, Control.ret.inj eq, got, returned⟩
  · cases read

#print axioms closeTurn

end Kernel.SuppliedRunsFor
