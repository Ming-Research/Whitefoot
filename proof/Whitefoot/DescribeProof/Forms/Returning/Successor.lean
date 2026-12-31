module

public import Whitefoot.DescribeProof.Forms.Closed

/-!
# The slots at the next row of a return (part L8, #2124)

A return can write hidden values and then leave releases to the strand.
The next row sees those slots after the releases. The store comparison
depends only on the machine step and the selected control.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {t : Store} {events : List RowEvent}
  {c : Control SourcePt} {env : Env}

/-- What the row leaves after the strand has emptied the places it owes. -/
def storeAfterReleases (t : Store) : Control SourcePt → Store
  | .scopeExit _ rel _ => t.emptied (rel.map (·.1))
  | _ => t

theorem Leads.store {own roots : List String} {dst : SourcePt} (leads : Leads own roots dst c)
    (recording : m.record = true) (ready : Ready m s f) (running : m.strand? s = some strand)
    (plain : strand.reach.redirect = [])
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.code src) env m s = some m1) (found : m1.strand? s = some st1) :
    m1.store.emptied st1.owedPlaces = storeAfterReleases t c := by
  rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
  · obtain ⟨st, _, at_, _, _, pending, store, _⟩ := goto_step ready running row step
    have eq : st1 = st := Option.some.inj (found.symm.trans at_)
    rw [store, eq, Strand.owedPlaces, pending]
    rfl
  · obtain ⟨st, _, at_, _, _, pending, store, _⟩ := join_step ready running row step
    have eq : st1 = st := Option.some.inj (found.symm.trans at_)
    rw [store, eq, Strand.owedPlaces, pending]
    rfl
  · obtain ⟨st, _, at_, _, _, pending, store, _⟩ := exit_step recording ready running row step
    have eq : st1 = st := Option.some.inj (found.symm.trans at_)
    have owed : st.owedPlaces = rel.map (·.1) := by
      unfold Strand.owedPlaces
      rw [pending, plain]
      exact release_places rel
    rw [store, eq, owed]
    rfl

end Kernel.FormsProof
