module

public import Whitefoot.DescribeProof.Forms.Closed

/-!
# The slots at the next row of a return (part L8, #2124)

A return can write hidden values and then leave releases to the strand.
The next row sees those slots after the releases. `WentWithSlots` compares
them under the valuations of the very run that took the edge's acts.
`WentWithSlots.taken` uses that comparison to close the edge.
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

variable (R src m prior s f st0 inputs) in
/-- The witnesses of `Went` also give the values read by the successor. -/
def WentWithSlots (r : StrandReach) (es : List (SymEdge (R.setting src))) (t : Store) (events : List RowEvent)
    (c : Control SourcePt) : Prop :=
  ∃ e ∈ es, e.call = none ∧ e.exit = none ∧ e.opens = [] ∧ e.dst.caller = none ∧
    ∃ made own extra roots aside a out,
      Going R src m prior s f st0 inputs r e t events c made own extra roots aside a out ∧
      ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll made) a v →
        slotsAgree (R.setting src) (st0.applyAll e.acts) v { a with store := storeAfterReleases t c } f.readAct
          (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst f.act) e.dst
            f.readAct) = true

theorem Leads.store {own roots : List String} {dst : SourcePt} (leads : Leads own roots dst c)
    (recording : m.record = true) (bare : m.unrecorded = m) (ready : Ready m s f) (running : m.strand? s = some strand)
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
  · obtain ⟨st, _, at_, _, _, pending, store, _⟩ := exit_step recording bare ready running row step
    have eq : st1 = st := Option.some.inj (found.symm.trans at_)
    have owed : st.owedPlaces = rel.map (·.1) := by
      unfold Strand.owedPlaces
      rw [pending, plain]
      exact release_places rel
    rw [store, eq, owed]
    rfl

theorem WentWithSlots.taken {w : Witness R} {permits : HostPermits} {start : EntryStart} {received : start.Formed}
    (went : WentWithSlots R src m prior s f st0 inputs strand.reach
      (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) t events c)
    (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (others : OthersKeep R src env m prior) (writes : WritesTake R src env start m prior)
    (away : Formed.prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.code src) env m s = some m1) (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    match c with
    | .scopeExit names rel _ =>
      let gone := names.map (Root.binding f.act)
      R.EdgeTaken src m prior s f g m1 st1 (R.leftView src m s g strand.reach t events gone rel) gone
    | _ => R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨e, mem, call, exit, opens, caller, made, own, extra, roots, aside, a, out, going, slots⟩ := went
  have recording := ExitHistory.recording (premises.runsAt free reach).source
  have agrees : EdgeSlots R src s f st0 out e made a m1 := by
    intro st found' v holds covers
    rw [going.leads.store recording (reached_bare reach) h.ready h.at_ h.reach_plain row step found']
    exact slots v holds covers
  have took := went_taken premises.validity recording (reached_bare reach) h.ready h.at_ h.reach_plain h.own row
    ((stepBy_started (R.started src start received) env m s).trans step) h.fn_ mem call exit opens h.started going
    (edge_closes_with_slots h (premises.runsAt free reach)
      (reached_plain premises free reach)
      others writes row mem call exit away agrees going)
    (((SourcePt.reading_plain caller).1 _).trans h.own.symm) found on
  cases c <;> exact took

end Kernel.FormsProof
