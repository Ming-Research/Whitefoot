module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.StepOrders
public import Whitefoot.ConcurrencyProof.StepSquare

/-!
# Block X of part L12's proofs (#832)

Proves `OrdersReadBack`, and `StepsExchange` and `StepsExchangeDiamond` from
two statements
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7).

The two exchange theorems take two premises, that a step repeats where what it
reads agrees (`FrameRepeats`) and that a strand's events stay with it
(`EventsStayWithTheirStrand`). `FrameRepeated.lean` applies them to the proofs
of both.
`IndependentReads.lean` gives what each step reads after the other
(`ReadsAgree`), and `StepSquare.commute` closes the square from it. The second
of two steps in a row is taken first by the same comparison, from the machine
after the first back to the machine before it, so `StepsExchange` follows from
`StepsExchangeDiamond` at that machine.

`OrdersReadBack` takes no premise: `StepOrders.lean` proves it from the
ordered effects each step takes and the events that name them.

The facts of one step that these proofs rest on need three case splits of the
step function, one for each thing a split must carry through it:
`StepCounts.lean` pairs the ordered effects a step takes with its events, from
which `StepOrders.lean` reads the orders back; `StepKeeps.lean` compares the
record of the strand that steps before and after; and `WordAccess.lean` follows
a word that holds nothing. The walks of `StepWalk.lean` carry none of these.
-/

@[expose] public section


namespace Kernel

/-- An execution with every order open is one under the orders its trace
gives. -/
theorem ordersReadBack : OrdersReadBack := by
  intro C P _ c env m tail no reach
  exact (StepOrders.readsBack no reach).2 tail

theorem StepLabel.Independent.symm {x y : StepLabel} (h : x.Independent y) : y.Independent x := by
  obtain ⟨sources, places, objects, yx, xy, words⟩ := h
  refine ⟨sources.symm, fun e he e' he' a b k k' ov => ?_,
    fun e he e' he' o v v' k k' => (objects e' he' e he o v' v k' k).symm, xy, yx,
    fun e he e' he' a b w k k' ra rb => (words e' he' e he b a w k' k rb ra).symm⟩
  have back : b.overlaps a = true := by
    have ov : (a.place.covers b.place || b.place.covers a.place) = true := ov
    show (b.place.covers a.place || a.place.covers b.place) = true
    rw [Bool.or_comm]
    exact ov
  exact (places e' he' e he b a k' k back).symm

/-- A step counts the host effects among its events. -/
theorem hostDone_step {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) :
    n.hostDone = m.hostDone + ((stepEvents m n).filter Event.host).length := by
  rw [← List.countP_eq_length_filter]
  exact (Kernel.stepCountsFromEvents C P c env m n src reach step).2.1

/-- Two independent steps of one machine are taken in either order. -/
theorem stepsExchangeDiamond_of (frame : FrameRepeats) (stay : EventsStayWithTheirStrand) :
    StepsExchangeDiamond := by
  intro C P _ c env m ma mb a b reach ha hb turn ind
  have da := hostDone_step reach ha
  have db := hostDone_step reach hb
  have turn : ∀ i,
      i < ((stepEvents m ma).filter Event.host).length + ((stepEvents m mb).filter Event.host).length →
      terminatesBy env.unordered (m.hostDone + i) = false := turn
  refine StepSquare.commute frame stay reach ha hb ind
    (IndependentReads.independentReads (.of_independent reach hb (.inl ⟨rfl, rfl⟩) ha ind) ind.2.2.1
      fun i hi => ?_)
    (IndependentReads.independentReads (.of_independent reach ha (.inl ⟨rfl, rfl⟩) hb ind.symm) ind.symm.2.2.1
      fun i hi => ?_)
  · rw [turn i (by omega), db, Nat.add_assoc,
      turn (((stepEvents m mb).filter Event.host).length + i) (by omega)]
  · rw [turn i (by omega), da, Nat.add_assoc,
      turn (((stepEvents m ma).filter Event.host).length + i) (by omega)]

/-- The second of two independent steps in a row is taken first. -/
theorem stepsExchange_of (frame : FrameRepeats) (stay : EventsStayWithTheirStrand) : StepsExchange := by
  intro C P _ c env m m₁ m₂ a b reach ha hb ind
  have beside : IndependentReads.Beside c env.unordered b a m m₁ m₁ m₂ m :=
    .of_independent reach ha (.inr ⟨rfl, rfl⟩) hb ind.symm
  have done₁ := hostDone_step reach ha
  have later : ∀ i, i < ((stepEvents m₁ m₂).filter Event.host).length →
      terminatesBy env.unordered (m₁.hostDone + i) = false :=
    fun _ hi => IndependentReads.hostOpen (reach.tail ha) hb beside.lives.1 hi
  obtain ⟨m₁', B⟩ := StepSquare.side frame (reach.tail ha) reach hb
    (IndependentReads.independentReads beside ind.symm.2.2.1 fun i hi => by
      rw [later i hi]
      exact IndependentReads.terminates_mono (by omega) (later i hi))
  have same : ((stepEvents m m₁').filter Event.host).length = ((stepEvents m₁ m₂).filter Event.host).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact StepSquare.alike_count (StepSquare.key_same Event.host fun e rs k => by simp [Event.host, k]) B.events
  obtain ⟨mab, mba, hab, hba, _, la, al⟩ := stepsExchangeDiamond_of frame stay C P c env m m₁ m₁' a b reach ha B.stepN
    (fun i hi => by
      by_cases first : i < ((stepEvents m m₁).filter Event.host).length
      · exact IndependentReads.hostOpen reach ha beside.lives.2 first
      · have := later (i - ((stepEvents m m₁).filter Event.host).length) (by omega)
        rw [done₁, Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_not_lt first)] at this
        exact this)
    (ind.congr ⟨rfl, .refl _, rfl, fun _ => Iff.rfl⟩ B.label.symm)
  obtain rfl : m₂ = mab := Option.some.inj (hb.symm.trans hab)
  exact ⟨m₁', mba, B.stepN, hba, B.label, la, al⟩

end Kernel
