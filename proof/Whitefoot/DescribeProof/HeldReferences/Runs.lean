module

public import Whitefoot.DescribeProof.Runs

/-!
# What a run that reads an execution keeps

One induction over a run (`Reader.Traced`). A property of a point, a state, a valuation
and an arrival that meets the obligations of `RunKeeps` holds at each arrival such a run
reaches, under each valuation the run admits there that the state covers it under
(`traced_keeps`), and at the arrival a run stands at in the newest machine
(`standing_keeps`). What the references of an activation select and what they refer to
are two uses of it.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

variable {R : Reader} {src : SourceProgram}

/-- The property holds of the state at a point and an arrival there, under each valuation
a run admits that covers the arrival. -/
def HoldsAt (R : Reader) (src : SourceProgram)
    (P : SPt → State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop) (p : SPt)
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∀ st, R.stateAt src p = some st → ∀ v, inputs v → CoversUnder (R.setting src) st a v → P p st v a

/-- Specialization for a property that reads only the state and the arrival
under the valuation. -/
abbrev HoldsInState (R : Reader) (src : SourceProgram)
    (P : State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop) :=
  HoldsAt R src (fun _ => P)

/-- The machine that supplies the new store occurs in the execution,
and the old arrival already has a trace there. A standing frame need
not be ready to step. -/
def ReadingAt (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt))
    (p : SPt) (a b : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f ∧ SPt.of f.point = p ∧
    m :: prior <:+ ms ∧ R.Traced src s act (m :: prior) p a inputs

theorem ReadingAt.read {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (at_ : ReadingAt R src s act ms p a b inputs) :
    ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f := by
  obtain ⟨m, prior, f, own, eq, _⟩ := at_
  exact ⟨m, prior, f, own, eq⟩

/-- What a property owes to hold along the runs of activation `act` that read the
execution `ms`: at the entry, over each transfer and each return of a call, and where the
arrival changes to a machine's reading that the state reads alike. -/
structure RunKeeps (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) (ms : List (Machine SourcePt))
    (P : SPt → State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop) : Prop where
  entry : ∀ p sig (a : ArrivalAt (R.setting src)), SymCode.into (R.symbolic src) p = .entry sig →
    EntryArrival (R.setting src) sig a → R.BeginsAt src s act ms p a → HoldsAt R src P p a fun _ => True
  along : ∀ p q (a b : ArrivalAt (R.setting src)) before after, R.Traced src s act ms p a before →
    SymStep (R.symbolic src) (R.derives src) p a before q b after → R.Run src q b after →
    HoldsAt R src P p a before → HoldsAt R src P q b after
  returned : ∀ p q (a b a1 a2 : ArrivalAt (R.setting src)) before args after, R.Traced src s act ms p a before →
    SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
    R.CallEnded src s act ms p q a a1 args a2 → HoldsAt R src P p a before → HoldsAt R src P q b after
  settles : ∀ p (a b : ArrivalAt (R.setting src)) inputs, R.Traced src s act ms p a inputs →
    Settles (R.symbolic src) (R.derives src) p inputs a b → R.ValidFrom src act p a b → b.took = a.took →
    ReadingAt R src s act ms p a b inputs → HoldsAt R src P p a inputs → HoldsAt R src P p b inputs

theorem beginsAt_later {s : StrandId} {act : ActId} {ms more : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} (suffix : ms <:+ more) (h : R.BeginsAt src s act ms p a) :
    R.BeginsAt src s act more p a := by
  obtain ⟨m, prior, f, last, to_, at_, rest⟩ := h
  exact ⟨m, prior, f, last, to_, at_.trans suffix, rest⟩

theorem callEnded_later {s : StrandId} {act : ActId} {ms more : List (Machine SourcePt)} {p q : SPt}
    {a a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop} (suffix : ms <:+ more)
    (h : R.CallEnded src s act ms p q a a1 args a2) : R.CallEnded src s act more p q a a1 args a2 := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, at_, rest⟩ := h
  exact ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, at_.trans suffix, rest⟩

theorem traced_longer {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} {ms more : List (Machine SourcePt)} (suffix : ms <:+ more)
    (h : R.Traced src s act ms p a inputs) : R.Traced src s act more p a inputs := by
  obtain ⟨rest, rfl⟩ := suffix
  exact traced_later h rest

theorem traced_keeps {s : StrandId} {act : ActId} {more : List (Machine SourcePt)}
    {P : SPt → State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop} (keeps : RunKeeps R src s act more P)
    {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (h : R.Traced src s act ms p a inputs) : ms <:+ more → HoldsAt R src P p a inputs := by
  induction h with
  | entry ms p sig a into arrival _ begins =>
    exact fun suffix => keeps.entry p sig a into arrival (beginsAt_later suffix begins)
  | along ms p q a b before after trace step run ih =>
    exact fun suffix => keeps.along p q a b before after (traced_longer suffix trace) step run (ih suffix)
  | returned ms p q a b before after a1 args a2 trace back ended ih =>
    exact fun suffix => keeps.returned p q a b a1 a2 before args after (traced_longer suffix trace) back
      (callEnded_later suffix ended) (ih suffix)
  | later m ms p a inputs _ ih => exact fun suffix => ih ((List.suffix_cons m ms).trans suffix)
  | settles m prior f a inputs trace _ own settled valid took ih =>
    exact fun suffix => keeps.settles _ a _ inputs (traced_longer suffix trace) settled valid took
      ⟨m, prior, f, own, rfl, rfl, suffix, trace⟩ (ih suffix)

theorem standing_keeps {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {P : SPt → State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop}
    (keeps : RunKeeps R src s act (m :: prior) P) {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (h : R.Standing src m prior s act p a inputs) : HoldsAt R src P p a inputs := by
  obtain ⟨a0, trace, rfl | ⟨f, own, point, read, took, settled, valid⟩⟩ := h
  · exact traced_keeps keeps trace (List.suffix_refl _)
  · exact keeps.settles p a0 a inputs trace settled valid took
      ⟨m, prior, f, own, read, point, List.suffix_refl _, trace⟩
      (traced_keeps keeps trace (List.suffix_refl _))

/-- A property independent of the point uses the same run induction. -/
theorem standing_keeps_state {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {P : State (R.setting src) → SValuation → ArrivalAt (R.setting src) → Prop}
    (keeps : RunKeeps R src s act (m :: prior) (fun _ => P)) {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (h : R.Standing src m prior s act p a inputs) : HoldsInState R src P p a inputs :=
  standing_keeps keeps h

end HeldReferences
end DescribeProof
end Kernel
