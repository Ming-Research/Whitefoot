module

public import Whitefoot.DescribeProof.Compose

/-! # Runs whose edges lie on the way to a machine's arrival

`Reader.Traced` lets a run take any transfer, past the point where its machine
stands as well. What is known of a header and of an invariant statement
(`InvariantReads`, `JoinsEnter`, `IterationKeeps`) is known only on the way to
an arrival (`Reader.OnTheWay`). `Walked` is a run each of whose transfers is on
such a way, so those facts apply at every edge of it. -/

@[expose] public section


namespace Kernel.StateProof
open DescribeProof

/-- A run of activation `act` of strand `s` that reads an execution, as
`Reader.Traced`, where each transfer is on the way to an arrival of the newest
machine at the time. -/
inductive Walked (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) :
    List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) → (SValuation → Prop) → Prop
  | entry (ms : List (Machine SourcePt)) (p : SPt) (sig : EntrySig (R.setting src)) (a : ArrivalAt (R.setting src)) :
      SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a → R.AtMachine src ms act a →
      R.BeginsAt src s act ms p a → Walked R src s act ms p a (fun _ => True)
  | edge (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt) (p q : SPt)
      (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop) :
      Walked R src s act (m :: prior) p a before → Ready m s f → Reader.Arrives (m :: prior) s f → f.readAct = act →
      SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.OnTheWay src m prior s f p a before q b after → R.Run src q b after →
      Walked R src s act (m :: prior) q b after
  | returned (ms : List (Machine SourcePt)) (p q : SPt) (a b : ArrivalAt (R.setting src))
      (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src)) (args : SValuation → Prop)
      (a2 : ArrivalAt (R.setting src)) :
      Walked R src s act ms p a before → SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 → Walked R src s act ms q b after
  | later (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
      (inputs : SValuation → Prop) : Walked R src s act ms p a inputs → Walked R src s act (m :: ms) p a inputs
  | settles (m : Machine SourcePt) (prior : List (Machine SourcePt)) (f : Frame SourcePt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      Walked R src s act (m :: prior) (SPt.of f.point) a inputs → Ready m s f ∨ Reader.WaitsAtGuard m s f →
      f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      Walked R src s act (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs

namespace Walked

variable {R : Reader} {src : SourceProgram} {s : StrandId}

theorem traced {act : ActId} {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (walked : Walked R src s act ms p a inputs) : R.Traced src s act ms p a inputs := by
  induction walked with
  | entry ms p sig a into arrival at_ begins => exact .entry ms p sig a into arrival at_ begins
  | edge m prior f p q a b before after _ _ _ _ step _ run ih => exact .along _ p q a b before after ih step run
  | returned ms p q a b before after a1 args a2 _ back ended ih =>
    exact .returned ms p q a b before after a1 args a2 ih back ended
  | later m ms p a inputs _ ih => exact .later m ms p a inputs ih
  | settles m prior f a inputs _ ready same settled valid took ih =>
    exact .settles m prior f a inputs ih ready same settled valid took

variable {m : Machine SourcePt} {prior : List (Machine SourcePt)} {f : Frame SourcePt}

/-- The transfers on the way to an arrival continue a walk that stands where
the way begins (`way_traced`). -/
theorem way (reads : ReadsThere R src m prior) (joins : JoinsTake R src m prior) (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {p r : SPt} {a last : ArrivalAt (R.setting src)}
    {before to_ : SValuation → Prop} {t : MomentView} {ends : List Root} (moment : R.Moment src m prior s f t ends)
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) p a before r last to_) :
    r = SPt.of f.point → Walked R src s f.readAct (m :: prior) p a before →
      (∃ start a0 from0, R.Begins src m prior s f start a0 from0 ∧
        R.WayIn src f.readAct t ends start a0 from0 p a before) →
      Settles (R.symbolic src) (R.derives src) r to_ last (R.reading src m prior s f) →
      Walked R src s f.readAct (m :: prior) r last to_ := by
  induction way with
  | here => intro _ walked _ _; exact walked
  | last p q a b before after step valid =>
    intro point walked begun settles
    subst point
    have on : R.OnTheWay src m prior s f p a before _ b after :=
      ⟨walked.traced, t, ends, moment, begun, valid, b, after, .inl ⟨rfl, rfl, rfl⟩, settles⟩
    exact .edge m prior f p _ a b before after walked ready arrives rfl step on
      (step_run reads joins ready arrives step on)
  | more p q r a b last before here to_ step valid between rest ih =>
    intro point walked begun settles
    subst point
    have on : R.OnTheWay src m prior s f p a before q b here :=
      ⟨walked.traced, t, ends, moment, begun, valid, last, to_, .inr ⟨between, rest⟩, settles⟩
    obtain ⟨start, a0, from0, begins, since⟩ := begun
    exact ih rfl (.edge m prior f p q a b before here walked ready arrives rfl step on
        (step_run reads joins ready arrives step on))
      ⟨start, a0, from0, begins, SymChain.snoc since step ⟨between, valid⟩⟩ settles

/-- One step of the machine: a walk that stands where the way to an arrival
begins comes to the arrival's own reading. The way is that of
`Reader.ReachedFrom`, begun at the walk in hand. -/
theorem arrives (reads : ReadsThere R src m prior) (joins : JoinsTake R src m prior) (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {start : SPt} (from_ : R.StartsFrom src prior s f start)
    {a0 last : ArrivalAt (R.setting src)} {from0 to_ : SValuation → Prop}
    (walked : Walked R src s f.readAct (m :: prior) start a0 from0) (begins : R.Begins src m prior s f start a0 from0)
    (before : a0.took = R.tookBefore src prior s f.readAct) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends)
    (way : R.StepWay src (R.ValidIn src f.readAct t ends) start a0 from0 (SPt.of f.point) last to_)
    (settles : Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f))
    (valid : R.ValidFrom src f.readAct (SPt.of f.point) last (R.reading src m prior s f)) :
    Walked R src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) to_ := by
  have done := Walked.way reads joins ready arrives moment way rfl walked ⟨start, a0, from0, begins, .nil start a0 from0⟩ settles
  exact .settles m prior f last to_ done (.inl ready) rfl settles valid
    (joins.took s f ready arrives start from_ a0 from0 last to_ walked.traced before
      (stepWay_mono (fun _ _ _ => trivial) way) (traced_run done.traced) settles)

end Walked
end Kernel.StateProof
