module

public import Whitefoot.ConcurrencyProof.DeterminismSteps
public import Whitefoot.ConcurrencyProof.Exchange
public import Whitefoot.ConcurrencyProof.FrameObjects
public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.ConcurrencyProof.FrameSites
public import Whitefoot.ConcurrencyProof.RecountSide

/-!
# The frame of reads at every step (#1963)

`FrameRepeated.repeats` joins the three classes of step (`sourceClass`): a
step is taken alike from every machine that agrees on what it reads. It asks
of the two machines only `FrameSample.Framed`, which a machine an execution
reaches has, and keeps where its handles are counted otherwise
(`FrameRepeated.recount`). So `frameRepeats` and `frameRepeatsRecounted` are
two uses of it, and the exchange of two independent steps (`Exchange.lean`)
follows.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace FrameRepeated

open FrameSample

variable {C P : Type} {m n m' : Machine P}

/-- A step is taken alike from every machine that agrees on what it reads. -/
theorem repeats [Code C P] {c : C} {env : Env} {s : StepSource} (rm : Framed m) (rn : Framed n)
    (step : stepAt c env.unordered m s = some m') (ag : ReadsAgree env.unordered m n m' s.concerns) :
    Repeats c env m m' n s := by
  cases cls : sourceClass c m s with
  | rows => exact FrameRows.repeats rm rn cls step ag
  | objects => exact FrameObjects.repeats rm rn cls step ag
  | sites => exact FrameSites.repeats rm rn cls step ag

/-- What the frame asks of a machine counts no handle. -/
theorem recount (h : Framed m) (up down : ObjId → Nat) : Framed (m.recount up down) where
  inv := h.inv.congr rfl rfl rfl rfl
  roots := h.roots
  acts := h.acts
  numbered := by
    intro o ob mem
    obtain ⟨⟨i, x⟩, old, e⟩ := List.mem_map.mp mem
    obtain rfl : i = o := congrArg Prod.fst e
    exact h.numbered i x old

end FrameRepeated

open FrameSample in
theorem frameRepeats : FrameRepeats := by
  intro C P _ c env m m' n s rm rn _ step ag
  exact FrameRepeated.repeats (.reached rm) (.reached rn) step ag

open FrameSample in
theorem frameRepeatsRecounted : FrameRepeatsRecounted := by
  intro C P _ c env m m' n s up down rm rn step ag
  exact FrameRepeated.repeats (FrameRepeated.recount (.reached rm) up down) (.reached rn) step ag

theorem stepsExchangeDiamond : StepsExchangeDiamond := stepsExchangeDiamond_of frameRepeats eventsStayWithTheirStrand

theorem stepsExchange : StepsExchange := stepsExchange_of frameRepeats eventsStayWithTheirStrand

end Kernel
