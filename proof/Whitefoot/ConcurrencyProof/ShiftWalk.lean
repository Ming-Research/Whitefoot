module

public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.OwnProofs.Runs

/-! # The walk over the shifts of a run

A run whose launching activation keeps one frame while the members of an
overlap site execute in order takes, besides the machine's steps, the steps of
`SeqRun.Shift` (`OwnProofs/Runs.lean`). Each but the turn to another origin and
the end of a member's activation is composed of operations the machine's step
function composes too, so a relation closed under those (`ControlWalk`) relates
its two machines (`shifted`), and a proof about the relation has those two alone
to treat (`SeqRun.Turned`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for parts L1 and L4.
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P]

/-- What a shift by which the running frame `f` of strand `s` goes on in
another origin gives of the machines on its two sides. -/
structure SeqRun.Turned (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (x : Strand P) (f : Frame P)
    (rest : List (Frame P)) (pt : P) (origin : StrandId) : Prop where
  live : m.ended = none
  found : m.strand? s = some x
  going : x.completed = false
  pending : x.pending = []
  mode : x.mode = .run
  frames : x.frames = f :: rest
  waits : R.idle f.point = true
  node : R.nodeOf pt = R.nodeOf f.point
  home : R.order.home origin = s
  used : ∀ o i, o ++ [i] <+: origin → i < (m.counts o).started
  under : s <+: origin
  longest : ∀ y ∈ m.strands, y.id <+: origin → y.id <+: s
  above : ∀ g ∈ f :: rest, R.order.rank g.act < R.order.rank (origin, (m.counts origin).acts)

/-- The record a shift gives a strand whose record was `x`. -/
def SeqRun.shiftedTo (x : Strand P) (f : Frame P) (rest : List (Frame P)) (pt : P) (origin : StrandId) :
    Strand P :=
  { x with frames := { f with point := pt, origin } :: rest, pending := [], steps := x.steps + 1 }

namespace StepWalk

variable {R : SeqRun C P Ty} {c : C} {env : Env} {s : StrandId} {Q : Machine P → Machine P → Prop}
  {Rl : Machine P → Machine P → Prop} {m m' : Machine P}

/-- The machines on the two sides of a shift are related where the relation is
closed under what the step function composes and the end of an activation, and
holds after a turn. -/
theorem shifted (w : ControlWalk c env s Rl Q) (h : Rl m m) (sh : R.Shift m s m')
    (gone : ∀ (n : Machine P) (act : ActId), Rl m n → Rl m (n.dropActivation act))
    (turn : ∀ x f rest pt origin, R.Turned m s x f rest pt origin →
      Q m (m.setStrand (SeqRun.shiftedTo x f rest pt origin))) : Q m m' := by
  obtain ⟨x, f, rest, pt, origin, base, live, found, going, pending, mode, frames, waits, node, shifts, after⟩ := sh
  subst after
  have here : m.originOf s = f.origin := by simp only [Machine.originOf, found, Strand.origin, frames]
  -- The record of a shift that stays in the frame's origin.
  have set : ∀ {n : Machine P}, Rl m n → Q m (n.setStrand (SeqRun.shiftedTo x f rest pt f.origin)) := by
    intro n rel
    refine w.set rel found (show x.id = s from found_id (m := m) found) (fun _ _ mem => by cases mem) (FramesFrom.here frames rfl)
      (fun _ _ mem => by cases mem) (.of_cons rfl frames (.kept rfl))
      ⟨fun o hd seen next e => ?_, fun _ _ mem => (by cases mem), fun _ e => e⟩ fun o ho => .inl ho
    have e : x.mode = _ := e
    rw [mode] at e
    cases e
  cases shifts with
  | turn _ home used under longest above =>
    exact turn x f rest pt origin
      ⟨live, found, going, pending, mode, frames, waits, node, home, used, under, longest, above⟩
  | note _ => exact set (w.note (w.counts h here rfl rfl (Nat.le_refl _)))
  | begins _ _ _ _ _ _ _ _ =>
    exact set (w.emit (w.inOrder h here ⟨x, found⟩) (fixedArgs _ _) (stillArgs _ _))
  | retires _ _ _ _ _ _ => exact set (gone _ _ (w.emit h (fixedExit _ _) (stillExit _ _)))

/-- A step of a run relates its two machines where a step of any source of the
machine does, by the walk, and the end of an activation and a turn do. -/
theorem goes {src : StepSource} (w : StepWalk c env src.concerns Rl Q) (hw : HostWalk src.concerns Rl)
    (h : Rl m m) (code : R.code = c) (envs : R.env = env) (step : R.Steps m src m')
    (gone : ∀ (n : Machine P) (act : ActId), Rl m n → Rl m (n.dropActivation act))
    (turn : ∀ x f rest pt origin, R.Turned m src.concerns x f rest pt origin →
      Q m (m.setStrand (SeqRun.shiftedTo x f rest pt origin))) : Q m m' := by
  subst code
  subst envs
  cases step with
  | honest step => exact w.source hw h step
  | shift sh => exact shifted w.toControlWalk h sh gone turn

end StepWalk

end Kernel
