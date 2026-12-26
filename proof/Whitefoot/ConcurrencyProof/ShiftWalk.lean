import Whitefoot.ConcurrencyProof.StepWalk

/-! # The walk over the shifts of a run

A run whose launching activation keeps one frame while the members of an
overlap site execute in order takes, besides the machine's steps, the steps of
`SeqRun.Shift` (`OwnProofs/Runs.lean`). Each but the turn to another origin is
composed of operations the machine's step function composes too, so a relation
closed under those (`ControlWalk`) relates its two machines (`shifted`), and a
proof about the relation has the turn alone to treat (`SeqRun.Turned`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for parts L1 and L4.
-/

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
def SeqRun.shiftedTo (x : Strand P) (f : Frame P) (rest : List (Frame P)) (pt : P) (origin : StrandId)
    (owed : List Pending) : Strand P :=
  { x with frames := { f with point := pt, origin } :: rest, pending := owed, steps := x.steps + 1 }

namespace StepWalk

variable {R : SeqRun C P Ty} {c : C} {env : Env} {s : StrandId} {Q : Machine P → Machine P → Prop}
  {Rl : Machine P → Machine P → Prop} {m m' : Machine P}

/-- The machines on the two sides of a shift are related where the relation is
closed under what the step function composes and holds after a turn. -/
theorem shifted (w : ControlWalk c env s Rl Q) (h : Rl m m) (sh : R.Shift m s m')
    (turn : ∀ x f rest pt origin, R.Turned m s x f rest pt origin →
      Q m (m.setStrand (SeqRun.shiftedTo x f rest pt origin []))) : Q m m' := by
  obtain ⟨x, f, rest, pt, origin, owed, base, live, found, going, pending, mode, frames, waits, node, shifts, after,
    vals⟩ := sh
  subst after
  have here : m.originOf s = f.origin := by simp only [Machine.originOf, found, Strand.origin, frames]
  -- The record of a shift that stays in the frame's origin.
  have set : ∀ {n : Machine P} {ps : List Pending}, Rl m n → (∀ q ∈ ps, ∃ act, q = .drop act) →
      Q m (n.setStrand (SeqRun.shiftedTo x f rest pt f.origin ps)) := by
    intro n ps rel drops
    refine w.set rel found (found_id found) ?_ ?_ ?_ (.of_cons rfl frames) ⟨?_, ?_, fun _ e => e⟩ fun o ho => .inl ho
    · intro o r mem
      obtain ⟨_, e⟩ := drops _ mem
      cases e
    · exact FramesFrom.here frames rfl
    · intro p walk mem
      obtain ⟨_, e⟩ := drops _ mem
      cases e
    · intro o hd seen next e
      have e : x.mode = _ := e
      rw [mode] at e
      cases e
    · intro p walk mem
      obtain ⟨_, e⟩ := drops _ mem
      cases e
  cases shifts with
  | turn _ home used under longest above =>
    exact turn x f rest pt origin
      ⟨live, found, going, pending, mode, frames, waits, node, home, used, under, longest, above⟩
  | note _ => exact set (w.note (w.counts h here rfl rfl (Nat.le_refl _))) (fun _ mem => by cases mem)
  | begins _ _ _ _ _ _ _ _ =>
    exact set (w.emit (w.inOrder h here ⟨x, found⟩) (fixedArgs _ _) (stillArgs _ _)) (fun _ mem => by cases mem)
  | owe _ _ _ _ =>
    exact set h fun _ mem => ⟨_, List.mem_singleton.mp mem⟩

/-- A step of a run relates its two machines where a step of any source of the
machine does, by the walk, and a turn does. -/
theorem goes {src : StepSource} (w : StepWalk c env src.concerns Rl Q) (hw : HostWalk src.concerns Rl)
    (h : Rl m m) (code : R.code = c) (envs : R.env = env) (step : R.Steps m src m')
    (turn : ∀ x f rest pt origin, R.Turned m src.concerns x f rest pt origin →
      Q m (m.setStrand (SeqRun.shiftedTo x f rest pt origin []))) : Q m m' := by
  subst code
  subst envs
  cases step with
  | honest step => exact w.source hw h step
  | shift sh => exact shifted w.toControlWalk h sh turn

end StepWalk

end Kernel
