import Whitefoot.CallProof.RowSources

/-!
# Which layers receive a member's binding

Use the physical binding established at the access. Between the receiver
and the writer each activation began at a member launch. A layer where
the binding is external needs the launch of that very layer.
-/

namespace Kernel.CallProof

variable {C P T : Type} [Code C P]

/-- Every edge between the receiving activation and the departing
member must come from a site, including sites run in order. -/
inductive HandBackPath (c : C) (env : Env) (ms : Nat → Machine P) (t : Nat)
    (d : ActId) : ActId → Prop
  | self : HandBackPath c env ms t d d
  | launch {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {child : ActId}
      {members : List (P × List (String × Held))} {cells : List Cell} {next : P} :
      HandBackPath c env ms t d g.act →
      BeginsAt c env (ms j) s st g (ms (j + 1)) child →
      AtSite c (ms j) st g members cells next → j < t →
      HandBackPath c env ms t d child

variable {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
  {p t : Nat} {q : Place} {x d A : ActId}

theorem HandBackPath.begun (path : HandBackPath c env ms t d x) (lt : t < p) :
    BegunFrom c env ms p d x := by
  induction path with
  | self => exact .self
  | launch _ begins _ earlier ih => exact .step ih begins (Nat.lt_trans earlier lt)

/-- At a layer where the same write still counts as passed, the
receiver is strictly above that layer. At the receiver itself or
above it, PassedTo.not_own applies instead. -/
theorem HandBackPath.receiver (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (passed : PassedTo c env r ms p A t q) {key : String}
    (place : q = Place.binding d key) :
    BegunFrom c env ms p d A ∧ ¬ BegunFrom c env ms p A d := by
  have outside : ¬ BegunFrom c env ms p A d :=
    passed.not_own (d := d) (x := key) (congrArg Place.root place)
  exact ⟨(begun_linear run (path.begun lt) below).resolve_left outside, outside⟩

/-- Recover the actual launch at any intervening layer. In particular
the alternative cannot replace a node at an ordinary call. -/
theorem HandBackPath.layer (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (outside : ¬ BegunFrom c env ms p A d) :
    ∃ j s st g members cells next, j < t ∧
      BeginsAt c env (ms j) s st g (ms (j + 1)) A ∧ AtSite c (ms j) st g members cells next ∧
      HandBackPath c env ms t d g.act := by
  revert below
  induction path with
  | self => exact fun below => (outside below).elim
  | launch prior begins site earlier ih =>
    intro below
    rcases begun_pred run below begins (Nat.lt_trans earlier lt) with rfl | above
    · exact ⟨_, _, _, _, _, _, _, earlier, begins, site, prior⟩
    · exact ih above

/-- Identify the step used by the consumer, even when several members
were launched together. The receiving activation already had a number
before that step. This does not assert that its binding was live. -/
theorem HandBackPath.atLaunch (path : HandBackPath c env ms t d x)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (outside : ¬ BegunFrom c env ms p A d)
    {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (jp : j < p) :
    FrameStep.Allocated (ms j) d ∧ j < t ∧ HandBackPath c env ms t d g.act ∧
      ∃ members cells next, AtSite c (ms j) st g members cells next := by
  obtain ⟨i, s', st', f, members, cells, next, it, start, site, prior⟩ :=
    path.layer run lt below outside
  obtain ⟨rfl, rfl, rfl⟩ := begins_once run begins jp start (Nat.lt_trans it lt)
  obtain rfl := Option.some.inj (begins.running.2.2.1.symm.trans start.running.2.2.1)
  have old := running_allocated begins.running
  have le := Nat.le_of_lt jp
  exact ⟨begun_allocated (run.before le) (begun_at run le (prior.begun lt) old) old,
    it, prior, members, cells, next, site⟩

/-- A receiver still holding a reference after the turn cannot be
selected by a reference parameter at the layer's first run. The caller
must establish retention through the rest of the row and frame exit. -/
theorem handBack_separate {K : Type} {prog : Prog T K} {j e : Nat} {root : Root}
    (refs : ReferencesKept c env prog r ms p) (lt : t < p)
    (first : FirstRuns c env ms j A e) (et : e ≤ t)
    (held : (ms (t + 1)).store.holdsReference root = true) :
    ¬ RefersTo (ms e).store A root := by
  rintro ⟨key, sel, selected, atRoot⟩
  have has : (ms e).hasFrame A := by
    obtain ⟨_, _, _, run, rfl⟩ := first.runs
    exact running_has run
  have absent : (ms (t + 1)).store.holdsReference root = false :=
    atRoot (fun R => (ms (t + 1)).store.holdsReference R = false)
      (refs.referents e (t + 1) A key sel (Nat.le_trans et (Nat.le_of_lt lt))
        (Nat.succ_le_of_lt lt) has selected)
  exact Bool.false_ne_true (absent.symm.trans held)

#print axioms handBack_separate
#print axioms HandBackPath.receiver
#print axioms HandBackPath.atLaunch

end Kernel.CallProof
