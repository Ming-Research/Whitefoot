module

public import Whitefoot.HandBack
public import Whitefoot.CallProof.RowSources

/-!
# A binding handed back at member exit

Keep the access index separate from the event index. The read and the
following write use the same store. Only the write can add a binding
record. The receiver is the owner of the name, even if the strand
actually writes a redirected place.
-/

@[expose] public section


namespace Kernel.CallProof

variable {C P T : Type} [Code C P]

variable {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
  {p t n : Nat} {q : Place} {s : StrandId} {a : Access} {x d A : ActId}

theorem HandBackPath.begun (path : HandBackPath c env ms t d x) (lt : t < p) :
    BegunFrom c env ms p d x := by
  induction path with
  | self => exact .self
  | launch _ begins _ earlier ih => exact .step ih begins (Nat.lt_trans earlier lt)

/-- A passed occurrence cannot be a private read, even when it is
the read immediately preceding a write to another activation. -/
theorem HandBackSources.passed (src : HandBackSources c r env ms t)
    {st fr name owner names store evs now}
    (h : HandBackAt c r env ms t n s st fr name owner names store evs a now)
    (passed : PassedTo c env r ms p fr.act t a.place) :
    PassedHandBack c r env ms t n s fr.act a := by
  obtain ⟨key, mem, visit, path⟩ := src s st fr name owner names store evs n a now h
  have actual : ∀ q, a.place = st.reached q → a.place = q := by
    intro q eq
    rcases reached_or_copy h.running.1 (running_mem h.running).1 q with same | copy
    · exact eq.trans same
    · rw [← eq] at copy
      exact (passed.1 copy).elim
  have noRead : a ≠ handBackRead st.reach fr.act key := by
    intro eq
    have place := actual (Place.binding fr.act key) (congrArg Access.place eq)
    exact passed.not_own (d := fr.act) (x := key) (congrArg Place.root place) .self
  refine ⟨st, fr, name, owner, names, store, evs, now, h, rfl, key, mem, visit, path, ?_⟩
  obtain ⟨_, _, _, _, _, skip | put⟩ := visit
  · exact (noRead skip.2.2.2).elim
  rcases put.2.2.2.2 with read | write
  · exact (noRead read.2).elim
  exact ⟨write.2, actual (Place.binding (owner key) key) (congrArg Access.place write.2)⟩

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

/-- Match the launch recovered from the owner chain to the beginning
used by the enclosing row claim, including the strand and top frame. -/
theorem PassedHandBack.atLayer (event : PassedHandBack c r env ms t n s x a)
    (run : RunTo c env ms p) (lt : t < p) (below : BegunFrom c env ms p A x)
    (passed : PassedTo c env r ms p A t a.place) {j s₀ st₀ g}
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) (hj : j < p) :
    ReturnLayer c r env ms j st₀ g t n s x a := by
  refine ⟨event, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, path, _, place⟩ := event
  have outside := (path.receiver run lt below passed place).2
  exact (path.atLaunch run lt below outside begins hj).2.2.2

#print axioms HandBackPath.receiver
#print axioms HandBackPath.atLaunch
#print axioms PassedHandBack.atLayer

/-- A binding that held a reference at any turn up to `p` cannot be
selected by a reference parameter at a layer's first run. -/
theorem reference_separate {K : Type} {prog : Prog T K} {j e q : Nat} {root : Root}
    (refs : ReferencesKept c env prog r ms p) (ep : e ≤ p) (qp : q ≤ p)
    (first : FirstRuns c env ms j A e) (held : (ms q).store.holdsReference root = true) :
    ¬ RefersTo (ms e).store A root := by
  rintro ⟨key, sel, selected, atRoot⟩
  have has : (ms e).hasFrame A := by
    obtain ⟨_, _, _, run, rfl⟩ := first.runs
    exact running_has run
  have absent : (ms q).store.holdsReference root = false :=
    atRoot (fun R => (ms q).store.holdsReference R = false)
      (refs.referents e q A key sel ep qp has selected)
  exact Bool.false_ne_true (absent.symm.trans held)

#print axioms reference_separate

/-- The case of a receiver that still holds a reference after the turn.
The caller must establish retention through the rest of the row and
frame exit. -/
theorem handBack_separate {K : Type} {prog : Prog T K} {j e : Nat} {root : Root}
    (refs : ReferencesKept c env prog r ms p) (lt : t < p)
    (first : FirstRuns c env ms j A e) (et : e ≤ t)
    (held : (ms (t + 1)).store.holdsReference root = true) :
    ¬ RefersTo (ms e).store A root :=
  reference_separate refs (Nat.le_trans et (Nat.le_of_lt lt)) (Nat.succ_le_of_lt lt) first held

#print axioms handBack_separate

end Kernel.CallProof
