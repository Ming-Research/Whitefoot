module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.ConcurrencyProof.FrameObjects
public import Whitefoot.ConcurrencyProof.CleanupOwned
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.OwnProofs.WholeRuns

/-!
# Where in an execution an object is made (#2011)

An object a machine of an execution records was there at its start, or a row of
the execution made it (`born`): a machine records a walk for each object it
records, and only a row that makes an object adds one (`WalkOrder.step_walks`).
What a machine records a later one records too (`stays`) [SHARE-1].
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.ObjectsMade

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- An object once recorded stays recorded. -/
theorem stays {m n : Machine P} {o : ObjId} (path : Reaches c env m n) (inv : OtherStep.Inv m)
    (there : m.obj? o ≠ none) : n.obj? o ≠ none := by
  induction path with
  | refl => exact there
  | step a b d src first _ ih =>
    refine ih (OtherStep.Inv.step inv first).next fun gone => ?_
    have g := (OtherStep.Inv.step inv first).life o
    rw [gone] at g
    cases found : a.obj? o with
    | none => exact there found
    | some ob =>
      rw [found] at g
      simp only [OtherStep.Progress] at g

/-- The newest machine of an execution is reached from each earlier one. -/
theorem reaches_between {n : Machine P} {later : List (Machine P)} : ∀ (before : List (Machine P)) (m : Machine P),
    Execution c env (m :: before) → (n :: later) <:+ (m :: before) → Reaches c env n m
  | [], m, _, sub => by
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact .refl _
    · exact absurd (List.suffix_nil.1 shorter) (List.cons_ne_nil _ _)
  | m0 :: before, m, ex, sub => by
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact .refl _
    · obtain ⟨⟨_, step⟩, earlier⟩ := DescribeProof.execution_tail ex
      exact (reaches_between before m0 earlier shorter).tail step

/-- A machine of an execution stands in its list where the number of those before it
says. -/
theorem place_of {ms : List (Machine P)} {n : Machine P} {later : List (Machine P)} (sub : (n :: later) <:+ ms) :
    (fromStart ms)[later.length]? = some n := by
  obtain ⟨pre, rfl⟩ := sub
  unfold fromStart
  rw [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _), List.length_reverse, Nat.sub_self]
  rfl

/-- An object is recorded where its walk is. -/
theorem walked {m : Machine P} {o : ObjId} (keyed : ObjectWalks.Keyed m) : m.obj? o ≠ none ↔ m.walk? o ≠ none := by
  constructor
  · intro there
    obtain ⟨ob, found⟩ := Option.ne_none_iff_exists'.1 there
    obtain ⟨w, walk⟩ := keyed.walk? found
    rw [walk]
    exact Option.some_ne_none _
  · exact fun there none_ => there (OwnedCleanup.bare_of keyed none_)

variable {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty}

/-- The row of strand `s` at the machine `n` makes the object `o`. -/
def MadeBy (R : Realized C P Ty) (n : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  ∃ st f store es k w v d next, RunningFrame R.code R.env n s st f ∧
    execRow st.reach (Code.rowAt R.code f.point f.act) n.store [] = .ok store es (.create k w v d next) ∧
    o = (f.origin, (n.counts f.origin).creations)

/-- The step at which an object first appears is its creating strand's step. -/
theorem first_step {K : Machine P → Prop} {o : ObjId} {m0 m : Machine P} {from_ : StepSource}
    (reached : R.run.ReachedWith K m0) (step : stepAt R.code R.env m0 from_ = some m) (was : m0.obj? o = none) (there : m.obj? o ≠ none) :
    ∃ s, from_ = .strand s ∧ stepBy R.code R.env m0 s = some m ∧ MadeBy R m0 s o := by
  have reach0 : Reaches R.code R.env (Machine.start R.code) m0 := Realized.run_at.mp reached.2.2.1
  have keyed0 := ObjectWalks.reached reach0
  have keyed := ObjectWalks.reached (reach0.tail step)
  have walk := (walked keyed).1 there
  have bare : m0.walk? o = none := OwnedCleanup.bare_of keyed0 was
  have kept : m.walks = m0.walks → False := fun same => walk (by
    unfold Machine.walk? at bare ⊢
    rw [same]
    exact bare)
  cases from_ with
  | host s =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, given, rfl⟩ := Strands.stepAt_host step
    obtain ⟨_, written, rfl⟩ := HostCalls.produce_step given
    exact (kept ((WalkOrder.writes_walks written).trans (WalkOrder.emit_walks m0 _ _))).elim
  | terminate => exact (kept (WalkOrder.terminate_walks step)).elim
  | strand s =>
    rcases WalkOrder.step_walks reached.1 (Realized.run_at.mpr reach0) step with ⟨same, _⟩ |
        ⟨st, f, store, es, k, w, v, d, n, run, row, added⟩
    · exact (kept same).elim
    · refine ⟨s, rfl, step, st, f, store, es, k, w, v, d, n, Realized.run_running.mp run, row,
        Classical.byContradiction fun other => walk ?_⟩
      unfold Machine.walk? at bare ⊢
      rw [added, FrameObjects.find?_new, bare, Option.none_or, ite_eq_right fun e => other e.symm]

/-- Each creation of a machine whose row was executed walks its type. -/
theorem creates_at {K : Machine P → Prop} {n : Machine P} (reached : R.run.ReachedWith K n) :
    R.run.creationsWalkAt n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨walks, _⟩, _⟩ := reached.1
  exact walks n (.inr ⟨trivial, rfl⟩)

/-- Recover the source sharing event from a creation at a source node. -/
theorem source_creation_at {K : Machine P → Prop} {n : Machine P} (reached : R.run.ReachedWith K n) :
    ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent)
      (k : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) (p : P),
      RunningFrame R.code R.env n s st f →
      execRow st.reach (Code.rowAt R.code f.point f.act) n.store [] = .ok store evs (.create k w v d p) →
      R.nodeOf f.point ≠ none →
      ∃ (fn j : Nat) (b : Body Ty) (node : Node Ty) (x : String) (src : Src Ty) (t : Ty),
        R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
        node.evs.getLast? = some (.share x src t) ∧ w = releaseWalk R.tc t := by
  intro s st f store evs k w v d p run row source
  obtain ⟨t, origin, walk⟩ := creates_at reached s st f store evs k w v d p (Realized.run_running.mpr run) row
  change R.nodeOf.creationType R.prog f.point k = some t at origin
  unfold NodeMap.creationType at origin
  obtain ⟨⟨fn, j⟩, point⟩ := Option.ne_none_iff_exists'.mp source
  rw [point] at origin
  cases body : R.prog[fn]? with
  | none => simp [body] at origin
  | some b =>
    cases atNode : b.nodes[j]? with
    | none => simp [body, atNode] at origin
    | some node =>
      cases last : node.evs.getLast? with
      | none => simp [body, atNode, last] at origin
      | some e =>
        cases e <;> simp [body, atNode, last] at origin
        subst t
        exact ⟨fn, j, b, node, _, _, _, point, body, atNode, last, walk⟩

/-- An object the newest machine of an execution records is one of the start, or a
row of the execution made it. -/
theorem born {o : ObjId} :
    ∀ (before : List (Machine P)) (m : Machine P), Execution R.code R.env (m :: before) → R.Landed m →
      m.obj? o ≠ none →
      (Machine.start R.code : Machine P).obj? o ≠ none ∨
        ∃ n n' later s, (n' :: n :: later) <:+ (m :: before) ∧ n.obj? o = none ∧ n'.obj? o ≠ none ∧
          stepBy R.code R.env n s = some n' ∧ MadeBy R n s o
  | [], m, ex, _, there => by
    have start : m = Machine.start R.code := ex
    exact .inl (start ▸ there)
  | m0 :: before, m, ex, lands, there => by
    obtain ⟨⟨from_, step⟩, earlier⟩ := DescribeProof.execution_tail ex
    have reach0 := DescribeProof.newest_reached earlier
    by_cases was : m0.obj? o = none
    · obtain ⟨s, _, taken, made⟩ := first_step (R := R) (lands.back reach0 step).2.1 step was there
      exact .inr ⟨m0, m, before, s, List.suffix_refl _, was, there, taken, made⟩
    · rcases born before m0 earlier (lands.back reach0 step).1 was with start | ⟨n, n', later, s, sub, rest⟩
      · exact .inl start
      · exact .inr ⟨n, n', later, s, sub.trans (List.suffix_cons _ _), rest⟩

end DescribeProof.ObjectsMade
end Kernel
