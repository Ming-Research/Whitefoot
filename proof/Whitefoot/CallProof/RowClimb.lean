module

public import Whitefoot.CallProof.RowPaths
public import Whitefoot.CallProof.HandBackAccess
public import Whitefoot.CallProof.RowApart
public import Whitefoot.CallProof.RowComposes
public import Whitefoot.CallProof.ClosedStates

/-!
# From a cover where an access is made to the store its activation began in

An access lies under a path that a node contributes, read where it was made, and
so under an entry of its function's row. The call that began the activation puts
the caller's paths into the callee's row, so the access lies under a path of the
call's node too (`RowPremises.call_over`). `RowCovered.lean` follows it up so,
activation by activation. At each activation the entry is read back to the
store the activation first ran in (`Reading.settled`): a storage it steps
through selects alike in both stores unless a write since then covers the
access, and then that write, an earlier one made for the same activation, gives
the entry.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Joins RowComparison StrandLocal

/-! ## Stores -/

section
variable {T : Type} {m S : Store} {act : ActId} {x : String} {es : List RStep}

theorem root_store_entry : (rootStore m S act ⟨.refParam x, es⟩).root? (.binding act (entryName x)) =
    m.root? (.binding act (entryName x)) :=
  Store.root?_setRoot_self _ _ _

theorem root_store_other {R : Root} (ne : R ≠ .binding act (entryName x)) :
    (rootStore m S act ⟨.refParam x, es⟩).root? R = S.root? R :=
  Store.root?_setRoot_other _ _ ne

theorem root_store_self (R : Root) : (rootStore m m act ⟨.refParam x, es⟩).root? R = m.root? R := by
  by_cases e : R = .binding act (entryName x)
  · rw [e]
    exact root_store_entry
  · exact root_store_other e

theorem root_store_same {a : CodePath} (root : a.root = .refParam x)
    (kept : S.root? (.binding act (entryName x)) = m.root? (.binding act (entryName x))) (R : Root) :
    (rootStore m S act a).root? R = S.root? R := by
  obtain ⟨_, es⟩ := a
  cases root
  by_cases e : R = .binding act (entryName x)
  · rw [e]
    exact (root_store_entry (es := es)).trans kept.symm
  · exact root_store_other e

/-- The binding that holds an activation's reference is none that holds no
reference. -/
theorem entry_holds {u : Sel} (h : rootSel m act (.refParam x) = some u) {R : Root}
    (no : m.holdsReference R = false) : R ≠ .binding act (entryName x) := by
  rintro rfl
  have none_ := not_reference no
  simp only [rootSel] at h
  split at h
  · rename_i e
    cases none_ _ e
  · rename_i e
    cases none_ _ e
  · cases h

theorem held_plain [DecidableEq T] {tc : TypeCells T} {val : Valuation} {targets : Nat × String → Option Sel} {l : Loc T}
    (held : l.heldAt tc val m act targets = true) : .deref ∉ l.allSteps := by
  cases l with
  | path p =>
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    exact deref_of.mp held.1.1
  | cover a t s measured =>
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    intro mem
    rcases List.mem_append.mp mem with mem | mem
    · exact deref_of.mp held.1.1.1.1 mem
    · have none_ := held.1.2
      rw [← Bool.not_eq_true, List.contains_iff_mem] at none_
      exact none_ mem

theorem entry_root [DecidableEq T] {o : OverlapAt T} {e : Entry} {ts : List (StepR T)} {k₀ : Nat} (E : EntryAt o e ts k₀)
    {val : Valuation} {targets : Nat × String → Option Sel} {write : Bool} {d : Place}
    (h : o.CoversDuring val m act targets write ⟨.refParam e.root, e.steps⟩ d) :
    ∃ u, rootSel m act (.refParam e.root) = some u ∧ ∀ ok : Root → Prop, u.RootsIn ok → ok d.root := by
  obtain ⟨l, mem, hit⟩ := h 0 (Nat.zero_le _)
  obtain ⟨ss, rfl, nd⟩ := reached_path (E.cuts 0) (fun mem => E.plain (List.mem_of_mem_take mem)) mem
  exact hit_root (deref_during nd) hit

/-- What a loop-header summary's current target selects lies under the roots of
what its known prefix starts at. -/
theorem target_roots [DecidableEq T] {tc : TypeCells T} {val : Valuation} {targets : Nat × String → Option Sel}
    {k : RPlace T} {t : Nat × String} {ss : List (StepR T)} {measured : Bool}
    (held : (Loc.cover k t ss measured).heldAt tc val m act targets = true)
    (target : (Loc.cover k t ss measured).targetHeld tc val m act targets = true) {u : Sel} (hu : targets t = some u) :
    ∃ v, rootSel m act k.root = some v ∧ ∀ ok : Root → Prop, v.RootsIn ok → u.RootsIn ok := by
  refine select_roots (l := .cover k t [] measured) ?_ target hu
  simp only [Loc.heldAt, Bool.and_eq_true] at held ⊢
  refine ⟨⟨held.1.1, rfl⟩, ?_⟩
  rw [hu]
  rfl

end

/-! ## Touches -/

section
variable {P : Type} {ms : Nat → Machine P} {e t n : Nat} {d : Place}

theorem _root_.Kernel.Touched.under {z : Place} (h : Touched ms e t n z) (cov : z.covers d = true) : Touched ms e t n d := by
  obtain ⟨t', n', s, x, a, after, pre, made, writes, over⟩ := h
  exact ⟨t', n', s, x, a, after, pre, made, writes, ov_covers_trans over cov⟩

theorem _root_.Kernel.Touched.sooner {e' : Nat} {z : Place} (h : Touched ms e t n z) (le : e' ≤ e) : Touched ms e' t n z := by
  obtain ⟨t', n', s, x, a, after, rest⟩ := h
  exact ⟨t', n', s, x, a, Nat.le_trans le after, rest⟩

theorem precedes_mono {t' n' t₁ n₁ : Nat} (h : Precedes t' n' t₁ n₁) (le : t₁ < t ∨ t₁ = t ∧ n₁ ≤ n) :
    Precedes t' n' t n := by
  unfold Precedes at h ⊢
  omega

end

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]

/-- The last selection as well as the cuts used to climb the row.
A summary can have steps beyond its anchor. -/
def FullNode (prog : Prog T K) (r : Realization T P) (m : Machine P) (fr : Frame P)
    (S : Store) (fn : String) (i : Nat) (b : BodyView T) (write : Bool) (d : Place) : Prop :=
  i < b.nodes.length ∧ ∃ X ∈ nodeContributes prog b i, (∃ z, X.path.root = .refParam z) ∧
    (write = true → X.write = true) ∧
    (r.states fn i).CoversDuring (r.val m fr) S fr.act (r.targets m fr) write
      (X.path.upTo (anchorSteps X.path.steps).length) d ∧
    ∃ l ∈ (r.states fn i).reached write X.path,
      Hit (r.states fn i).tc (r.val m fr) S fr.act (r.targets m fr) write d l.duringCall

/-- Transfer evidence at one turn. A receiving reference variable
cannot itself be a root selected by an entry reference at this layer.
This local separation is needed only to reuse an earlier covering write. -/
structure HandBackSource (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p t : Nat) : Prop where
  sources : HandBackSources c r env ms t
  separate : ∀ n s x a j z st g A e, BeginsAt c env (ms j) z st g (ms (j + 1)) A →
    ¬ SuppliedRun r ms p A → MadeAt ms t n s x a → ReturnLayer c r env ms j st g t n s x a →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    FirstRuns c env ms j A e → e ≤ t → ¬ RefersTo (ms e).store A a.place.root

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A retained receiving binding suffices for the earlier-write case.
Keep the access index and the checked launch when asking for retention. -/
theorem HandBackSource.of_retained {prog : Prog T K} {c : C} {r : Realization T P}
    {env : Env} {ms : Nat → Machine P} {p t : Nat}
    (sources : HandBackSources c r env ms t) (refs : ReferencesKept c env prog r ms p)
    (lt : t < p)
    (retained : ∀ n s x a j z st g A, BeginsAt c env (ms j) z st g (ms (j + 1)) A →
      ¬ SuppliedRun r ms p A → MadeAt ms t n s x a → ReturnLayer c r env ms j st g t n s x a →
      BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
      (ms (t + 1)).store.holdsReference a.place.root = true) :
    HandBackSource c r env ms p t := by
  refine ⟨sources, ?_⟩
  intro n s x a j z st g A e begins ordinary made layer below passed first et
  exact handBack_separate refs lt first et
    (retained n s x a j z st g A begins ordinary made layer below passed)

/-- Only when the receiving reference no longer survives the step
do we need separate evidence about the layer's first store. -/
def ReturnSeparation (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p t : Nat) : Prop :=
  ∀ n s x a j z st g A e, BeginsAt c env (ms j) z st g (ms (j + 1)) A →
    ¬ SuppliedRun r ms p A → MadeAt ms t n s x a → ReturnLayer c r env ms j st g t n s x a →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    FirstRuns c env ms j A e → e ≤ t → (ms (t + 1)).store.holdsReference a.place.root ≠ true →
    ¬ RefersTo (ms e).store A a.place.root

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem HandBackSource.of_separation {prog : Prog T K} {c : C} {r : Realization T P}
    {env : Env} {ms : Nat → Machine P} {p t : Nat}
    (sources : HandBackSources c r env ms t) (refs : ReferencesKept c env prog r ms p)
    (lt : t < p) (separation : ReturnSeparation c r env ms p t) :
    HandBackSource c r env ms p t := by
  refine ⟨sources, ?_⟩
  intro n s x a j z st g A e begins ordinary made layer below passed first et
  by_cases held : (ms (t + 1)).store.holdsReference a.place.root = true
  · exact handBack_separate refs lt first et held
  · exact separation n s x a j z st g A e begins ordinary made layer below passed first et held

/-- The node of the frame that launched, in the step after turn `q`, contributes
a path that covers the access, read as that step left the store. -/
def LaunchPath (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P) (q : Nat) (g : Frame P) (a : Access) :
    Prop :=
  ∃ gn k gf gb X, AtNode prog r g.point gn k gf gb ∧ k < gb.nodes.length ∧
    X ∈ nodeContributes prog gb k ∧ (a.writes = true → X.write = true) ∧
    (∃ y, X.path.root = .refParam y) ∧
    (r.states gn k).CoversDuring (r.val (ms q) g)
      (rootStore (ms q).store (ms (q + 1)).store g.act X.path) g.act
      (r.targets (ms q) g) a.writes X.path a.place

/-- A node that a member of the function's own body ran, for the access that
strand `s` makes for `x` in the step after turn `t`, contributes a path that
covers it. The path's parameter is read at `A`, which was passed it and still
has its frame. The positions and the targets are the running frame's, since the
path can name a binder of the member. -/
def MemberPath (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p t : Nat) (s : StrandId) (x A : ActId) (a : Access) : Prop :=
  ∃ q s₁ st fr fn i f b X, RunningFrame c env (ms q) s₁ st fr ∧ RunsWithin c env prog r ms p A fr.act ∧
    AtNode prog r fr.point fn i f b ∧ Executing c env ms p fr.act q s₁ st fr t s x ∧ i < b.nodes.length ∧
    X ∈ nodeContributes prog b i ∧ (a.writes = true → X.write = true) ∧ (∃ y, X.path.root = .refParam y) ∧
    ∃ e, (e = q ∨ e = t ∧ x = fr.act ∧ ∃ st' o h seen next, (ms t).strand? s = some st' ∧
        st'.mode = .atomic o h seen next) ∧ (ms e).hasFrame A ∧
      (r.states fn i).CoversDuring (r.val (ms q) fr) (ms e).store A (r.targets (ms q) fr) a.writes
        (X.path.upTo (anchorSteps X.path.steps).length) a.place

/-- A statement is executed no later than the access is made, and its path is read
between the two. -/
theorem executing_times {c : C} {env : Env} {ms : Nat → Machine P} {p q e t : Nat} {A x : ActId} {s s' : StrandId}
    {st : Strand P} {fr : Frame P} {late : Prop} (exec : Executing c env ms p A q s st fr t s' x)
    (when : e = q ∨ e = t ∧ late) : q ≤ e ∧ e ≤ t := by
  have le : q ≤ t := by
    rcases exec with eq | ⟨earlier, _⟩
    · exact Nat.le_of_eq eq
    · exact Nat.le_of_lt earlier
  rcases when with eq | ⟨eq, _⟩ <;> omega

/-- At the first enclosing function boundary the access lies under a path of the
launch's own node, or of a node that a member ran for it, or it is what a member
that ran the function's statements combines as it joins members of its own. A
loop's node contributes nothing of its body, so an iteration needs the second. A
join executes no node, and the function's row covers it (`JoinCoveredByRowAt`).
No parent path is needed for a starter's private root. -/
def ParentPath (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p q t : Nat) (s : StrandId) (x : ActId) (g : Frame P) (a : Access) : Prop :=
  FunctionAt c env ms p g.act → PassedTo c env r ms p g.act t a.place →
    LaunchPath prog r ms q g a ∨ MemberPath prog c r env ms p t s x g.act a ∨
      (JoinReduces (ms t) s a.place ∧ RunsWithin c env prog r ms p g.act x ∧ (ms t).hasFrame g.act)

omit [TypeSys T] [ContractReads K] in
/-- A path of the launch's node suffices. -/
theorem ParentPath.of_launch {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P}
    {p q t : Nat} {s : StrandId} {x : ActId} {g : Frame P} {a : Access}
    (h : FunctionAt c env ms p g.act → PassedTo c env r ms p g.act t a.place → LaunchPath prog r ms q g a) :
    ParentPath prog c r env ms p q t s x g a :=
  fun function passed => .inl (h function passed)

/-- The source reading supplies the wrapper operand and its projection
across an enclosing function boundary at this same occurrence. -/
def WrapperInputs (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ t n s x a j z st g A, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ¬ PassedHandBack c r env ms t n s x a →
    BeginsAt c env (ms j) z st g (ms (j + 1)) A → j < p →
    BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
    ¬ FunctionAt c env ms p A →
    InstalledLayer c r env ms j st g A t n s x a ∧ ParentPath prog c r env ms p j t s x g a

/-- Evidence local to this prefix, before adding the static program
checks, execution and the sources of member transfers. -/
structure RowInputsAt (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p : Nat) :
    Prop where
  destinations : ∀ q, q < p → DestinationsRealizedAt c env prog r (ms q)
  refs : ReferencesKept c env prog r ms p
  passed : PassedPathsStandAt c env prog r (ms p)
  positions : ∀ q, q ≤ p → CoverPositionsKeptAt c env prog r (ms q)
  written : writtenPathsResolve prog r.states = true
  stored : ∀ q, q < p → CoverTargetsStoredAt c env prog r (ms q)
  arguments : ∀ q, q < p → WrittenArgumentsStoredAt c env prog r (ms q) (ms (q + 1))
  rows : ∀ q, q < p → RowReachedByNodeAt c env prog r (ms q) (FunctionAt c env ms p)
  guards : ∀ q, q < p → GuardReadsReachedAt c env prog r ms q
  joins : ∀ q, q < p → JoinCoveredByRowAt c env prog r ms p q
  supplied : SuppliedKeepsRow c env prog r ms p
  controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)
  parts : PartsEndPaths prog r
  crossing : CrossingSlotsTouched c env prog r ms p

/-- What `rowCoveredFromStart` takes of one execution and its program. -/
structure RowPremises (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p : Nat) :
    Prop extends RowInputsAt prog c r env ms p where
  run : RunTo c env ms p
  laid : Laid prog c r
  paths : PathsResolveByStep prog r
  unnamed : ∀ f ∈ prog, f.boundary.NamesNoSummary
  wrappers : WrapperInputs prog c r env ms p
  handBack : ∀ t, t < p → HandBackSource c r env ms p t

/-- What tells the few causes of an access apart: the execution, the points of
its program and where its transfers read. -/
structure CausePremises (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p : Nat) :
    Prop where
  run : RunTo c env ms p
  laid : Laid prog c r
  paths : PathsResolveByStep prog r
  controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)
  sources : ∀ t, t < p → HandBackSources c r env ms t

theorem RowPremises.causes {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}
    (R : RowPremises prog c r env ms p) : CausePremises prog c r env ms p :=
  ⟨R.run, R.laid, R.paths, R.controls, fun t lt => (R.handBack t lt).sources⟩

/-- For this access alone, a covering write since first execution belongs
to the same call tree. -/
def OutsideAt (c : C) (env : Env) (r : Realization T P) (ms : Nat → Machine P) (p t n : Nat)
    (x : ActId) (a : Access) : Prop :=
  ∀ j s₀ st₀ g A, BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A → j < p → ¬ SuppliedRun r ms p A →
    ∀ e t' n' s' x' a', FirstRuns c env ms j A e → BegunFrom c env ms p A x →
      PassedTo c env r ms p A t a.place → RefersTo (ms e).store A a.place.root → e ≤ t' →
      Precedes t' n' t n → MadeAt ms t' n' s' x' a' → a'.writes = true → a'.place.covers a.place = true →
      BegunFrom c env ms p A x' ∧ ¬ OwnRelease (ms t') s' a'

variable {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- The result can be delivered by access `n` of turn `t`. A transfer
passes the destination to the activation it begins. Only a return
after all the accesses of its row discharges that obligation [FN-10]. -/
inductive Leaves (c : C) (env : Env) (ms : Nat → Machine P) (t n : Nat) : ActId → Prop
  | returned {q s st f store evs vs} :
      RunningFrame c env (ms q) s st f → stepBy c env (ms q) s = some (ms (q + 1)) →
      execRow st.reach (Code.rowAt c f.point f.act) (ms q).store [] = .ok store evs (.ret vs) →
      (q < t ∨ q = t ∧ (RowEvent.accesses evs).length ≤ n) → Leaves c env ms t n f.act
  | transfer {q s st f store evs entry args rel next} :
      BeginsAt c env (ms q) s st f (ms (q + 1)) next →
      execRow st.reach (Code.rowAt c f.point f.act) (ms q).store [] = .ok store evs (.tail entry args rel) →
      q < t → Leaves c env ms t n next → Leaves c env ms t n f.act

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem Leaves.first {t n : Nat} {A : ActId} (h : Leaves c env ms t n A) :
  ∃ q s st f store evs ctl, RunningFrame c env (ms q) s st f ∧ f.act = A ∧ stepBy c env (ms q) s = some (ms (q + 1)) ∧
    execRow st.reach (Code.rowAt c f.point f.act) (ms q).store [] = .ok store evs ctl ∧
    ((∃ vs, ctl = .ret vs) ∨ ∃ entry args rel, ctl = .tail entry args rel) ∧
    (q < t ∨ q = t ∧ (RowEvent.accesses evs).length ≤ n) := by
  cases h with
  | returned run step ran bound => exact ⟨_, _, _, _, _, _, _, run, rfl, step, ran, .inl ⟨_, rfl⟩, bound⟩
  | transfer begins ran lt _ =>
    exact ⟨_, _, _, _, _, _, _, begins.running, rfl, begins.step, ran, .inr ⟨_, _, _, rfl⟩, .inl lt⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem Leaves.later {t' n' t n : Nat} {A : ActId} (h : Leaves c env ms t' n' A) (le : Precedes t' n' t n) :
    Leaves c env ms t n A := by
  unfold Precedes at le
  induction h with
  | returned run step ran bound => exact .returned run step ran (by omega)
  | transfer begins ran lt _ ih => exact .transfer begins ran (by omega) ih

/-- What `RowCoveredFromStart` claims of place `d`, up to turn `t`, and that a
destination of `A`'s results is written only as `A` ends. -/
def Claim (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (t n j : Nat) (A : ActId)
    (w : Bool) (d : Place) : Prop :=
  (InResult (ms (j + 1)) A d ∧ Leaves c env ms t n A) ∨ ∃ e ≤ t, FirstRuns c env ms j A e ∧ RowCovers c env prog r ms t A (ms e).store w d

theorem Claim.less {t' n' t n j : Nat} {A : ActId} {v w : Bool} {q d : Place} (h : Claim prog c r env ms t' n' j A v q)
    (pre : Precedes t' n' t n) (write : w = true → v = true) (cov : q.covers d = true) : Claim prog c r env ms t n j A w d := by
  have le : t' ≤ t := by
    unfold Precedes at pre
    omega
  rcases h with ⟨⟨z, res, over⟩, left⟩ | ⟨e₀, le₀, first, q', s, st, fr, fn, i, f, b, le', run, is, at_, e, he, wr, cover⟩
  · exact .inl ⟨⟨z, res, ov_covers_trans over cov⟩, left.later pre⟩
  · exact .inr ⟨e₀, Nat.le_trans le₀ le, first, q', s, st, fr, fn, i, f, b, Nat.le_trans le' le, run, is, at_, e, he, fun k => wr (write k),
      covers_less write cov cover⟩

omit [TypeSys T] [ContractReads K] in
/-- At the same start, the node premise cannot be instantiated for
the wrapper. This exclusion precedes the choice of a covering path. -/
theorem InstalledLayer.not_function {j t n : Nat} {st : Strand P} {g : Frame P}
    {A x : ActId} {s z : StrandId} {a : Access}
    (h : InstalledLayer c r env ms j st g A t n s x a)
    (begins : BeginsAt c env (ms j) z st g (ms (j + 1)) A) (lt : j < p) :
    ¬ FunctionAt c env ms p A := by
  obtain ⟨_, _, empty, members, cells, next, site, i, entry, name, d, at_, act, bound, installed, _⟩ := h
  exact fun uses => uses ⟨j, z, st, g, members, cells, next, lt, begins, site,
    i, entry, name, d, at_, act, bound, installed, empty⟩

omit [TypeSys T] [ContractReads K] in
/-- An earlier wrapper write cannot serve as a write through a saved
formal. Compare first turns before consulting the binding table. -/
theorem InstalledLayer.not_refers {j t n e : Nat} {st : Strand P} {g : Frame P}
    {A x : ActId} {s : StrandId} {a : Access} {root : Root}
    (h : InstalledLayer c r env ms j st g A t n s x a)
    (first : FirstRuns c env ms j A e) : ¬ RefersTo (ms e).store A root := by
  obtain ⟨_, ⟨u, _, other, empty⟩, _⟩ := h
  have eq : e = u := by
    obtain ⟨_, _, _, active, act⟩ := first.runs
    obtain ⟨_, _, _, active', act'⟩ := other.runs
    exact Nat.le_antisymm
      (Nat.le_of_not_lt fun lt => first.first u _ _ _ other.after lt active' act')
      (Nat.le_of_not_lt fun lt => other.first e _ _ _ first.after lt active act)
  rw [eq]
  rintro ⟨key, sel, selected, _⟩
  simp [rootSel, empty key] at selected

/-- The row part of the induction result for one program access. -/
def RowAtAccess (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P)
    (p t n : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
    ∀ (j : Nat) (s₀ : StrandId) (st₀ : Strand P) (g : Frame P) (A : ActId), BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A →
      j < p → ¬ SuppliedRun r ms p A → BegunFrom c env ms p A x → PassedTo c env r ms p A t a.place →
      Claim prog c r env ms t n j A a.writes a.place ∨ ReturnLayer c r env ms j st₀ g t n s x a ∨
        InstalledLayer c r env ms j st₀ g A t n s x a

/-- The statement for access `n` of the step after turn `t`. -/
def Done (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p t n : Nat) : Prop :=
  ∀ s x a, MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a → RowAtAccess prog c r env ms p t n s x a

/-- The access being followed, and the statement for those before it. -/
structure Reading (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p t n : Nat)
    (s : StrandId) (x : ActId) (a : Access) : Prop where
  all : RowPremises prog c r env ms p
  lt : t < p
  made : MadeAt ms t n s x a
  named : ¬ OwnRelease (ms t) s a
  outside : OutsideAt c env r ms p t n x a
  before : ∀ t' n', Precedes t' n' t n → ∀ s' x' a', MadeAt ms t' n' s' x' a' →
    a'.writes = true → ¬ OwnRelease (ms t') s' a' → RowAtAccess prog c r env ms p t' n' s' x' a'

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An activation that runs a row after it began has a turn at which it first does. -/
theorem first_exists {j q : Nat} {A : ActId} (after : j < q) {s : StrandId} {st : Strand P} {fr : Frame P}
    (run : RunningFrame c env (ms q) s st fr) (is : fr.act = A) : ∃ e ≤ q, FirstRuns c env ms j A e := by
  induction q using Nat.strongRecOn generalizing s st fr with
  | _ q ih =>
    by_cases early : ∃ i s st fr, j < i ∧ i < q ∧ RunningFrame c env (ms i) s st fr ∧ fr.act = A
    · obtain ⟨i, s, st, fr, gt, lt, run', is'⟩ := early
      obtain ⟨e, le, first⟩ := ih i lt gt run' is'
      exact ⟨e, by omega, first⟩
    · exact ⟨q, Nat.le_refl q, after, ⟨s, st, fr, run, is⟩, fun i s st fr gt lt run' is' =>
        early ⟨i, s, st, fr, gt, lt, run', is'⟩⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem _root_.Kernel.FirstRuns.has {j e : Nat} {A : ActId} (h : FirstRuns c env ms j A e) : (ms e).hasFrame A := by
  obtain ⟨_, _, _, run, rfl⟩ := h.runs
  exact running_has run

/-- How the activation of a running frame began, and that its body reaches the
frame's node. -/
theorem RowPremises.known (R : RowPremises prog c r env ms p) {q : Nat} {s : StrandId} {st : Strand P} {fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} (le : q ≤ p) (run : RunningFrame c env (ms q) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) : Began prog r c env ms q fr.act fn ∧ i ∈ reachableVertices b := by
  obtain ⟨began, _, _, there, reached⟩ := R.laid.began R.paths.selfTail (R.run.before le) run at_.site
  obtain ⟨_, _, _, rfl⟩ := at_.same there
  exact ⟨began, reached⟩

theorem RowPremises.entry (R : RowPremises prog c r env ms p) {q : Nat} {s : StrandId} {st : Strand P} {fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} (le : q ≤ p) (run : RunningFrame c env (ms q) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) {e : Entry} (he : e ∈ f.boundary.row) :
    ∃ ts k₀, EntryAt (r.states fn i) e ts k₀ :=
  entry_at R.paths R.parts (R.unnamed _ (ViewsProof.fn_name at_.fn).1) at_ (R.known le run at_).2 he

theorem RowPremises.same_entry (R : RowPremises prog c r env ms p) {q q' : Nat} {act : ActId} (le : q ≤ p) (le' : q' ≤ p)
    (has : (ms q).hasFrame act) (has' : (ms q').hasFrame act) (x : String) :
    (ms q').store.root? (.binding act (entryName x)) = (ms q).store.root? (.binding act (entryName x)) := by
  rcases Nat.le_total q q' with h | h
  · exact R.refs.entries q q' act x h le' has has'
  · exact (R.refs.entries q' q act x h le has' has).symm

theorem RowPremises.refers_same (R : RowPremises prog c r env ms p) {q q' : Nat} {act : ActId} (le : q ≤ p) (le' : q' ≤ p)
    (has : (ms q).hasFrame act) (has' : (ms q').hasFrame act) {R' : Root} (h : RefersTo (ms q).store act R') :
    RefersTo (ms q').store act R' := by
  obtain ⟨x, u, hu, roots⟩ := h
  exact ⟨x, u, (referent_congr (R.same_entry le le' has has' x)).trans hu, roots⟩

/-- What an entry of an activation's row covers later it covers in an earlier
store too, where no write between the two covers the place. -/
theorem RowPremises.earlier (R : RowPremises prog c r env ms p) {t e₁ e₂ : Nat} {A : ActId} {w : Bool} {d : Place}
    (le : e₁ ≤ e₂) (lt : e₂ < p) (upto : t ≤ p) (has₁ : (ms e₁).hasFrame A) (has₂ : (ms e₂).hasFrame A)
    (h : RowCovers c env prog r ms t A (ms e₂).store w d) (untouched : ¬ Touched ms e₁ e₂ 0 d) :
    RowCovers c env prog r ms t A (ms e₁).store w d := by
  obtain ⟨q, s, st, fr, fn, i, f, b, leq, run, rfl, at_, en, he, wr, cov⟩ := h
  have qp : q ≤ p := by omega
  obtain ⟨ts, k₀, E⟩ := R.entry qp run at_ he
  have same : ∀ R', (ms e₂).store.root? R' =
      (rootStore (ms q).store (ms e₂).store fr.act ⟨.refParam en.root, en.steps⟩).root? R' := by
    intro R'
    by_cases eq : R' = .binding fr.act (entryName en.root)
    · rw [eq]
      exact (R.same_entry qp (by omega) (running_has run) has₂ en.root).trans root_store_entry.symm
    · exact (root_store_other eq).symm
  refine ⟨q, s, st, fr, fn, i, f, b, leq, run, rfl, at_, en, he, wr, ?_⟩
  refine covers_back (Tch := Touched ms e₁ e₂ 0)
    (S := rootStore (ms q).store (ms e₂).store fr.act ⟨.refParam en.root, en.steps⟩) true (fun m => ⟨k₀ + m, E.cuts m⟩) ?_
    ⟨E.plain, E.part, fun k step w here sel => ?_⟩ (fun z hz => ?_) fun m lem => ?_
  · refine referent_congr (Eq.trans ?_ root_store_entry.symm)
    exact R.same_entry qp (by omega) (running_has run) has₁ en.root
  · refine R.crossing e₁ q e₂ 0 (ms e₂).store s st fr fn i f b ⟨.refParam en.root, en.steps⟩ (.path ⟨.refParam en.root, ts⟩)
      (.path ⟨.refParam en.root, ts.take k⟩) step (ts.drop (k + 1)) w le qp lt has₁ (.inl ⟨rfl, rfl⟩) run at_
      (.inl ⟨en, he, rfl⟩) E.whole (.inl ?_) sel
    show Loc.path ⟨.refParam en.root, ts.take k ++ [step] ++ ts.drop (k + 1)⟩ = _
    rw [steps_split here]
  · cases cov' : z.covers d with
    | false => rfl
    | true => exact absurd (Touched.under hz cov') untouched
  · obtain ⟨l, mem, x, sel, hit⟩ := cov m lem
    exact ⟨l, mem, x, (select_same same fr.act _ l.duringCall).symm.trans sel, hit⟩

/-- A path that a call passes, of a place its caller was passed, starts at a
parameter of the caller. -/
theorem RowPremises.passed_root (R : RowPremises prog c r env ms p) {q t : Nat} (le : q ≤ p) (upto : q ≤ t) {s₁ : StrandId}
    {st₁ : Strand P} {g : Frame P} (run : RunningFrame c env (ms q) s₁ st₁ g) {gn : String} {k : Nat} {gf : Fn T K}
    {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb) {site : CallSite} (node : (gb.node k).callSite? = some site)
    {paths : List CodePath} {a : CodePath} (arg : .ref paths ∈ site.args) (mem : a ∈ paths) {v : Sel}
    (hv : rootSel (ms q).store g.act a.root = some v) {d : Place} (over : ∀ ok : Root → Prop, v.RootsIn ok → ok d.root)
    (passed : PassedTo c env r ms p g.act t d) : ∃ y, a.root = .refParam y := by
  cases root : a.root with
  | refParam y => exact ⟨y, rfl⟩
  | binding y =>
    rw [root] at hv
    obtain rfl : Sel.one (Place.binding g.act y) = v := Option.some.inj hv
    exact (passed.not_own (over (fun R' => R' = .binding g.act y)
      ⟨fun z hz => congrArg Place.root (List.mem_singleton.mp hz), fun b hb => by cases hb⟩) .self).elim
  | constant y =>
    rw [root] at hv
    obtain rfl : Sel.one ⟨.constant y, []⟩ = v := Option.some.inj hv
    have is := over (fun R' => R' = .constant y)
      ⟨fun z hz => congrArg Place.root (List.mem_singleton.mp hz), fun b hb => by cases hb⟩
    rcases passed.kind with ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [is] at e <;> cases e
  | state y =>
    rw [root] at hv
    obtain ⟨o, rfl⟩ := state_root hv
    have is := over (fun R' => R' = .state o)
      ⟨fun z hz => congrArg Place.root (List.mem_singleton.mp hz), fun b hb => by cases hb⟩
    obtain ⟨hy, hh⟩ := running_mem run
    have opened := R.paths.opened gn gf gb k site paths a y at₀.fn at₀.body (R.known le run at₀).2 node arg mem root
    rcases passed_in passed upto hy hh .self at₀.site (.inl rfl) with ⟨_, _, e, _⟩ | ⟨o', e, no⟩
    · rw [is] at e
      cases e
    · rw [is] at e
      cases e
      refine (no ⟨y, List.contains_iff_mem.mp opened, ?_⟩).elim
      simp only [rootSel] at hv
      split at hv
      · rename_i o₁ ks found
        cases hv
        exact ⟨ks, found⟩
      · cases hv

/-- Where an entry of the row of an activation that a frame began covers a place
the frame's activation was passed, a parameter of the latter refers to the
storage the place is in. -/
theorem RowPremises.refers_up (R : RowPremises prog c r env ms p) {q t e : Nat} {s₁ : StrandId} {st₁ : Strand P} {g : Frame P}
    {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (lt : q < p) (upto : t ≤ p) (less : q < t)
    (le : e ≤ p) (has : (ms e).hasFrame next) {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T}
    (at₀ : AtNode prog r g.point gn k gf gb) {w : Bool} {d : Place} (passed : PassedTo c env r ms p g.act t d)
    (h : RowCovers c env prog r ms t next (ms e).store w d) : RefersTo (ms q).store g.act d.root := by
  obtain ⟨q', s', st', fr, fn, i, f, b, le', run', rfl, at', en, he, wr, cov⟩ := h
  have q'p : q' ≤ p := by omega
  have qp := Nat.le_of_lt lt
  obtain ⟨ts, k₀, E⟩ := R.entry q'p run' at' he
  obtain ⟨u, hu, ur⟩ := entry_root E cov
  have hu : rootSel (ms (q + 1)).store fr.act (.refParam en.root) = some u :=
    (referent_congr (R.same_entry le lt has begins.begun en.root)).trans hu
  obtain ⟨began, _⟩ := R.known q'p run' at'
  cases node : (gb.node k).callSite? with
  | none => exact ⟨en.root, u, R.refs.launched begins lt at₀ node hu, ur⟩
  | some site =>
    obtain rfl := Began.callee R.run begins lt at₀ node q'p began
    obtain ⟨⟨ch, passedp, stands⟩, back⟩ := R.passed (ms q) s₁ st₁ g (ms (q + 1)) fr.act gn k gf gb site f.boundary begins
      (R.run.reaches lt (Nat.le_refl p)) at₀ node (boundary_of at'.fn)
    obtain ⟨paths, arg⟩ := back en.root u hu
    obtain ⟨u₁, hu₁, keep⟩ := stands en.root paths arg
    obtain rfl : u = u₁ := Option.some.inj (hu.symm.trans hu₁)
    obtain ⟨l, u', res, held, target, sel, pre⟩ := keep (.inl ⟨en, he, rfl⟩)
    obtain ⟨v, hv, vr⟩ := select_roots held target sel
    rw [R.paths.rooted gn k _ _ res, rootSel_recall] at hv
    have over : ∀ ok : Root → Prop, v.RootsIn ok → ok d.root := fun ok hv => ur ok (prefix_roots pre (vr ok hv))
    obtain ⟨y, root⟩ := R.passed_root qp (Nat.le_of_lt less) begins.running at₀ node (argument_mem arg)
      (passedp en.root paths arg).1 hv over passed
    rw [root] at hv
    exact ⟨y, v, hv, over⟩

/-- To exclude a competing write, even the weaker, read-only hit of the
callee's entry suffices. Transfer that hit in the current store, with each
frame's references recalled. This needs no history of previous writes or
proof that a summary's target is writable in the current store. -/
theorem Linked.readAt {gn : String} {k i : Nat} {gf f : Fn T K} {gb b : BodyView T} {site : CallSite}
    {pt pt' : P} {ok : String → Prop} {ch : String → CodePath} {vg v : Valuation} {S s : Store}
    {ga a : ActId} {tg to_ : Nat × String → Option Sel} {d : Place} {en : Entry} {w : Bool}
    (L : Linked ok (r.states gn k) vg S ga tg f.boundary site.args (r.states site.callee i) v s a ch)
    (paths : PathsResolveByStep prog r) (parts : PartsEndPaths prog r) (unnamed : f.boundary.NamesNoSummary)
    (caller : AtNode prog r pt gn k gf gb) (rk : k ∈ reachableVertices gb) (node : (gb.node k).callSite? = some site)
    (callee : AtNode prog r pt' site.callee i f b) (ri : i ∈ reachableVertices b)
    (he : en ∈ f.boundary.row) (kept : ok en.root)
    (hit : (r.states site.callee i).CoversDuring v s a to_ w ⟨.refParam en.root, en.steps⟩ d) :
    (∃ ps, f.boundary.argument site.args en.root = some (.ref ps)) ∧
      (r.states gn k).CoversDuring vg S ga tg false
        { ch en.root with steps := (ch en.root).steps ++ en.steps.map (substStep f.boundary site.args) } d := by
  obtain ⟨ts, k₀, E⟩ := entry_at paths parts unnamed callee ri he
  obtain ⟨u, hu, _⟩ := entry_root E hit
  obtain ⟨⟨ps, arg⟩, roots, selects⟩ := L.passed _ _ en.root u (row_cover he) rfl hu
  obtain ⟨l, u', res, held, target, sel, pre⟩ := selects kept
  have mem := L.chosen _ _ arg
  have plain := paths.passed gn gf gb k site ps _ l caller.fn caller.body rk node (argument_mem arg) mem res
  obtain ⟨_, resolved⟩ := paths.called gn gf gb k site f b i ps _ en _ l caller.fn caller.body rk node
    callee.fn callee.body ri he arg mem E.whole res
  have ns := ViewsProof.subst_noSummary (callee := f.boundary) (args := site.args) (unnamed.1 en he)
  obtain ⟨us, rfl, len, cuts⟩ := path_cuts paths ns res resolved
  obtain ⟨_, l', us', res', eq, shapes, vals⟩ := L.steps _ _ _ en.root ts _ (.row en he) (row_cover he) rfl E.whole resolved
  obtain rfl := Option.some.inj (res.symm.trans res')
  obtain rfl := extend_inj eq
  rw [List.length_map] at len
  obtain rfl : k₀ = 0 := by
    have shapesLen := from_length shapes
    have entryLen := E.length
    omega
  exact ⟨⟨ps, arg⟩, hits_call (write := false) (p := ch en.root) (qs := en.steps.map (substStep f.boundary site.args))
    L.cells hu roots pre sel plain (held_plain held) target (fun e => nomatch e) shapes vals E.plain
    (List.length_map _) (.inr rfl) E.cuts (fun m _ => paths.cut gn k _ m _ res)
    (fun m => by rw [Nat.zero_add]; exact cuts m) (covers_less (fun e => nomatch e) (ov_covers_refl _) hit)⟩

variable {t n : Nat} {s : StrandId} {x : ActId} {a : Access}

/-- A write that covered the access before it gives it its entry. -/
theorem Reading.answer (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    {A : ActId} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A) (lt : j < p) (no : ¬ SuppliedRun r ms p A)
    (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place) {e : Nat}
    (first : FirstRuns c env ms j A e) (refers : RefersTo (ms e).store A a.place.root) {t₁ n₁ : Nat}
    (le : t₁ < t ∨ t₁ = t ∧ n₁ ≤ n) (touched : Touched ms e t₁ n₁ a.place) :
    Claim prog c r env ms t n j A a.writes a.place := by
  obtain ⟨t', n', s', x', a', after, pre, made, writes, cov⟩ := touched
  have pre := precedes_mono pre le
  have less : t' ≤ t := by
    unfold Precedes at pre
    omega
  obtain ⟨from', named⟩ := F.outside j s₀ st₀ g A begins lt no e t' n' s' x' a' first
    from_ passed refers after pre made writes cov
  have got := F.before t' n' pre s' x' a' made writes named j s₀ st₀ g A begins lt no from'
    ((passed.root (covers_root cov).symm).less less)
  rcases got with claim | transfer | wrapper
  · exact claim.less pre (fun _ => writes) cov
  · have split := (F.all.handBack t' (Nat.lt_of_le_of_lt less F.lt)).separate
      n' s' x' a' j s₀ st₀ g A e begins no made transfer from' ((passed.root (covers_root cov).symm).less less) first after
    rw [← covers_root cov] at split
    exact (split refers).elim
  · exact (wrapper.not_refers first refers).elim

/-- An entry of a frame's row under which the access lies in a later store covers
it in the store the activation first ran in. -/
theorem Reading.settled (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g : Frame P}
    {fr : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (from_ : BegunFrom c env ms p fr.act x) (passed : PassedTo c env r ms p fr.act t a.place) {q t₁ n₁ : Nat}
    (le : t₁ < t ∨ t₁ = t ∧ n₁ ≤ n) (upto : q ≤ t₁) {S : Store} (at_S : StoreAt c env ms t₁ n₁ S) {s₁ : StrandId}
    {st : Strand P} (run : RunningFrame c env (ms q) s₁ st fr) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) {e : Entry} (he : e ∈ f.boundary.row)
    (wr : a.writes = true → e.cat = .writes) (during : Bool)
    (h : ∀ m ≤ e.steps.length, ∃ l ∈ (r.states fn i).reached a.writes ⟨.refParam e.root, e.steps.take m⟩,
      Hit (r.states fn i).tc (r.val (ms q) fr) (rootStore (ms q).store S fr.act ⟨.refParam e.root, e.steps⟩) fr.act
        (r.targets (ms q) fr) a.writes a.place (if during then l.duringCall else l)) :
    Claim prog c r env ms t n j fr.act a.writes a.place := by
  have R := F.all
  have tp := F.lt
  have qt : q ≤ t := by omega
  have qp : q ≤ p := by omega
  have after : j < q := begun_later R.run begins lt .self qp (running_allocated run)
  obtain ⟨e₀, le₀, first⟩ := first_exists after run rfl
  obtain ⟨ts, k₀, E⟩ := R.entry qp run at_ he
  have same : rootSel (ms e₀).store fr.act (.refParam e.root) =
      rootSel (rootStore (ms q).store S fr.act ⟨.refParam e.root, e.steps⟩) fr.act (.refParam e.root) := by
    refine referent_congr (Eq.trans ?_ root_store_entry.symm)
    exact R.same_entry qp (by omega) (running_has run) first.has e.root
  by_cases touched : Touched ms e₀ t₁ n₁ a.place
  · refine F.answer begins lt (not_supplied R.run R.laid R.paths begins lt qp run rfl at_) from_ passed first ?_ le touched
    obtain ⟨l, mem, hit⟩ := h 0 (Nat.zero_le _)
    obtain ⟨ss, rfl, nd⟩ := reached_path (E.cuts 0) (fun mem => E.plain (List.mem_of_mem_take mem)) mem
    obtain ⟨u, hu, roots⟩ : ∃ u, rootSel (rootStore (ms q).store S fr.act ⟨.refParam e.root, e.steps⟩) fr.act
        (.refParam e.root) = some u ∧ ∀ ok : Root → Prop, u.RootsIn ok → ok a.place.root := by
      cases during with
      | true => exact hit_root (deref_during nd) hit
      | false => exact hit_root nd hit
    exact ⟨e.root, u, same.trans hu, roots⟩
  refine .inr ⟨e₀, Nat.le_trans le₀ qt, first, q, s₁, st, fr, fn, i, f, b, qt, run, rfl, at_, e, he, wr, ?_⟩
  refine covers_back (Tch := Touched ms e₀ t₁ n₁) during (fun m => ⟨k₀ + m, E.cuts m⟩) same
    ⟨E.plain, E.part, fun k step w here sel => ?_⟩ (fun z hz => ?_) h
  · refine R.crossing e₀ q t₁ n₁ S s₁ st fr fn i f b ⟨.refParam e.root, e.steps⟩ (.path ⟨.refParam e.root, ts⟩)
      (.path ⟨.refParam e.root, ts.take k⟩) step (ts.drop (k + 1)) w (by omega) qp (by omega) first.has at_S run at_
      (.inl ⟨e, he, rfl⟩) E.whole (.inl ?_) sel
    show Loc.path ⟨.refParam e.root, ts.take k ++ [step] ++ ts.drop (k + 1)⟩ = _
    rw [steps_split here]
  · cases cov : z.covers a.place with
    | false => rfl
    | true => exact absurd (Touched.under hz cov) touched

/-! ## From an activation to the one that began it -/

/-- The entry named by a node, read with the frame's original
referent but with the contents at the selected turn. -/
def EntryCover (r : Realization T P) (m : Machine P) (g : Frame P) (gn : String) (k : Nat)
    (gf : Fn T K) (S : Store) (w : Bool) (d : Place) : Prop :=
  ∃ en ∈ gf.boundary.row, (w = true → en.cat = .writes) ∧
    (r.states gn k).CoversDuring (r.val m g)
      (rootStore m.store S g.act ⟨.refParam en.root, en.steps⟩) g.act (r.targets m g) w
      ⟨.refParam en.root, en.steps⟩ d

theorem RowPremises.contributed_entry (R : RowPremises prog c r env ms p)
    {g : Frame P} {q e : Nat} {w : Bool} {d : Place} {gn : String} {k : Nat}
    {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb) (bound : k < gb.nodes.length)
    {X : PathAccess} (mem : X ∈ nodeContributes prog gb k) (write : w = true → X.write = true) {y : String}
    (root : X.path.root = .refParam y)
    (cov : (r.states gn k).CoversDuring (r.val (ms q) g) (rootStore (ms q).store (ms e).store g.act X.path) g.act
      (r.targets (ms q) g) w (X.path.upTo (anchorSteps X.path.steps).length) d) :
    EntryCover r (ms q) g gn k gf (ms e).store w d := by
  obtain ⟨en, he, wr, cuts⟩ := entry_named R.laid.accepted (R.unnamed _ (ViewsProof.fn_name at₀.fn).1) at₀ bound
    mem root
  have eroot : X.path.root = .refParam en.root := (congrArg CodePath.root (cuts 0 (Nat.zero_le _)).2.2).symm
  have same : rootStore (ms q).store (ms e).store g.act X.path =
      rootStore (ms q).store (ms e).store g.act ⟨.refParam en.root, en.steps⟩ := by
    unfold rootStore
    rw [eroot]
  refine ⟨en, he, fun h => wr (write h), ?_⟩
  intro m lem
  change m ≤ en.steps.length at lem
  obtain ⟨leA, leX, eq⟩ := cuts m lem
  have here := cov m (by
    show m ≤ (X.path.steps.take _).length
    rw [List.length_take]
    omega)
  rw [up_to_cut _ leA, same] at here
  have aligned := R.paths.projection gn gf gb k at₀.fn at₀.body (ms q) g at₀.site X mem _ root m leA
  rw [← eq] at aligned
  exact aligned.during here

/-- Transport an entry across a recorded handoff. Its referent is
read from the calling frame even when that frame has been replaced. -/
theorem RowPremises.entry_before (R : RowPremises prog c r env ms p)
    {g : Frame P} {u q e : Nat} {w : Bool} {d : Place} {gn : String} {k : Nat}
    {gf : Fn T K} {gb : BodyView T} {st : Strand P} {strand : StrandId}
    (le : u ≤ q) (next : q ≤ e) (lt : e < p) (upto : e ≤ t)
    (run : RunningFrame c env (ms q) strand st g) (at_ : AtNode prog r g.point gn k gf gb)
    (has : (ms u).hasFrame g.act) (h : EntryCover r (ms q) g gn k gf (ms e).store w d)
    (clean : ¬ Touched ms u e 0 d) : RowCovers c env prog r ms t g.act (ms u).store w d := by
  obtain ⟨en, he, wr, cover⟩ := h
  have qp : q ≤ p := by omega
  obtain ⟨ts, k₀, E⟩ := R.entry qp run at_ he
  have same : rootSel (ms u).store g.act (.refParam en.root) =
      rootSel (rootStore (ms q).store (ms e).store g.act ⟨.refParam en.root, en.steps⟩) g.act (.refParam en.root) :=
    referent_congr ((R.same_entry qp (by omega) (running_has run) has en.root).trans root_store_entry.symm)
  refine ⟨q, strand, st, g, gn, k, gf, gb, Nat.le_trans next upto, run, rfl, at_, en, he, wr, ?_⟩
  refine covers_back (Tch := Touched ms u e 0) true (fun m => ⟨k₀ + m, E.cuts m⟩) same
    ⟨E.plain, E.part, fun i step z here sel => ?_⟩ (fun z hz => ?_) cover
  · refine R.crossing u q e 0 (ms e).store strand st g gn k gf gb ⟨.refParam en.root, en.steps⟩ (.path ⟨.refParam en.root, ts⟩)
      (.path ⟨.refParam en.root, ts.take i⟩) step (ts.drop (i + 1)) z (by omega) qp lt has (.inl ⟨rfl, rfl⟩)
      run at_ (.inl ⟨en, he, rfl⟩) E.whole (.inl ?_) sel
    show Loc.path ⟨.refParam en.root, ts.take i ++ [step] ++ ts.drop (i + 1)⟩ = _
    rw [steps_split here]
  · exact Bool.eq_false_iff.mpr fun over => clean (hz.under over)

/-- A path that a frame's node contributes covers the access in a store since the
frame ran the node: so does an entry of the frame's row. -/
theorem Reading.from_contributed (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g₀ g : Frame P} (begins₀ : BeginsAt c env (ms j) s₀ st₀ g₀ (ms (j + 1)) g.act) (lt₀ : j < p)
    (from_ : BegunFrom c env ms p g.act x) (passed : PassedTo c env r ms p g.act t a.place) {q e : Nat} (le : q ≤ e)
    (upto : e ≤ t) {s₁ : StrandId} {st₁ : Strand P} (run : RunningFrame c env (ms q) s₁ st₁ g) {gn : String} {k : Nat}
    {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb) (bound : k < gb.nodes.length)
    {X : PathAccess} (mem : X ∈ nodeContributes prog gb k) (write : a.writes = true → X.write = true) {y : String}
    (root : X.path.root = .refParam y)
    (cov : (r.states gn k).CoversDuring (r.val (ms q) g) (rootStore (ms q).store (ms e).store g.act X.path) g.act
      (r.targets (ms q) g) a.writes (X.path.upTo (anchorSteps X.path.steps).length) a.place) :
    Claim prog c r env ms t n j g.act a.writes a.place := by
  obtain ⟨en, he, wr, cover⟩ := F.all.contributed_entry (g := g) (q := q) (e := e) at₀ bound mem write root cov
  exact F.settled begins₀ lt₀ from_ passed (t₁ := e) (n₁ := 0) (by omega) le (.inl ⟨rfl, rfl⟩) run at₀ he wr true cover

/-- Between an activation and a member that runs its own statements every launch
stands at a node that is no call. So the positions of an entry have the values
that a frame of the activation gives them, whatever the member's binders are. -/
theorem RowPremises.positions_within (R : RowPremises prog c r env ms p) {A B : ActId}
    (within : RunsWithin c env prog r ms p A B) : ∀ {u : Nat} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String}
      {i : Nat} {f : Fn T K} {b : BodyView T} {en : Entry} {ts : List (StepR T)} {k₀ : Nat}, u ≤ p →
      RunningFrame c env (ms u) s st fr → fr.act = B → AtNode prog r fr.point fn i f b → en ∈ f.boundary.row →
      EntryAt (r.states fn i) en ts k₀ →
      ∃ q s₁ st₁ g k us, q ≤ u ∧ RunningFrame c env (ms q) s₁ st₁ g ∧ g.act = A ∧ AtNode prog r g.point fn k f b ∧
        EntryAt (r.states fn k) en us k₀ ∧ SameShapes ts us ∧
        SamePositions (r.val (ms u) fr) (r.val (ms q) g) ts us := by
  induction within with
  | self =>
    intro u s st fr fn i f b en ts k₀ _ run is at_ _ E
    exact ⟨u, s, st, fr, i, ts, Nat.le_refl u, run, is, at_, E, rfl, rfl⟩
  | member _ begins lt at₀ node ih =>
    intro u s' st' fr fn i f b en ts k₀ up run' is at' he E
    subst is
    have jp := Nat.le_of_lt lt
    have reached₀ := (R.known jp begins.running at₀).2
    obtain ⟨began, reached'⟩ := R.known up run' at'
    obtain rfl := Began.launched R.run began begins lt at₀ node up
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have later := begun_later R.run begins lt .self up (running_allocated run')
    obtain ⟨us, k₁, E₁⟩ := R.entry jp begins.running at₀ he
    obtain ⟨ts', same, each⟩ := R.paths.own _ _ _ i _ _ en.root _ at₀.fn at₀.body reached' (row_cover he) rfl E.whole
    obtain rfl : ts = ts' := congrArg RPlace.steps (Loc.path.inj same)
    obtain ⟨us', res', shapes⟩ := each _ reached₀
    obtain rfl : us = us' := congrArg RPlace.steps (Loc.path.inj (Option.some.inj (E₁.whole.symm.trans res')))
    obtain rfl : k₀ = k₁ := by
      have a := congrArg List.length (shapes : ts.map StepR.shape = us.map StepR.shape)
      rw [List.length_map, List.length_map, E.length, E₁.length] at a
      omega
    have vals := (R.positions u up s' st' fr _ i _ _ run' at').2.1 _ _ _ _ _ _ _ _ en.root ts us
      begins (R.run.reaches later up) at₀ node (row_cover he) E.whole E₁.whole
    obtain ⟨q, s₁, st₁, g₁, k, vs, le, run₁, act, at₁, E₂, shapes₂, vals₂⟩ := ih jp begins.running rfl at₀ he E₁
    exact ⟨q, s₁, st₁, g₁, k, vs, Nat.le_trans le (Nat.le_of_lt later), run₁, act, at₁, E₂,
      Eq.trans shapes shapes₂, Eq.trans vals vals₂⟩

/-- A path of a node that a member of the activation's body ran covers a place,
its parameter read at the activation: so does an entry of the row, at a frame of
the activation itself, in the same store. -/
theorem RowPremises.within_entry (R : RowPremises prog c r env ms p) {A : ActId} {u e : Nat} (le : u ≤ e)
    (upto : e ≤ p) {s₁ : StrandId} {st₁ : Strand P} {fr : Frame P} (run : RunningFrame c env (ms u) s₁ st₁ fr)
    (within : RunsWithin c env prog r ms p A fr.act) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) (bound : i < b.nodes.length) {X : PathAccess}
    (mem : X ∈ nodeContributes prog b i) {y : String} (root : X.path.root = .refParam y) (has : (ms e).hasFrame A)
    {w : Bool} {d : Place}
    (cov : (r.states fn i).CoversDuring (r.val (ms u) fr) (ms e).store A (r.targets (ms u) fr) w
      (X.path.upTo (anchorSteps X.path.steps).length) d) :
    ∃ q s₂ st₂ g k en, q ≤ u ∧ RunningFrame c env (ms q) s₂ st₂ g ∧ g.act = A ∧ AtNode prog r g.point fn k f b ∧
      en ∈ f.boundary.row ∧ (X.write = true → en.cat = .writes) ∧
      (r.states fn k).CoversDuring (r.val (ms q) g)
        (rootStore (ms q).store (ms e).store g.act ⟨.refParam en.root, en.steps⟩) g.act (r.targets (ms q) g) w
        ⟨.refParam en.root, en.steps⟩ d := by
  obtain ⟨en, he, wr, cuts⟩ := entry_named R.laid.accepted (R.unnamed _ (ViewsProof.fn_name at_.fn).1) at_ bound
    mem root
  have here : (r.states fn i).CoversDuring (r.val (ms u) fr) (ms e).store A (r.targets (ms u) fr) w
      ⟨.refParam en.root, en.steps⟩ d := by
    intro m lem
    obtain ⟨leA, leX, eq⟩ := cuts m lem
    have there := cov m (by
      show m ≤ (X.path.steps.take _).length
      rw [List.length_take]
      omega)
    rw [up_to_cut _ leA] at there
    have aligned := R.paths.projection fn f b i at_.fn at_.body (ms u) fr at_.site X mem _ root m leA
    rw [← eq] at aligned
    exact aligned.during there
  obtain ⟨ts, k₀, E⟩ := R.entry (Nat.le_trans le upto) run at_ he
  obtain ⟨q, s₂, st₂, g, k, us, before, run₂, act, at₂, E₂, shapes, vals⟩ :=
    R.positions_within within (Nat.le_trans le upto) run rfl at_ he E
  subst act
  obtain ⟨v, hv, _⟩ := entry_root E here
  have same : ∀ R', (ms e).store.root? R' =
      (rootStore (ms q).store (ms e).store g.act ⟨.refParam en.root, en.steps⟩).root? R' := fun R' =>
    (root_store_same rfl (R.same_entry (by omega) upto (running_has run₂) has en.root) R').symm
  exact ⟨q, s₂, st₂, g, k, en, before, run₂, rfl, at₂, he, wr,
    covers_alike_at (vg := r.val (ms q) g) (tg := r.targets (ms q) g) (R.paths.cells _ _ _ _) hv
      ((root_same same g.act _).symm.trans hv) ⟨fun z _ => same z.root, fun z _ => same z.root⟩
      shapes vals E.plain E.cuts E₂.cuts here⟩

/-- Such a path of a member's node covers the access: so does an entry of the
activation's row in the store the activation first ran in. -/
theorem Reading.from_within (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g₀ : Frame P} {A : ActId} (begins₀ : BeginsAt c env (ms j) s₀ st₀ g₀ (ms (j + 1)) A) (lt₀ : j < p)
    (from_ : BegunFrom c env ms p A x) (passed : PassedTo c env r ms p A t a.place) {u e : Nat} (le : u ≤ e)
    (upto : e ≤ t) {s₁ : StrandId} {st₁ : Strand P} {fr : Frame P} (run : RunningFrame c env (ms u) s₁ st₁ fr)
    (within : RunsWithin c env prog r ms p A fr.act) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) (bound : i < b.nodes.length) {X : PathAccess}
    (mem : X ∈ nodeContributes prog b i) (write : a.writes = true → X.write = true) {y : String}
    (root : X.path.root = .refParam y) (has : (ms e).hasFrame A)
    (cov : (r.states fn i).CoversDuring (r.val (ms u) fr) (ms e).store A (r.targets (ms u) fr) a.writes
      (X.path.upTo (anchorSteps X.path.steps).length) a.place) :
    Claim prog c r env ms t n j A a.writes a.place := by
  have tp := F.lt
  obtain ⟨q, s₂, st₂, g, k, en, before, run₂, act, at₂, he, wr, cover⟩ :=
    F.all.within_entry le (by omega) run within at_ bound mem root has cov
  subst act
  exact F.settled begins₀ lt₀ from_ passed (t₁ := e) (n₁ := 0) (by omega) (Nat.le_trans before le) (.inl ⟨rfl, rfl⟩)
    run₂ at₂ he (fun w => wr (write w)) true cover

/-- The substituted entry chosen while climbing a real function call.
Keep the declared steps and the actual argument before node projection. -/
def SubstitutedFrom (prog : Prog T K) (site : CallSite) (a : PathAccess) : Prop :=
  ∃ b, boundaryOf prog site.callee = some b ∧
    ∃ e ∈ b.row, ∃ paths : List CodePath, ∃ path ∈ paths, ∃ X ∈ b.substRow site.args,
      b.params.findIdx? (·.name == e.root) = some X.arg ∧ site.args[X.arg]? = some (.ref paths) ∧
      X.declared = some e.steps ∧ X.access =
        ⟨e.cat == .writes, { path with steps := path.steps ++ e.steps.map (substStep b site.args) }⟩ ∧
      a = X.access

/-- An entry of a callee's row covers a place as the call began it: so does a path
that the call puts for the entry in its node. -/
theorem RowPremises.call_over_source (R : RowPremises prog c r env ms p) {q t : Nat} (lt : q < p) (less : q < t) (upto : t ≤ p)
    {s₁ : StrandId} {st₁ : Strand P} {g : Frame P} {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next)
    {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb) {site : CallSite}
    (node : (gb.node k).callSite? = some site) {w : Bool} {d : Place} (passed : PassedTo c env r ms p g.act t d)
    (h : RowCovers c env prog r ms t next (ms (q + 1)).store w d) :
    ∃ X, SubstitutedFrom prog site X ∧ X ∈ nodeContributes prog gb k ∧ (w = true → X.write = true) ∧ (∃ y, X.path.root = .refParam y) ∧
      (r.states gn k).CoversDuring (r.val (ms q) g) (rootStore (ms q).store (ms (q + 1)).store g.act X.path) g.act
        (r.targets (ms q) g) w X.path d := by
  have qp : q ≤ p := by omega
  have qp' : q < p := lt
  obtain ⟨q', s', st', fr, fn, i, f, b, le', run', rfl, at', en, he, wr, cov⟩ := h
  have q'p : q' ≤ p := by omega
  have reached₀ := (R.known qp begins.running at₀).2
  obtain ⟨began, reached'⟩ := R.known q'p run' at'
  obtain rfl := Began.callee R.run begins qp' at₀ node q'p began
  have bo := boundary_of at'.fn
  have later : q < q' := begun_later R.run begins qp' .self q'p (running_allocated run')
  obtain ⟨⟨ch, passedp, stands⟩, back⟩ := R.passed (ms q) s₁ st₁ g (ms (q + 1)) fr.act gn k gf gb site f.boundary begins
    (R.run.reaches (by omega) (Nat.le_refl p)) at₀ node bo
  obtain ⟨ts, k₀, E⟩ := R.entry q'p run' at' he
  obtain ⟨u, hu, ur⟩ := entry_root E cov
  obtain ⟨paths, arg⟩ := back en.root u hu
  obtain ⟨u₁, hu₁, keep⟩ := stands en.root paths arg
  obtain rfl : u = u₁ := Option.some.inj (hu.symm.trans hu₁)
  obtain ⟨l, u', res, held, target, sel, pre⟩ := keep (.inl ⟨en, he, rfl⟩)
  have chm : ch en.root ∈ paths := (passedp en.root paths arg).1
  have argm := argument_mem arg
  have plain := R.paths.passed gn gf gb k site paths (ch en.root) l at₀.fn at₀.body reached₀ node argm chm res
  obtain ⟨l'', res''⟩ := R.paths.called gn gf gb k site f b i paths (ch en.root) en _ l at₀.fn at₀.body reached₀ node
    at'.fn at'.body reached' he arg chm E.whole res
  have noSummary := ViewsProof.subst_noSummary (callee := f.boundary) (args := site.args)
    ((R.unnamed _ (ViewsProof.fn_name at'.fn).1).1 en he)
  obtain ⟨us, rfl, len, cuts⟩ := path_cuts R.paths noSummary res res''
  have compared : ComparedAs f.boundary site.args ch (en.cat == .writes) ⟨.refParam en.root, en.steps⟩ _ := .row en he
  obtain ⟨l₁, us₁, res₁, eq₁, shapes⟩ := R.paths.call gn gf gb k site f b i ch (en.cat == .writes)
    ⟨.refParam en.root, en.steps⟩ _ en.root ts _ at₀.fn at₀.body reached₀ node at'.fn at'.body reached' compared rfl
    (fun y paths h => (passedp y paths h).1) E.whole res''
  obtain rfl : l = l₁ := Option.some.inj (res.symm.trans res₁)
  obtain rfl := extend_inj eq₁
  have vals := (R.positions q' q'p s' st' fr site.callee i f b run' at').1 (ms q) s₁ st₁ g (ms (q + 1)) gn k gf gb site ch
    (en.cat == .writes) ⟨.refParam en.root, en.steps⟩ _ en.root ts l us begins (R.run.reaches later q'p) at₀ node rfl passedp
    compared rfl E.whole res res''
  rw [List.length_map] at len
  obtain rfl : k₀ = 0 := by
    have a := from_length shapes
    have b := E.length
    omega
  have roots : u.RootsIn fun R' => (ms (q + 1)).store.root? R' =
      ((ms q).store.recall (ms (q + 1)).store g.act).root? R' := by
    refine roots_imp (roots_and (R.refs.referents (q + 1) q fr.act en.root u qp' qp begins.begun hu)
      (R.refs.referents (q + 1) (q + 1) fr.act en.root u qp' qp' begins.begun hu)) fun R' no => ?_
    exact (recall_other (recalls_none no.1 no.2)).symm
  have hits := hits_call (og := r.states gn k) (vg := r.val (ms q) g) (S := (ms q).store.recall (ms (q + 1)).store g.act)
    (ga := g.act) (tg := r.targets (ms q) g) (p := ch en.root) (qs := en.steps.map (substStep f.boundary site.args))
    (R.paths.cells _ _ _ _) hu roots pre sel plain (held_plain held) target
    (fun w => R.arguments q qp' s₁ st₁ g fr.act gn k gf gb site f.boundary en paths (ch en.root) l begins at₀ node bo he
      (wr w) arg chm res target)
    shapes vals E.plain (List.length_map _) (.inr rfl) E.cuts
    (fun m _ => R.paths.cut gn k (ch en.root) m l res) (fun m => by rw [Nat.zero_add]; exact cuts m) cov
  have supplied := arg
  unfold Boundary.argument at supplied
  obtain ⟨idx, found, actual⟩ := Option.bind_eq_some_iff.mp supplied
  let X : CallEffect :=
    { arg := idx, declared := some en.steps, access := ⟨en.cat == .writes, { ch en.root with
      steps := (ch en.root).steps ++ en.steps.map (substStep f.boundary site.args) }⟩ }
  have eq : X.access = ⟨en.cat == .writes, { ch en.root with
      steps := (ch en.root).steps ++ en.steps.map (substStep f.boundary site.args) }⟩ := rfl
  have row : X ∈ f.boundary.substRow site.args :=
    ViewsProof.mem_substRow.mpr ⟨en, he, idx, found, paths, actual, ch en.root, chm, rfl⟩
  have hX : X ∈ callAccesses f.boundary site.args := List.mem_append_left _ row
  have mem := call_contributes node bo hX
  have writes : w = true → X.access.write = true := fun k => by
    rw [eq]
    exact beq_iff_eq.mpr (wr k)
  have path : X.access.path = ⟨(ch en.root).root, (ch en.root).steps ++ en.steps.map (substStep f.boundary site.args)⟩ := by
    rw [eq]
  obtain ⟨v, hv, vr⟩ := select_roots held target sel
  have known := R.paths.rooted gn k _ _ res
  rw [known, rootSel_recall] at hv
  have over : ∀ ok : Root → Prop, v.RootsIn ok → ok d.root := fun ok hv => ur ok (prefix_roots pre (vr ok hv))
  obtain ⟨y, root⟩ := R.passed_root qp (Nat.le_of_lt less) begins.running at₀ node argm chm hv over passed
  rw [root] at hv known path hits res''
  refine ⟨X.access, ⟨f.boundary, bo, en, he, paths, ch en.root, chm, X, row, found,
    actual, rfl, eq, rfl⟩, mem, writes, ⟨y, by rw [path]⟩, ?_⟩
  rw [path]
  -- The two views of the store the call left hold the same where the path goes.
  have same : v.RootsIn fun R' =>
      (rootStore (ms q).store (ms (q + 1)).store g.act
        ⟨.refParam y, (ch en.root).steps ++ en.steps.map (substStep f.boundary site.args)⟩).root? R' =
      ((ms q).store.recall (ms (q + 1)).store g.act).root? R' := by
    refine roots_imp (roots_and (R.refs.referents q q g.act y v qp qp (running_has begins.running) hv)
      (R.refs.referents q (q + 1) g.act y v qp qp' (running_has begins.running) hv)) fun R' no => ?_
    rw [recall_other (recalls_none no.1 no.2)]
    exact root_store_other (entry_holds hv no.1)
  have there : rootSel ((ms q).store.recall (ms (q + 1)).store g.act) g.act (.refParam y) = some v :=
    (rootSel_recall _ _ _ _).trans hv
  intro m le
  obtain ⟨l₀, mem₀, z, sel₀, hit⟩ := hits m le
  obtain ⟨l₁, res₁⟩ := reached_resolves mem₀
  have known₁ : l₁.known.root = .refParam y := R.paths.rooted gn k _ _ res₁
  obtain ⟨nd, parts⟩ := R.parts gn gf gb k _ l₁ at₀.fn at₀.body
    (.inr ⟨X.access, mem, ⟨y, by rw [path]⟩, m, by rw [path]⟩) res₁
  refine reached_back (Tch := fun _ => False) res₁ (same_alike (fun _ h => h) ?_ nd parts ?_ ?_) (fun _ h => h.elim)
    mem₀ true sel₀ hit
  · rw [known₁]
    exact ((referent_congr root_store_entry).trans hv).trans there.symm
  · intro v' hv'
    rw [known₁] at hv'
    obtain rfl := Option.some.inj (there.symm.trans hv')
    exact same
  · rintro k' t' s'' m' x' rfl hx
    obtain ⟨l₂, res₂, cut⟩ := R.paths.cut gn k _ m _ res''
    obtain rfl := Option.some.inj (res₁.symm.trans res₂)
    cases l with
    | path => exact False.elim cut
    | cover k₁ t₁ s₂ m₁ =>
      obtain ⟨_, same_target, _⟩ := cut
      rw [same_target] at hx
      obtain ⟨v', hv', roots'⟩ := target_roots held target hx
      rw [show k₁.root = .refParam y from known] at hv'
      obtain rfl := Option.some.inj (there.symm.trans hv')
      exact roots' _ same

/-- An entry of a callee's row covers a place as the call began it: so does a path
that the call puts for the entry in its node. -/
theorem RowPremises.call_over (R : RowPremises prog c r env ms p) {q t : Nat} (lt : q < p) (less : q < t) (upto : t ≤ p)
    {s₁ : StrandId} {st₁ : Strand P} {g : Frame P} {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next)
    {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb) {site : CallSite}
    (node : (gb.node k).callSite? = some site) {w : Bool} {d : Place} (passed : PassedTo c env r ms p g.act t d)
    (h : RowCovers c env prog r ms t next (ms (q + 1)).store w d) :
    ∃ X ∈ nodeContributes prog gb k, (w = true → X.write = true) ∧ (∃ y, X.path.root = .refParam y) ∧
      (r.states gn k).CoversDuring (r.val (ms q) g) (rootStore (ms q).store (ms (q + 1)).store g.act X.path) g.act
        (r.targets (ms q) g) w X.path d := by
  obtain ⟨X, _, mem, facts⟩ := R.call_over_source lt less upto begins at₀ node passed h
  exact ⟨X, mem, facts⟩

theorem RowPremises.member_entry (R : RowPremises prog c r env ms p)
    {g : Frame P} {w : Bool} {d : Place} (tp : t < p) {q : Nat} {s₁ : StrandId}
    {st₁ : Strand P} {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (ltq : q < t)
    {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = none)
    (h : RowCovers c env prog r ms t next (ms (q + 1)).store w d) :
    EntryCover r (ms q) g gn k gf (ms (q + 1)).store w d := by
  have qp : q ≤ p := by omega
  have qp' : q < p := by omega
  obtain ⟨q', s', st', fr, fn, i, f, b, le', run', rfl, at', en, he, wr, cov⟩ := h
  have q'p : q' ≤ p := by omega
  have reached₀ := (R.known qp begins.running at₀).2
  obtain ⟨began, reached'⟩ := R.known q'p run' at'
  obtain rfl := Began.launched R.run began begins qp' at₀ node q'p
  obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
  obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
  have later : q < q' := begun_later R.run begins qp' .self q'p (running_allocated run')
  obtain ⟨ts, k₀, E⟩ := R.entry q'p run' at' he
  obtain ⟨us, k₁, E₁⟩ := R.entry qp begins.running at₀ he
  obtain ⟨ts', is, each⟩ := R.paths.own gn gf gb i _ _ en.root _ at₀.fn at₀.body reached' (row_cover he) rfl E.whole
  obtain rfl : ts = ts' := congrArg RPlace.steps (Loc.path.inj is)
  obtain ⟨us', res', shapes⟩ := each k reached₀
  obtain rfl : us = us' := congrArg RPlace.steps (Loc.path.inj (Option.some.inj (E₁.whole.symm.trans res')))
  obtain rfl : k₀ = k₁ := by
    have a := congrArg List.length (shapes : ts.map StepR.shape = us.map StepR.shape)
    rw [List.length_map, List.length_map, E.length, E₁.length] at a
    omega
  have vals := (R.positions q' q'p s' st' fr gn i gf gb run' at').2.1 (ms q) s₁ st₁ g (ms (q + 1)) k _ _ en.root ts us
    begins (R.run.reaches later q'p) at₀ node (row_cover he) E.whole E₁.whole
  obtain ⟨u, hu, _⟩ := entry_root E cov
  have own := R.refs.launched begins qp' at₀ node hu
  have there : rootSel (rootStore (ms q).store (ms (q + 1)).store g.act ⟨.refParam en.root, en.steps⟩) g.act
      (.refParam en.root) = some u := (referent_congr root_store_entry).trans own
  have roots : u.RootsIn fun R' => (ms (q + 1)).store.root? R' =
      (rootStore (ms q).store (ms (q + 1)).store g.act ⟨.refParam en.root, en.steps⟩).root? R' :=
    roots_imp (R.refs.referents (q + 1) q fr.act en.root u qp' qp begins.begun hu) fun R' no =>
      (root_store_other (entry_holds own no)).symm
  have cover := covers_alike_at (vg := r.val (ms q) g) (tg := r.targets (ms q) g) (R.paths.cells _ _ _ _) hu there roots
    shapes vals E.plain E.cuts E₁.cuts cov
  exact ⟨en, he, wr, cover⟩

/-- An entry of the row covers the access as the run of members began one: so
does the same entry for the frame that began it. -/
theorem Reading.rise_member (F : Reading prog c r env ms p t n s x a) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g₀ g : Frame P} (begins₀ : BeginsAt c env (ms j) s₀ st₀ g₀ (ms (j + 1)) g.act) (lt₀ : j < p)
    (from_ : BegunFrom c env ms p g.act x) (passed : PassedTo c env r ms p g.act t a.place) {q : Nat} {s₁ : StrandId}
    {st₁ : Strand P} {next : ActId} (begins : BeginsAt c env (ms q) s₁ st₁ g (ms (q + 1)) next) (ltq : q < t)
    {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = none)
    (h : RowCovers c env prog r ms t next (ms (q + 1)).store a.writes a.place) :
    Claim prog c r env ms t n j g.act a.writes a.place := by
  obtain ⟨en, he, wr, cover⟩ := F.all.member_entry F.lt begins ltq at₀ node h
  exact F.settled begins₀ lt₀ from_ passed (t₁ := q + 1) (n₁ := 0) (by omega) (Nat.le_succ q) (.inl ⟨rfl, rfl⟩)
    begins.running at₀ he wr true cover

end CallProof
end Kernel

namespace Kernel.CallProof

variable {T Ty K C P : Type}

variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {r : Realization T P}
  {ms : Nat → Machine P} {p e : Nat}

/-- No frame begun by a nonwaiting function has an open state. -/
theorem DoesNotWait.unopened {c : C} {env : Env} {A : ActId} (calm : DoesNotWait prog r c env ms p A)
    (M : RowPremises prog c r env ms p) (opens : OpensOnlyWhereWaiting prog r)
    (le : e ≤ p) (o : ObjId) : ¬ OpenedUnder c env r ms p A e o := by
  rintro ⟨t, y, h, fn, i, _, he, hy, hh, from_, site, _, a, ha, _⟩
  have lt := Nat.le_trans he le
  obtain ⟨gn, at_, began⟩ := (M.laid.frames_known M.paths.selfTail M.run t lt y hy).1 h hh
  obtain ⟨rfl, f, b, hf, hb, hi⟩ := M.laid.at_site at_ site
  have no := calm_below M.laid M.paths.selfTail M.run from_ calm lt began hf
  rw [opens _ _ _ _ a hf hb hi (List.contains_iff_mem.mpr ha)] at no
  cases no

end Kernel.CallProof
