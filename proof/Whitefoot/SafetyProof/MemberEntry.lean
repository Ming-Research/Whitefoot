module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.ConcurrencyProof.MemberPrefixInduction
public import Whitefoot.ConcurrencyProof.MemberTransfer
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.ReplayControl

/-! # A local induction from a taken launch (#2326)

There are two orders here. To obtain the parent's facts look strictly
backwards in the actual execution. From a birth run forwards on one strand,
with the other strands still in the machine. The second induction includes
the launch itself and never asks that an earlier member return.
-/

@[expose] public section


namespace Kernel.MemberEntry

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {m start : Machine P}
  {y : StrandId} {k : MemberKey}

/-- The machine at birth is already outside the sequential induction. -/
theorem taken (birth : MemberStart c env m y k start) : ¬ NoneTaken start := by
  obtain ⟨_, _, _, _, _, _, mem, yes⟩ := birth
  intro none
  exact Bool.noConfusion (yes.symm.trans (none.2 (y, k) mem))

/-- Unlike the sequential history induction, this includes taken sites.
The step case must itself establish any new race-freedom fact it needs. -/
theorem prefixes (K : Machine P → Prop)
    (prove : ∀ u, Reaches c env (Machine.start c) u →
      PrefixInduction.Before c env K u → K u)
    (reach : Reaches c env (Machine.start c) m) : K m := by
  suffices ∀ n (z : Machine P), Reaches c env (Machine.start c) z → z.taken < n → K z from
    this _ m reach (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro z hz bound
    apply prove z hz
    intro u v src hu step rest
    have lt := StrandSteps.taken_lt hu step
    have le := StrandSteps.taken_le (hu.tail step) rest
    exact ih u hu (by omega)

/-- A machine may have several histories. Keep the numbered witnesses
for all of them beside the facts that depend on the machine alone. -/
def Completed (c : C) (env : Env) (K : Machine P → Prop)
    (X : (Nat → Machine P) → Nat → Prop) (u : Machine P) : Prop :=
  K u ∧ ∀ ms n, RunTo c env ms n → ms n = u → X ms n

/-- Compute the local result before completing the destination. Only
strict predecessors supply complete facts, even on a different final
edge or after the first taken site. -/
theorem localBeforeCompletion (K L : Machine P → Prop) (X : (Nat → Machine P) → Nat → Prop)
    (localStep : ∀ u, Reaches c env (Machine.start c) u →
      PrefixInduction.Before c env (Completed c env K X) u → L u)
    (complete : ∀ u, Reaches c env (Machine.start c) u →
      PrefixInduction.Before c env (Completed c env K X) u → L u → Completed c env K X u)
    (reach : Reaches c env (Machine.start c) m) : L m := by
  apply localStep m reach
  intro u _ _ hu _ _
  exact prefixes (Completed c env K X)
    (fun v hv past => complete v hv past (localStep v hv past)) hu

/-- Pin a local predicate to the *same* launch. At a nested launch K must
already give the starter's current frame and its inherited permissions,
their denotations at each saved launch, and the actual store and resource
invariant. The missing source implication is the transfer from those
facts through the launch row to I, including the child's argument bindings
and any new copies. An in-order arrival after the preceding sibling does
not supply it. -/
theorem enter {K : Machine P → Prop} {I : Machine P → Prop}
    (past : PrefixInduction.Before c env K m)
    (birth : MemberStart c env m y k start)
    (launch : ∀ u s, Reaches c env (Machine.start c) u → K u →
      stepBy c env u s = some start → (y, k) ∉ u.members → (y, k) ∈ start.members →
      k.taken = true → u.taken < m.taken → I start) : I start := by
  obtain ⟨u, s, hu, step, rest, fresh, mem, yes⟩ := birth
  have h : stepAt c env u (.strand s) = some start := step
  have lt := StrandSteps.taken_lt hu h
  have le := StrandSteps.taken_le (hu.tail h) rest
  exact launch u s hu (past u start (.strand s) hu h rest) step fresh mem yes (Nat.lt_of_lt_of_le lt le)

/-- The part of local entry that follows from the machine alone. -/
structure Entry (n : Machine P) (y : StrandId) (k : MemberKey) : Prop where
  listed : (y, k) ∈ n.members
  chosen : k.taken = true
  ready : ∃ st f, n.strand? y = some st ∧ st.member = true ∧ st.completed = false ∧
    st.mode = .run ∧ st.pending = [] ∧ st.holding = [] ∧
    st.frames = [f] ∧ f.origin = y ∧ f.act.1 = y

theorem entry (birth : MemberStart c env m y k start) : Entry start y k := by
  obtain ⟨u, s, hu, step, _, fresh, mem, yes⟩ := birth
  have h : stepAt c env u (.strand s) = some start := step
  obtain ⟨st, lookup, member, idle, f, frames, origin, act⟩ :=
    Birth.bornFrame hu h mem fresh yes
  obtain ⟨t, look, done, _, run, free⟩ := Birth.bornFree hu h mem fresh yes
  have eq := Option.some.inj (look.symm.trans lookup)
  subst t
  exact ⟨mem, yes, st, f, lookup, member, done, run, idle, free, frames, origin, act⟩

/-- At zero steps there is no queue to justify. Liveness after the
launch is still needed even if the new frame owns no handles. -/
theorem entryResources (e : Entry start y k) (live : StoredHandlesLive start) :
    ∃ st, start.strand? y = some st ∧ MemberResources start st := by
  obtain ⟨st, _, lookup, _, _, _, idle, _⟩ := e.ready
  exact ⟨st, lookup, live, by rw [idle]; trivial⟩

/-- The recursive call consumes one constructor of the finite solo path.
An inner site here executes in order, unlike a new actual child birth. -/
theorem along {I : Machine P → Prop} {n : Machine P}
    (path : StepsAlone c env.solo y (fun _ => True) start n)
    (advance : ∀ u v, I u → stepBy c env.solo u y = some v → I v)
    (initial : I start) : I n := by
  induction path with
  | refl => exact initial
  | step u v _ _ step _ ih => exact ih (advance u v initial step)

/-- What must be read at the current state, even if there is no next
successful row. The trace clause also checks the inherited prefix. -/
structure At (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (y : StrandId) (n : Machine P) : Prop where
  defined : ∀ why, stepStrand c env.solo n y ≠ .stop (.stuck why)
  row : SoloRow c env n y
  names : CopyNamesApart c n y
  cover : ∀ (i : Nat) (e : Event) (a : Access), n.trace[i]? = some e → y <+: e.origin →
    e.kind = .access a → n.objectReleaseAt i = false → EnclosingCover V den n y a

/-- The exact first definedness obligation. A successful execRow premise
would miss failure before the first access. This also includes failure
of the control after the row. -/
theorem first (e : Entry start y k) (env : Env) (c : C) (running : start.ended = none) :
    (∀ why, stepStrand c env.solo start y ≠ .stop (.stuck why)) ↔
    ∀ st, start.strand? y = some st →
      ∀ why, rowStep c env.solo start { st with steps := st.steps + 1 } ≠ .stop (.stuck why) := by
  obtain ⟨st, _, lookup, _, done, run, idle, _⟩ := e.ready
  have next : stepStrand c env.solo start y =
      rowStep c env.solo start { st with steps := st.steps + 1 } := by
    simp [stepStrand, running, lookup, done, ReplayControl.soloRoom, idle, run]
  rw [next]
  constructor
  · intro h t eq
    have same := Option.some.inj (eq.symm.trans lookup)
    subst t
    exact h
  · intro h
    exact h st lookup

/-- The semantic part of a launch, separated from its machine frame.
For source code V and den are viewsAt and denotesAt of the prefix under
consideration. The source proof must use Reader.Accepts and the entry,
host, supplied code and permitted choices of Reader.TrustedBase. It must
transport only facts valid under every enclosing PAR-1 permission.

K describes the actual predecessor, including the starter's active
frames, the store its references select, inherited view readings and
object counts. No answer at the destination is a field of K required by
this theorem. The missing implication is 'transfer' for such a K.
Without it even the first row above need not be defined. -/
theorem fromPast (K : Machine P → Prop) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (past : PrefixInduction.Before c env (fun u => ¬ Race u.trace ∧ K u) m)
    (birth : MemberStart c env m y k start)
    (transfer : ∀ u s, Reaches c env (Machine.start c) u → ¬ Race u.trace → K u →
      stepBy c env u s = some start → (y, k) ∉ u.members → Entry start y k →
      u.taken < m.taken →
      StoredHandlesLive start ∧ HandlesCountedIn start ∧
      (J.obligations ((V k.origin k.site).member k.index) = .proved → At c env V den y start)) :
    (∃ st, start.strand? y = some st ∧ MemberResources start st) ∧
    StoredHandlesLive start ∧ HandlesCountedIn start ∧
    (J.obligations ((V k.origin k.site).member k.index) = .proved → At c env V den y start) := by
  have e := entry birth
  apply enter past birth
  intro u s reach known step fresh _ _ lt
  have h := transfer u s reach known.1 known.2 step fresh e lt
  exact ⟨entryResources e h.1, h⟩

/-- Keep the obligation guard off handle accounting. Actual resources
belong to the outer induction, not to a run with the other strands idle. -/
theorem assemble (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (I : StrandId → MemberKey → Machine P → Machine P → Prop)
    (initial : ∀ y k b, MemberStart c env m y k b → I y k b b)
    (advance : ∀ y k b u v, I y k b u → stepBy c env.solo u y = some v → I y k b v)
    (read : ∀ y k b n, I y k b n →
      J.obligations ((V k.origin k.site).member k.index) = .proved →
        At c env V den y n ∧ SoloLayers c env V den b m n y)
    (count : ∀ y k b n, I y k b n → StoredHandlesLive n ∧ HandlesCountedIn n) :
    ObligationsSound c J V den env m ∧
    ∀ y k b, MemberStart c env m y k b →
      ∀ n, StepsAlone c env.solo y (fun _ => True) b n → StoredHandlesLive n ∧ HandlesCountedIn n := by
  constructor
  · intro y k b birth ok n path
    have h := read y k b n (along path (advance y k b) (initial y k b birth)) ok
    exact ⟨h.1.defined, h.1.row, h.1.names, h.1.cover, h.2⟩
  · intro y k b birth n path
    exact count y k b n (along path (advance y k b) (initial y k b birth))

/-- Once the two fields above and the remaining MemberFacts fields are
available, ordinary transfers are proved. A join still has to relate
returned copies and writeback to the starter's solo continuation. This
does not establish definedness of nonmembers or exclude a first racing
step. Those require the incoming prefix's facts and separate step proofs. -/
theorem actual (join : MemberJoinTransfers) : TakenMemberStepsDefined :=
  takenMemberStepsDefined_of_transfers memberStepTransfers join

end Kernel.MemberEntry
