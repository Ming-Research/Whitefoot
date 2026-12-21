import Whitefoot.ConcurrencyProof.ReplayControl
import Whitefoot.ConcurrencyProof.ReplayPlaces
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.Reachability

/-! # Cleanup owed by either execution of one child (#1614)

The shared statement is `MemberReplayCleanup` in `ConcurrencyLemmas.lean`.
Its three parts are `leading`, `alone` and `matched` below.

The starter's leading cleanup of objects older than the replay ends: each
of its steps either ends the life of an object that lived or releases the
root of one whose life has ended, so twice the number of live objects and
the number of releases it owes decrease together. The child's cleanup of an
older object needs no step of the starter, and every other step the child
owes has the step it stands for on the starter's stack beside it. An older
object's cleanup on one side alone changes only that object's root, which
the comparison of the two runs leaves out, and ends no handle of an object
born in the child's subtree: no older root holds one (`OlderRootsApart`),
and the starter's and the child's actual runs count every handle before and
after the release (`HandlesCountedIn`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayCleanup

variable {C P Q : Type}

/-- The starter's record at a position, beside the child's: it reaches what
the record it had on entry reaches. -/
theorem starterReach {s t current : Strand P} {rest : List (Frame P)}
    (hs : s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps })
    (holding : s.holding = current.holding) (readOnly : s.readOnly = current.readOnly) :
    s.reach = current.reach := by
  rw [hs, holding, readOnly]
  rfl

/-! ## Which steps a queue owes as cleanup -/

theorem cleanup_clean {m : Machine P} {o : ObjId} {ob : Obj} (hob : m.obj? o = some ob)
    (dead : ob.live = false) (zero : ob.handles = 0) :
    m.cleanupObject? ⟨ob.kind.root o, []⟩ = some o := by
  cases hk : ob.kind <;>
    simp [Machine.cleanupObject?, ObjKind.root, hob, dead, zero, hk]

theorem cleanup_live {m : Machine P} {p : Place} {o : ObjId}
    (root : p.root = .state o ∨ p.root = .frozen o ∨ p.root = .word o)
    (live : ∃ ob, m.obj? o = some ob ∧ ob.live = true) : m.cleanupObject? p = none := by
  obtain ⟨ob, hob, hl⟩ := live
  unfold Machine.cleanupObject?
  rcases root with h | h | h <;> simp [h, hob, hl]

theorem cleanup_binding {m : Machine P} {p : Place} {a : ActId} {name : String}
    (root : p.root = .binding a name) : m.cleanupObject? p = none := by
  unfold Machine.cleanupObject?
  simp [root]

/-- An object whose life has ended with no handle stays so across a step. -/
theorem clean_kept {m n : Machine P} (life : OtherStep.Life m n) {o : ObjId} {ob : Obj}
    (hob : m.obj? o = some ob) (dead : ob.live = false) (zero : ob.handles = 0) :
    ∃ ob', n.obj? o = some ob' ∧ ob'.live = false ∧ ob'.handles = 0 ∧ ob'.kind = ob.kind := by
  have g := life o
  rw [hob] at g
  cases hn : n.obj? o with
  | none =>
    rw [hn] at g
    exact False.elim g
  | some ob' =>
    rw [hn] at g
    exact ⟨ob', rfl, g.2.2.1 dead, g.2.1 zero, g.1⟩

/-- Across a step that keeps every object's progress, each step a strand
owes keeps whether it is cleanup of an older object, where the objects its
write holdings name live before and after: an owed release is the root of an
object whose life has ended with no handle, which stays so, or a place the
strand may consume, of a binding or of a held state, which is no cleanup. -/
theorem replayedKept {m n : Machine P} {t : Strand P} {z : StrandId}
    (owes : OtherStep.Owes m t) (life : OtherStep.Life m n)
    (liveM : ∀ o ∈ t.reach.holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true)
    (liveN : ∀ o ∈ t.reach.holding, ∃ ob, n.obj? o = some ob ∧ ob.live = true) :
    ∀ x ∈ t.pending, Pending.replayed z n x = Pending.replayed z m x := by
  intro x hx
  cases x with
  | endOfLife o r => rfl
  | drop a => rfl
  | release p w =>
    rcases (show OtherStep.Clean m p ∨ (t.completed = false ∧
        ({ kind := .consume, place := p } : Access).admitted t.writes = true) from owes _ hx) with
      ⟨o, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
    · obtain ⟨ob', hob', dead', zero', kind⟩ := clean_kept life hob dead zero
      have eqp : (⟨ob.kind.root o, []⟩ : Place) = ⟨ob'.kind.root o, []⟩ := by rw [kind]
      simp only [Pending.replayed]
      rw [cleanup_clean hob dead zero, eqp, cleanup_clean hob' dead' zero']
    · have none : ∀ x : Machine P, (∀ o ∈ t.reach.holding, ∃ ob, x.obj? o = some ob ∧ ob.live = true) →
          x.cleanupObject? p = none := by
        intro x live
        unfold Access.admitted at adm
        dsimp only at adm
        cases hr : p.root with
        | binding a name => exact cleanup_binding hr
        | state o =>
          simp only [hr] at adm
          exact cleanup_live (.inl hr) (live o (ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)))
        | constant x' => simp [hr] at adm
        | frozen o => simp [hr] at adm
        | word o => simp [hr] at adm
      simp only [Pending.replayed]
      rw [none n liveN, none m liveM]

/-- A strand that owes a step and is not stuck there takes it, alone with
all orders open: the step it owes, committed. -/
theorem owedExists [Code C P] {c : C} {env : Env} {x : Machine P} {s : StrandId} {st : Strand P}
    {p : Pending} {ps : List Pending} (live : x.ended = none) (look : x.strand? s = some st)
    (active : st.completed = false) (owes : st.pending = p :: ps)
    (defined : ∀ why, stepStrand c env.solo x s ≠ .stop (.stuck why)) :
    ∃ n e, pendingStep x { st with steps := st.steps + 1, pending := ps } p = .next n e ∧
      stepBy c env.solo x s = some (commit n e) := by
  have raw := stepStrand_pending (c := c) live look active (ReplayControl.soloRoom env x) owes
  cases hstep : pendingStep x { st with steps := st.steps + 1, pending := ps } p
  case next n e =>
    refine ⟨n, e, rfl, ?_⟩
    simp only [stepBy, raw, hstep, ReplayControl.soloTurn, ↓reduceIte]
  all_goals
    exfalso
    rw [hstep] at raw
    cases p <;> simp only [pendingStep] at hstep <;> (repeat' split at hstep) <;>
      first
        | (cases hstep; done)
        | (cases hstep; exact defined _ raw)

/-! ## Distinct strands and roots along a run alone -/

/-- A member's actual launch is reached by an execution, so its strands and
its store's roots are distinct there. -/
theorem birthSafe [Code C P] {c : C} {env : Env} {m start : Machine P} {y : StrandId} {k : MemberKey}
    (birth : MemberStart c env m y k start) : Reachability.Safe start ∧ FrameStep.Inv start := by
  obtain ⟨_, s, reached, step, _, _, _, _⟩ := birth
  have toStart : Reaches c env (Machine.start c) start :=
    Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
  exact ⟨Reachability.reached toStart, FrameStep.inv_reaches toStart (FrameStep.inv_start c)⟩

/-- Every step keeps strands and roots distinct, under any inputs. -/
theorem safeAlong [Code C P] {c : C} {env : Env} {s : StrandId} {a x : Machine P}
    (path : StepsAlone c env.solo s (fun _ => True) a x) (safe : Reachability.Safe a)
    (inv : FrameStep.Inv a) : Reachability.Safe x ∧ FrameStep.Inv x := by
  induction path with
  | refl => exact ⟨safe, inv⟩
  | step a b _ _ move _ ih =>
    exact ih ((Reachability.walk c env.solo s).step ⟨FrameStep.Rel.refl inv, safe⟩ move).2
      (FrameStep.stepAt_rel (src := .strand s) inv move).now

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- Each target of the site is a binding or the state of an object the
statement around the site holds: the launch writes each target under the
starter's write holdings (`MemberSite.Targets`). -/
theorem targetRoots
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ReplayEdits.TargetRoots b current.reach.holding := by
  intro cl mem
  have targets := (given.facts.sites b given.ready.wait.launch).1
  have hw : ({ kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect } : Access) ∈
      cl.reductionAccesses b.starter.reach := by
    unfold Cell.reductionAccesses
    cases cl.family <;> simp
  have d : Access.defined { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
      b.store b.starter.writes = true := by
    simpa [Access.writes] using ((targets.2 cl mem).2 _ hw).2.1
  have adm : Access.admitted { kind := .write, place := cl.cell.redirectBy b.starter.reach.redirect }
      b.starter.writes = true := by
    simp only [Access.defined, Bool.and_eq_true] at d
    exact d.2
  have reach : current.reach = b.starter.reach := given.input.running.2.2.2.2
  show (∃ a name, (cl.cell.redirectBy b.starter.reach.redirect).root = .binding a name) ∨
    ∃ o ∈ current.reach.holding, (cl.cell.redirectBy b.starter.reach.redirect).root = .state o
  unfold Access.admitted at adm
  dsimp only at adm
  generalize (cl.cell.redirectBy b.starter.reach.redirect).root = r at adm ⊢
  cases r with
  | binding a name => exact .inl ⟨a, name, rfl⟩
  | state o =>
    refine .inr ⟨o, ?_, rfl⟩
    rw [reach]
    exact ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)
  | constant x => simp at adm
  | frozen o => simp at adm
  | word o => simp at adm

/-- The objects the starter's statement holds live along its run from `q`. -/
theorem starterHeld (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w)
    {s : Strand P} (look : w.strand? b.starter.id = some s) (active : s.completed = false) :
    ∀ o ∈ s.reach.holding, ∃ ob, w.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have lookY : w.strand? y = some s := by
    rw [← given.paused.id]
    exact look
  exact held C P Q c env J V den T m given.facts given.ready.live y k start birth w
    (ReplayControl.starterPath given path) s lookY active

/-- The objects the child reaches through its starter's statement live along
its run from varied copies, whose objects are its actual run's. -/
theorem childHeld (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    {t : Strand P} (look : u.strand? z = some t) (active : t.completed = false) :
    ∀ o ∈ t.reach.holding, ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨key, birth, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal begun
  intro o ho
  obtain ⟨ob, hob, hl⟩ := held C P Q c env J V den T m given.facts given.ready.live z key b.start birth
    u₀ path₀ t (strand₀.trans look) active o ho
  refine ⟨ob, ?_, hl⟩
  unfold Machine.obj? at hob ⊢
  rw [← objects₀]
  exact hob

/-- (1) The starter's cleanup of older objects ahead of what it replays ends
after finitely many of its steps, each kept by the position. -/
theorem leading (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} {t : Strand P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) :
    ∃ w₁, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w₁ ∧
      ReplayAt c env b z varied v q current rest u w₁ ∧
      ∃ s₁, w₁.strand? b.starter.id = some s₁ ∧
        (s₁.pending.head?.all (Pending.replayed z w₁)) = true := by
  sorry

/-- (2) The child's cleanup of an older object, without the starter. -/
theorem alone (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t : Strand P} {x : Pending} {xs : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (hp : t.pending = x :: xs) (step : stepBy c env.solo u z = some u')
    (skip : Pending.replayed z u x = false) :
    ReplayStorage b z v q current u' w ∧
      ∃ t', u'.strand? z = some t' ∧
        t'.pending.filter (Pending.replayed z u') = xs.filter (Pending.replayed z u) := by
  sorry

/-- (3) Every other step the child owes, beside the step it stands for on
the starter's stack. -/
theorem matched (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t : Strand P} {x : Pending} {xs : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (hp : t.pending = x :: xs) (step : stepBy c env.solo u z = some u')
    (keep : Pending.replayed z u x = true) {s : Strand P} {ys : List Pending}
    (lookS : w.strand? b.starter.id = some s) (owes : s.pending = Pending.onStack b z x :: ys) :
    ∃ w', stepBy c env.solo w b.starter.id = some w' ∧ ReplayStorage b z v q current u' w' ∧
      ∃ t' s', u'.strand? z = some t' ∧ w'.strand? b.starter.id = some s' ∧
        s'.pending.filter (Pending.replayed z w') =
          (t'.pending.filter (Pending.replayed z u')).map (Pending.onStack b z) := by
  sorry

end

theorem memberReplayCleanup : MemberReplayCleanup := by
  intro held C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest given
    u w t path pos look active
  exact ⟨leading held given path pos look active, fun x xs u' hp step =>
    ⟨alone held given path pos look active hp step,
      fun keep s ys lookS owes => matched held given path pos look active hp step keep lookS owes⟩⟩

end ReplayCleanup
end Kernel
