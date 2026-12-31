module

public import Whitefoot.ConcurrencyProof.ReplayKeep
public import Whitefoot.ConcurrencyProof.ReplayEffects

/-! # One control on the child's stack and on the starter's (#1615)

After the child's row and the starter's beside it (`ReplayRows.rowPair`) both
strands carry out the same control. `control` keeps the storage relation
through every control that does not wait, other than a return: each place the
control names is reached on the starter's stack at the place the child's
stands for, and each activation or object it makes is new to both sides.
`returned` does so for a return to a caller within the child, and
`lastReturned` for the child's last return, which the starter takes as a
return to its suffix.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay.
-/

@[expose] public section


namespace Kernel
namespace ReplayTurn

open ReplayEdits ReplayRows ReplayKeep

variable {C P : Type} [Code C P] {c : C} {outer : Env} {b : MemberSite P} {z : StrandId} {v q : Machine P} {current : Strand P}
  {u w m n m' n' m₂ n₂ : Machine P}

/-! ## Lives and traces -/

theorem life_same (h : n.objects = m.objects) : OtherStep.Life m n := by
  intro k
  have e : n.obj? k = m.obj? k := by
    unfold Machine.obj?
    rw [h]
  rw [e]
  exact ReplayCleanup.progressSame _

theorem writes_objects {s : StrandId} {hs : List ObjId} :
    ∀ (pairs : List (Place × Held)) {m n : Machine P}, writePairs m s hs pairs = .ok n →
      n.objects = m.objects
  | [], m, n, ok => by
    simp only [writePairs] at ok
    cases ok
    rfl
  | (p, h) :: rest, m, n, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i m₁ h₁
      obtain ⟨_, store, _, rfl⟩ := lifecycle_parts h₁
      exact (writes_objects rest ok).trans (ReplayEffects.emit_objects _ _ _)
    · cases ok

theorem prefix_size {a d : Machine P} (h : a.trace.toList <+: d.trace.toList) :
    a.trace.size ≤ d.trace.size := by
  have l := h.length_le
  simpa using l

theorem viewGrow (V : ReplayKeep.View b (b.Uses c outer) z v current u) (h : u.trace.toList <+: m.trace.toList) :
    ReplayKeep.View b (b.Uses c outer) z v current m :=
  ⟨V.layout, Nat.le_trans V.after (prefix_size h), V.seen⟩

/-- `ReplayStorage` reads a machine's store, trace, objects and walks. -/
theorem storage_same (S : ReplayStorage c outer b z v q current m n) (record : m.record = true)
    (le : b.start.trace.size ≤ m.trace.size) (recordM : m'.record = m.record)
    (trace : m'.trace = m.trace) (storeM : m'.store = m.store) (storeN : n'.store = n.store)
    (objM : m'.objects = m.objects) (objN : n'.objects = n.objects)
    (walkM : m'.walks = m.walks) (walkN : n'.walks = n.walks) : ReplayStorage c outer b z v q current m' n' :=
  ((Stage.start S record).same recordM trace storeM storeN objM objN walkM walkN).close le
    (life_same objM) (life_same objN)

/-! ## Events and records beside the stores -/

theorem noteSet (S : Stage c outer b z v q current u w m n) {s s₂ : StrandId} {ks ks₂ : List EvKind}
    (silent : ∀ k ∈ ks, ChildEvents.NonAcc k) (x x₂ : Strand P) :
    Stage c outer b z v q current u w ((m.emit s ks).setStrand x) ((n.emit s₂ ks₂).setStrand x₂) :=
  (S.note s s₂ (ks₂ := ks₂) silent).same rfl rfl rfl rfl rfl rfl rfl rfl

theorem noteSite (S : Stage c outer b z v q current u w m n) {s s₂ o o₂ : StrandId} {ks ks₂ : List EvKind}
    (silent : ∀ k ∈ ks, ChildEvents.NonAcc k) {site site₂ : Nat} {pt pt₂ : P} (x x₂ : Strand P) :
    Stage c outer b z v q current u w (((m.emit s ks).noteLaunch o site pt).setStrand x)
      (((n.emit s₂ ks₂).noteLaunch o₂ site₂ pt₂).setStrand x₂) :=
  (S.note s s₂ (ks₂ := ks₂) silent).same rfl rfl rfl rfl rfl rfl rfl rfl

theorem noteCount (S : Stage c outer b z v q current u w m n) {s s₂ o o₂ : StrandId} {ks ks₂ : List EvKind}
    (silent : ∀ k ∈ ks, ChildEvents.NonAcc k) (a a₂ : Counts) (x x₂ : Strand P) :
    Stage c outer b z v q current u w (((m.emit s ks).setCounts o a).setStrand x)
      (((n.emit s₂ ks₂).setCounts o₂ a₂).setStrand x₂) :=
  (S.note s s₂ (ks₂ := ks₂) silent).same rfl rfl rfl rfl rfl rfl rfl rfl

theorem counted (S : Stage c outer b z v q current u w m n) (o o₂ : StrandId) (a a₂ : Counts) :
    Stage c outer b z v q current u w (m.setCounts o a) (n.setCounts o₂ a₂) :=
  S.same rfl rfl rfl rfl rfl rfl rfl rfl

theorem countSet (S : Stage c outer b z v q current u w m n) {o o₂ : StrandId} (a a₂ : Counts)
    (x x₂ : Strand P) :
    Stage c outer b z v q current u w ((m.setCounts o a).setStrand x) ((n.setCounts o₂ a₂).setStrand x₂) :=
  S.same rfl rfl rfl rfl rfl rfl rfl rfl

theorem recordSet (S : Stage c outer b z v q current u w m n) (x x₂ : Strand P) :
    Stage c outer b z v q current u w (m.setStrand x) (n.setStrand x₂) :=
  S.same rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## New activations -/

theorem none_of_absent (inv : FrameStep.Inv m) {act : ActId} (absent : act ∉ m.store.acts)
    (name : String) : m.store.root? (.binding act name) = none := by
  cases h : m.store.root? (.binding act name) with
  | none => rfl
  | some _ => exact absurd (inv.bound act name (by rw [h]; rfl)) absent

/-- The same members begun in order on both sides, each a new activation of a
new origin of the child's subtree. -/
theorem inOrderStage {s : StrandId} {o : StrandId} (site : Nat)
    (young : ∀ act, ¬ FrameStep.Allocated u act → z <+: act.1 → Young b (b.Uses c outer) z act) (below : z <+: o)
    (originU : u.originOf z = o) (originW : w.originOf s = o) (foundU : ∃ x, u.strand? z = some x)
    (foundW : ∃ x, w.strand? s = some x) :
    ∀ (entries : List (P × List (String × Held))) (m n : Machine P) (i : Nat),
      Stage c outer b z v q current u w m n → FrameStep.Rel z u m → FrameStep.Rel s w n →
      n.counts o = m.counts o →
      Stage c outer b z v q current u w (inOrderMembers m o site i entries).1 (inOrderMembers n o site i entries).1
  | [], _, _, _, S, _, _, _ => S
  | (entry, args) :: rest, m, n, i, S, relU, relW, same => by
    rw [inOrderMembers_cons, inOrderMembers_cons]
    refine inOrderStage site young below originU originW foundU foundW rest (inOrderNext m o site i args)
      (inOrderNext n o site i args) (i + 1) ?_ (relU.inOrderStep originU foundU site i args)
      (relW.inOrderStep originW foundW site i args) ?_
    · refine S.begin (act := (o ++ [(m.counts o).started], 0)) (args := args)
        (young _ (relU.allocChild o) (below.trans (List.prefix_append _ _)))
        (none_of_absent relU.now ((FrameStep.Rel.refl (s := z) relU.now).freshChild o))
        (none_of_absent relW.now ?_) rfl rfl rfl ?_ rfl rfl rfl rfl
      · rw [← same]
        exact (FrameStep.Rel.refl (s := s) relW.now).freshChild o
      · show bindArgs n.store (o ++ [(n.counts o).started], 0) args = _
        rw [same]
    · simp only [inOrderNext, StepWalk.counts_setCounts, same]

/-! ## The places a control writes -/

/-- The starter's writes at the places the child's stand for. -/
theorem zipMap {α : Type} {σ : Place → Place} {a d : Place → Place} :
    ∀ (ps : List Place) (vs : List α), (∀ p ∈ ps, σ (a p) = d p) →
      (ps.map d).zip vs = ((ps.map a).zip vs).map fun x => (σ x.1, x.2)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, x :: vs, h => by
    have rest := zipMap ps vs fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.zip_cons_cons]
    rw [rest, h p List.mem_cons_self]

/-- What the two strands' controls rest on: a stage after their rows, the
running frame's origin on both sides, and the two reaches. -/
structure Turn (c : C) (outer : Env) (b : MemberSite P) (z : StrandId) (v q : Machine P) (current : Strand P)
    (u w m n : Machine P) (t s : Strand P) (f : Frame P) (ctl : Control P) : Prop where
  stage : Stage c outer b z v q current u w m n
  view : ReplayKeep.View b (b.Uses c outer) z v current u
  relU : FrameStep.Rel z u m
  relW : FrameStep.Rel b.starter.id w n
  originU : u.originOf z = f.origin
  originW : w.originOf b.starter.id = f.origin
  foundU : ∃ x, u.strand? z = some x
  foundW : ∃ x, w.strand? b.starter.id = some x
  counts : n.counts f.origin = m.counts f.origin
  below : z <+: f.origin
  young : ∀ act, ¬ FrameStep.Allocated u act → z <+: act.1 → Young b (b.Uses c outer) z act
  out : ((f.origin, (m.counts f.origin).creations) : ObjId) ∉ current.reach.holding
  sub : ∀ o ∈ t.writes, o ∈ current.reach.holding
  places : ∀ p ∈ ctl.places, b.onStack z (t.reached p) = s.reached p

variable {t s : Strand P} {f : Frame P} {ctl : Control P}

/-- A new activation of the running origin, begun on both sides. -/
theorem Turn.called (T : Turn c outer b z v q current u w m n t s f ctl) (args : List (String × Held)) :
    Stage c outer b z v q current u w
      { m with store := bindArgs m.store (f.origin, (m.counts f.origin).acts) args }
      { n with store := bindArgs n.store (f.origin, (m.counts f.origin).acts) args } := by
  refine T.stage.begin (act := (f.origin, (m.counts f.origin).acts)) (args := args)
    (T.young _ (T.relU.allocCall f.origin) T.below)
    (none_of_absent T.relU.now ((FrameStep.Rel.refl (s := z) T.relU.now).freshCall f.origin))
    (none_of_absent T.relW.now ?_) rfl rfl rfl rfl rfl rfl rfl rfl
  rw [← T.counts]
  exact (FrameStep.Rel.refl (s := b.starter.id) T.relW.now).freshCall f.origin

/-- A control that does not wait, other than a return, keeps the relation. -/
theorem control {env : Env} {fs fs₂ : List (Frame P)} {accs accs₂ : List Access}
    {eff eff₂ e e₂ : List Effect} (T : Turn c outer b z v q current u w m n t s f ctl)
    (order : ∀ o i, env.overlap o i = false) (now : ctl.waits = false)
    (notEnd : ∀ k, ctl ≠ .atomicEnd k) (notRet : ∀ r, ctl ≠ .ret r)
    (stepU : applyControl env m t f fs ctl accs eff = .next m₂ e)
    (stepW : applyControl env n s f fs₂ ctl accs₂ eff₂ = .next n₂ e₂)
    (later : m₂.trace.toList <+: v.trace.toList) : Stage c outer b z v q current u w m₂ n₂ := by
  have S := T.stage
  cases ctl
  case ret r => exact absurd rfl (notRet r)
  case atomicEnd k => exact absurd rfl (notEnd k)
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case goto k =>
    simp only [applyControl] at stepU stepW
    cases stepU
    cases stepW
    exact recordSet S _ _
  case call entry args dests resume =>
    simp only [applyControl] at stepU stepW
    rw [T.counts] at stepW
    cases stepU
    cases stepW
    exact noteCount (T.called args) (ChildEvents.bindEvents_nonAcc _ _) _ _ _ _
  case tail entry args rel =>
    simp only [applyControl] at stepU stepW
    rw [T.counts] at stepW
    split at stepU
    · cases stepU
    split at stepU
    · cases stepU
    split at stepW
    · cases stepW
    split at stepW
    · cases stepW
    cases stepU
    cases stepW
    exact noteCount (T.called args) (ChildEvents.bindEvents_nonAcc _ _) _ _ _ _
  case overlap members cells next =>
    simp only [applyControl] at stepU stepW
    rw [T.counts] at stepW
    split at stepU
    · rename_i yes
      rw [order] at yes
      cases yes
    split at stepW
    · rename_i yes
      rw [order] at yes
      cases yes
    cases stepU
    cases stepW
    refine noteSite (inOrderStage (s := b.starter.id) _ T.young T.below T.originU T.originW T.foundU T.foundW
      members _ _ 0
      (counted S f.origin f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 })
      (T.relU.setCounts T.originU { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }
        (Nat.le_refl _) (Nat.le_refl _))
      (T.relW.setCounts T.originW { m.counts f.origin with sites := (m.counts f.origin).sites + 1 } ?_ ?_)
      ?_) ?_ _ _
    · rw [T.counts]
      exact Nat.le_refl _
    · rw [T.counts]
      exact Nat.le_refl _
    · rw [StepWalk.counts_setCounts, StepWalk.counts_setCounts]
    · intro k hk
      obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
      exact ChildEvents.bindEvents_nonAcc _ _ k hk'
  case create kind walk value dest next =>
    simp only [applyControl] at stepU stepW
    rw [T.counts] at stepW
    split at stepU
    case h_2 => cases stepU
    rename_i mc made
    split at stepW
    case h_2 => cases stepW
    rename_i nc made'
    cases stepU
    cases stepW
    rw [← T.places dest (by simp [Control.places])] at made'
    exact countSet (S.create T.view T.below T.out T.sub made made' later) _ _ _ _
  case share o dest next =>
    simp only [applyControl] at stepU stepW
    split at stepU
    case h_2 => cases stepU
    rename_i mc made
    split at stepW
    case h_2 => cases stepW
    rename_i nc made'
    cases stepU
    cases stepW
    rw [← T.places dest (by simp [Control.places])] at made'
    exact recordSet (S.share T.view T.sub made made' later) _ _
  case scopeExit ends rel next =>
    simp only [applyControl] at stepU stepW
    split at stepU
    case isFalse => cases stepU
    split at stepW
    case isFalse => cases stepW
    cases stepU
    cases stepW
    cases he : (ends.map (Root.binding f.act)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine noteSet S ?_ _ _
      intro k hk x eq
      obtain rfl := List.mem_singleton.mp hk
      cases eq
    · simp only [↓reduceIte]
      exact recordSet S _ _
  case host fn args waits dest writes next =>
    cases waits
    case true => simp [Control.waits] at now
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at stepU stepW
    rw [T.counts] at stepW
    split at stepU
    · cases stepU
    rename_i mp pairs
    split at stepU
    case h_2 => cases stepU
    rename_i mq write
    split at stepW
    · cases stepW
    rename_i np pairs'
    split at stepW
    case h_2 => cases stepW
    rename_i nq write'
    cases stepU
    cases stepW
    rw [← T.places dest (by simp [Control.places])] at write'
    rw [zipMap (σ := b.onStack z) (a := t.reached) (d := s.reached) writes _
      (fun p hp => T.places p (by simp [Control.places, hp]))] at pairs'
    have S₁ := (counted S f.origin f.origin
      { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }
      { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 })
    have S₂ := Stage.writes T.view T.sub _ (S₁.note _ _ ?_) pairs pairs'
      ((lifecycle_extends write).trans later)
    · exact recordSet (S₂.write T.view T.sub write write' later) _ _
    · intro k hk x eq
      obtain rfl := List.mem_singleton.mp hk
      cases eq
  case input dest next =>
    simp only [applyControl] at stepU stepW
    rw [T.counts] at stepW
    split at stepU
    case h_2 => cases stepU
    rename_i mq write
    split at stepW
    case h_2 => cases stepW
    rename_i nq write'
    cases stepU
    cases stepW
    rw [← T.places dest (by simp [Control.places])] at write'
    exact countSet (S.write T.view T.sub write write' later) _ _ _ _

/-! ## Returns -/

/-- A return to a caller: the activation ends, its results are written to the
running frame's destinations, and the caller runs. -/
theorem ret_parts {env : Env} {g : Frame P} {gs : List (Frame P)} {r : List Owned}
    {accs : List Access} {eff e : List Effect}
    (h : applyControl env m t f (g :: gs) (.ret r) accs eff = .next m₂ e) :
    ∃ x, writePairs ((m.emit t.id (activationEnd m f.act)).dropActivation f.act) t.id t.writes
        ((f.dests.map t.reached).zip (r.map Held.owned)) = .ok x ∧
      m₂ = x.setStrand { t with frames := g :: gs } := by
  cases hd : f.dests with
  | nil =>
    simp only [applyControl, hd, List.isEmpty_cons, List.isEmpty_nil, Bool.and_false, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨_, ‹writePairs _ _ _ _ = .ok _›, rfl⟩)
  | cons d ds =>
    simp only [applyControl, hd, List.isEmpty_cons, Bool.and_false, Bool.not_false, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨_, ‹writePairs _ _ _ _ = .ok _›, rfl⟩)

/-- A member's last return: `Machine.lastReturn`, then its record. -/
theorem last_parts {env : Env} {r : List Owned} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m t f [] (.ret r) accs eff = .next m₂ e) (member : t.member = true)
    (named : t.id.isEmpty = false) : ∃ X : Strand P, m₂ = (m.lastReturn t.id f.act).setStrand X := by
  have joins : (t.member = true) = True := eq_true member
  simp only [applyControl, named, joins, List.isEmpty_nil, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl⟩)

/-- A machine with an activation ended and dropped. -/
def ended (m : Machine P) (s : StrandId) (act : ActId) : Machine P :=
  (m.emit s (activationEnd m act)).dropActivation act

theorem ended_trace (record : m.record = true) (s : StrandId) (act : ActId) :
    (ended m s act).trace.toList = m.trace.toList ++
      (activationEnd m act).map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event) :=
  ChildEvents.emit_trace m s _ record

theorem ended_store (m : Machine P) (s : StrandId) (act : ActId) :
    (ended m s act).store = m.store.dropActivation act := by
  show (m.emit s (activationEnd m act)).store.dropActivation act = _
  rw [FrameStep.emit_store]

theorem ended_objects (m : Machine P) (s : StrandId) (act : ActId) :
    (ended m s act).objects = m.objects := ReplayEffects.emit_objects m s _

theorem ended_walks (m : Machine P) (s : StrandId) (act : ActId) :
    (ended m s act).walks = m.walks := ReplayOwed.emit_walks m s _

theorem ended_obj (m : Machine P) (s : StrandId) (act : ActId) (k : ObjId) :
    (ended m s act).obj? k = m.obj? k := by
  unfold Machine.obj?
  rw [ended_objects]

theorem ended_walk (m : Machine P) (s : StrandId) (act : ActId) (k : ObjId) :
    (ended m s act).walk? k = m.walk? k := by
  unfold Machine.walk?
  rw [ended_walks]

theorem ended_record (record : m.record = true) (s : StrandId) (act : ActId) :
    (ended m s act).record = true := by
  show (m.emit s (activationEnd m act)).record = true
  rw [Machine.emit_record]
  exact record

/-- The same activation of the subtree ended on both sides. -/
theorem bothEnded (S : ReplayStorage c outer b z v q current m n) (record : m.record = true) {act : ActId}
    (s s₂ : StrandId) (copiesKept : (∃ x, b.Uses c outer x) → act ≠ (z, 0))
    (entry : act ≠ (z, 0) → act ∉ q.store.acts ∧ ∀ k, q.store.root? (.binding act k) = none)
    (targets : ∀ x, b.Uses c outer x → ∀ k, (b.starter.reached x.cell).root ≠ .binding act k) :
    ReplayStorage c outer b z v q current (ended m s act) (ended n s₂ act) := by
  refine ReplayEdits.bothDrop S copiesKept entry targets (ended_store _ _ _) (ended_store _ _ _)
    (ended_obj _ _ _) (ended_obj _ _ _) (ended_walk _ _ _) (ended_walk _ _ _) (ended_trace record s act)
    ?_ (ReplayCleanup.releaseAt_kept (life_same (ended_objects _ _ _)) (ended_trace record s act))
  intro ev hev x
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hev
  exact ChildEvents.activationEnd_nonAcc _ _ k hk x

/-- The child's first activation dropped on the starter's side alone, once
the child's run has reached its end. -/
theorem firstEnded (S : ReplayStorage c outer b z v q current m n) (s : StrandId)
    (finished : v.trace.size ≤ m.trace.size)
    (targets : ∀ x, b.Uses c outer x → ∀ k, (b.starter.reached x.cell).root ≠ .binding (z, 0) k) :
    ReplayStorage c outer b z v q current m (ended n s (z, 0)) := by
  have keep : ∀ r : Root, (∀ k, r ≠ .binding (z, 0) k) →
      (ended n s (z, 0)).store.root? r = n.store.root? r ∧
        (ended n s (z, 0)).store.rootExists r = n.store.rootExists r := by
    intro r ne
    rw [ended_store]
    exact ⟨FrameStep.root?_drop_other _ _ ne, rootExists_drop _ _ ne⟩
  have object : ∀ {r : Root} {o : ObjId}, r = .state o ∨ r = .frozen o ∨ r = .word o →
      ∀ k, r ≠ .binding (z, 0) k := by
    intro r o h k e
    subst e
    rcases h with h | h | h <;> cases h
  have own : ∀ {o : ObjId}, ((ended n s (z, 0)).obj? o).all Obj.live = true →
      (n.obj? o).all Obj.live = true := by
    intro o h
    rw [ended_obj] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨S.older.1, ?_⟩, ?_, ?_⟩
  · intro x hx
    have k := keep _ (targets x hx)
    exact projects_left k.1 k.2 (S.copies x hx)
  · intro i e x le found
    exact absurd (Array.getElem?_eq_some_iff.mp found).1 (by omega)
  · intro p names apart cmp foot
    have k := keep _ names
    exact agrees_right k.1 k.2 (S.untouched p names apart (compared_mono cmp fun _ => own) foot)
  · intro p names apart cmp i e x le found kind rel wr cov
    have k := keep _ names
    exact agrees_right k.1 k.2 (S.written p names apart
      (compared_mono cmp fun _ h => ⟨h.1, own h.2⟩) i e x le found kind rel wr cov)
  · intro o pre
    rw [ended_obj, ended_walk]
    exact S.fresh o pre
  · intro o x r h old out root stored
    rw [(keep r (object root)).1] at stored
    exact S.older.2 o x r h old out root stored
  · intro o old live
    rw [(keep (.word o) (object (.inr (.inr rfl)))).1]
    exact S.words o old (own live)
  · intro p ord names apart cmp over live
    have k := keep _ names
    exact (S.observed p ord names apart cmp over live).trans (observe_of_root k.1 k.2).symm

/-- A return within the child, on both stacks. -/
theorem returned {env : Env} {g g₂ : Frame P} {gs gs₂ : List (Frame P)} {r : List Owned}
    {accs accs₂ : List Access} {eff eff₂ e e₂ : List Effect}
    (S : ReplayStorage c outer b z v q current m n) (V : ReplayKeep.View b (b.Uses c outer) z v current m)
    (record : m.record = true)
    (copiesKept : (∃ x, b.Uses c outer x) → f.act ≠ (z, 0))
    (entry : f.act ≠ (z, 0) → f.act ∉ q.store.acts ∧ ∀ k, q.store.root? (.binding f.act k) = none)
    (targets : ∀ x, b.Uses c outer x → ∀ k, (b.starter.reached x.cell).root ≠ .binding f.act k)
    (sub : ∀ o ∈ t.writes, o ∈ current.reach.holding)
    (dests : ∀ p ∈ f.dests, b.onStack z (t.reached p) = s.reached p)
    (stepU : applyControl env m t f (g :: gs) (.ret r) accs eff = .next m₂ e)
    (stepW : applyControl env n s f (g₂ :: gs₂) (.ret r) accs₂ eff₂ = .next n₂ e₂)
    (later : m₂.trace.toList <+: v.trace.toList) :
    ReplayStorage c outer b z v q current (commit m₂ e) (commit n₂ e₂) := by
  obtain ⟨x, okM, rfl⟩ := ret_parts stepU
  obtain ⟨y, okN, rfl⟩ := ret_parts stepW
  rw [zipMap (σ := b.onStack z) (a := t.reached) (d := s.reached) f.dests _ dests] at okN
  have D := bothEnded S record t.id s.id copiesKept entry targets
  have V' : ReplayKeep.View b (b.Uses c outer) z v current (ended m t.id f.act) :=
    viewGrow V ⟨_, (ended_trace record t.id f.act).symm⟩
  have W := Stage.writes V' sub _ (Stage.start D (ended_record record _ _)) okM okN later
  have objM : x.objects = (ended m t.id f.act).objects := writes_objects _ okM
  have objN : y.objects = (ended n s.id f.act).objects := writes_objects _ okN
  refine Stage.close ?_ V'.after (life_same objM) (life_same objN)
  exact (recordSet W { t with frames := g :: gs } { s with frames := g₂ :: gs₂ }).same
    rfl rfl rfl rfl rfl rfl rfl rfl

/-- The child's last return beside the starter's return to its suffix. -/
theorem lastReturned {env : Env} {g₂ : Frame P} {gs₂ : List (Frame P)} {r : List Owned}
    {accs accs₂ : List Access} {eff eff₂ e e₂ : List Effect}
    (S : ReplayStorage c outer b z v q current m n) (V : ReplayKeep.View b (b.Uses c outer) z v current m)
    (record : m.record = true)
    (entry : f.act ≠ (z, 0) → f.act ∉ q.store.acts ∧ ∀ k, q.store.root? (.binding f.act k) = none)
    (targets : ∀ x, b.Uses c outer x → ∀ k, (b.starter.reached x.cell).root ≠ .binding f.act k)
    (dests : f.dests = []) (member : t.member = true) (id : t.id = z) (named : t.id.isEmpty = false)
    (stepU : applyControl env m t f [] (.ret r) accs eff = .next m₂ e)
    (stepW : applyControl env n s f (g₂ :: gs₂) (.ret r) accs₂ eff₂ = .next n₂ e₂)
    (finished : v.trace.size ≤ m₂.trace.size) :
    ReplayStorage c outer b z v q current (commit m₂ e) (commit n₂ e₂) := by
  obtain ⟨X, rfl⟩ := last_parts stepU member named
  obtain ⟨y, okN, rfl⟩ := ret_parts stepW
  rw [dests] at okN
  have same : y = ended n s.id f.act := by
    have h : Except.ok (ended n s.id f.act) = Except.ok y := okN
    exact (Except.ok.inj h).symm
  subst same
  rcases Machine.lastReturn_cases m t.id f.act with ⟨first, eq⟩ | ⟨ne, eq⟩
  · rw [eq] at finished ⊢
    rw [id] at first
    rw [first] at targets ⊢
    exact storage_same (firstEnded S s.id finished targets) record V.after rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [eq]
    rw [id] at ne
    have D := bothEnded S record t.id s.id (fun _ => ne) entry targets
    have V' : ReplayKeep.View b (b.Uses c outer) z v current (ended m t.id f.act) :=
      viewGrow V ⟨_, (ended_trace record t.id f.act).symm⟩
    exact storage_same D (ended_record record _ _) V'.after rfl rfl rfl rfl rfl rfl rfl rfl

end ReplayTurn
end Kernel
