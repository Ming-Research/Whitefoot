import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.MoreHandles
import Whitefoot.ConcurrencyProof.ReplayTurn

/-!
# Every end of life that is due is owed

A live object without a handle is one whose end of life some strand owes
(`OwedEnds.Owed`): the step that ends the last handle queues it, and no other
step takes it from the queue but the end of life itself.
`Reachability.Balance` bounds how often one is owed from above, this from
below. So the objects' records say which ends of life are owed, and two
machines whose objects agree owe the same ones (`Sound.owed` in
`CleanedMachines.lean`, `due_owed` in `CleanupThenStep.lean`).
-/

namespace Kernel
namespace OwedEnds

variable {C P : Type} {a m n k : Machine P} {s y : StrandId} {o i : ObjId}

/-- Object `o` is alive and has no handle. -/
def Due (m : Machine P) (o : ObjId) : Prop := ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ ob.handles = 0

/-- One of the strands `ts` owes the end of life of `o`. -/
def Owes (ts : List (Strand P)) (o : ObjId) : Prop := ∃ t ∈ ts, ∃ r, Pending.endOfLife o r ∈ t.pending

/-- Every end of life that is due is owed. -/
def Owed (m : Machine P) : Prop := ∀ o, Due m o → Owes m.strands o

/-! ## Operations that end no handle -/

/-- No further end of life is due at `n` than at `m`. -/
def Quiet (m n : Machine P) : Prop := ∀ o, Due n o → Due m o

theorem Quiet.refl (m : Machine P) : Quiet m m := fun _ h => h

theorem Quiet.trans (h : Quiet m n) (g : Quiet n k) : Quiet m k := fun o d => h o (g o d)

theorem Quiet.same (h : n.objects = m.objects) : Quiet m n := by
  intro o d
  unfold Due Machine.obj? at d ⊢
  rw [h] at d
  exact d

theorem quiet_emit (m : Machine P) (y : StrandId) (ks : List EvKind) : Quiet m (m.emit y ks) :=
  .same (ReplaySteps.emit_objects m y ks)

theorem quiet_stored (m : Machine P) (t : Store) (y : StrandId) (ks : List EvKind) :
    Quiet m (({ m with store := t } : Machine P).emit y ks) :=
  .same (ReplaySteps.emit_objects { m with store := t } y ks)

/-- An object's new record makes an end of life due only where one was. -/
theorem quiet_set {b v : Obj} (look : m.obj? o = some b)
    (keep : v.live = true → v.handles = 0 → b.live = true ∧ b.handles = 0) : Quiet m (m.setObj o v) := by
  intro i ⟨ob, found, live, zero⟩
  rw [Machine.obj?_setObj_map] at found
  obtain ⟨x, old, eq⟩ := Option.map_eq_some_iff.mp found
  by_cases e : i = o
  · subst e
    simp only [ite_true] at eq
    subst eq
    exact ⟨b, look, keep live zero⟩
  · simp only [e, ite_false] at eq
    subst eq
    exact ⟨x, old, live, zero⟩

theorem quiet_claims (xs : List Access) (m : Machine P) : Quiet m (m.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing m with
  | nil => exact .refl m
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine Quiet.trans ?_ (ih _)
    split
    · split
      · rename_i ob look
        exact quiet_set look fun live zero => ⟨live, zero⟩
      · exact .refl m
    · exact .refl m

theorem quiet_write {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    Quiet m n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    exact .same (ReplaySteps.emit_objects _ _ _)
  · cases ok

theorem quiet_create {hs : List ObjId} {kind : ObjKind} {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : create m y hs o kind w v p = .ok n) : Quiet m n := by
  unfold create at ok
  refine Quiet.trans ?_ ((quiet_emit _ _ _).trans (quiet_write ok))
  intro i ⟨ob, found, live, zero⟩
  simp only [Machine.obj?, List.find?_append] at found
  cases old : m.objects.find? (·.1 == i) with
  | some x =>
    refine ⟨ob, ?_, live, zero⟩
    simpa [Machine.obj?, old] using found
  | none =>
    exfalso
    by_cases e : o = i
    · simp only [old, Option.none_or, List.find?_cons, e, beq_self_eq_true, Option.map_some, Option.some.injEq]
        at found
      subst found
      cases zero
    · simp [old, e] at found

theorem quiet_more {b : Obj} (look : m.obj? o = some b) : Quiet m (m.setObj o { b with handles := b.handles + 1 }) :=
  quiet_set look fun _ zero => absurd zero (Nat.succ_ne_zero _)

theorem quiet_share {hs : List ObjId} {p : Place} (ok : share m y hs o p = .ok n) : Quiet m n := by
  unfold share at ok
  split at ok <;> try contradiction
  rename_i b look
  split at ok <;> try contradiction
  exact (quiet_more look).trans ((quiet_emit _ _ _).trans (quiet_write ok))

theorem quiet_begin (ok : beginStatement m y o = .ok n) : Quiet m n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  rename_i b look
  split at ok <;> try contradiction
  cases ok
  exact (quiet_more look).trans (quiet_emit _ _ _)

theorem quiet_reduce {r : StrandReach} {acts : List ActId} {j : Nat} {cl : Cell}
    (ok : reduceCell m y r acts j cl = .ok n) : Quiet m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact (quiet_emit _ _ _).trans (quiet_write ok)
    · cases ok
  · split at ok
    · exact (quiet_emit _ _ _).trans (quiet_write ok)
    · cases ok
      exact quiet_emit _ _ _

theorem quiet_reduces {r : StrandReach} {acts : List ActId} {j : Nat} {cs : List Cell}
    (ok : reduceCells m y r acts j cs = .ok n) : Quiet m n := by
  induction cs generalizing m j with
  | nil =>
    cases ok
    exact .refl _
  | cons cl cs ih =>
    rw [reduceCells] at ok
    split at ok
    · rename_i u hu
      exact (quiet_reduce hu).trans (ih ok)
    · cases ok

theorem quiet_results {r : StrandReach} {ids : List StrandId} (ok : joinResults m y r ids = .ok n) :
    Quiet m n := by
  induction ids generalizing m with
  | nil =>
    cases ok
    exact .refl _
  | cons id ids ih =>
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih ok
      | (rename_i _ hw; exact (quiet_write hw).trans (ih ok))

theorem start_objects (y z : StrandId) (site : Nat) (cs : List Cell) (r : StrandReach) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (j : Nat),
      (startMembers m y z site cs r j es).1.objects = m.objects
  | [], _, _ => rfl
  | (entry, args) :: es, m, j => by
    rw [startMembers_cons, start_objects y z site cs r es]
    simp only [startNext, ReplaySteps.emit_objects]
    rfl

theorem inOrder_objects (z : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (j : Nat),
      (inOrderMembers m z site j es).1.objects = m.objects
  | [], _, _ => rfl
  | (entry, args) :: es, m, j => by
    rw [inOrderMembers_cons]
    exact inOrder_objects z site es _ (j + 1)

/-! ## Operations that end handles -/

/-- An end of life due at `n` was due at `m` or is among `ps`. -/
def Queued (m n : Machine P) (ps : List Pending) : Prop :=
  ∀ o, Due n o → Due m o ∨ ∃ r, Pending.endOfLife o r ∈ ps

theorem Quiet.then {ps : List Pending} (h : Quiet m n) (g : Queued n k ps) : Queued m k ps :=
  fun o d => (g o d).imp_left (h o)

theorem Queued.append {ps qs : List Pending} (h : Queued m n ps) (g : Queued n k qs) : Queued m k (ps ++ qs) := by
  intro o d
  rcases g o d with d | ⟨r, mem⟩
  · exact (h o d).imp_right fun ⟨r, mem⟩ => ⟨r, List.mem_append_left _ mem⟩
  · exact .inr ⟨r, List.mem_append_right _ mem⟩

theorem ends_one {r : Option Place} {ps : List Pending} (ok : endHandle m y o r = .ok (n, ps)) : Queued m n ps := by
  simp only [endHandle] at ok
  split at ok <;> try contradiction
  rename_i ob look
  split at ok <;> try contradiction
  rename_i some_
  intro i ⟨v, found, live, zero⟩
  by_cases e : i = o
  · subst e
    split at ok
    · cases ok
      exact .inr ⟨_, List.mem_singleton.mpr rfl⟩
    · rename_i more
      exfalso
      cases ok
      unfold Machine.obj? at found
      rw [ReplaySteps.emit_objects] at found
      have found' : (m.setObj i { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).obj? i = some v := found
      rw [Machine.obj?_setObj_map, look] at found'
      simp only [Option.map_some, ite_true, Option.some.injEq] at found'
      subst found'
      exact more (by simpa using zero)
  · refine .inl ⟨v, ?_, live, zero⟩
    have found' : (m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).obj? i = some v := by
      split at ok <;>
      · cases ok
        unfold Machine.obj? at found
        rw [ReplaySteps.emit_objects] at found
        exact found
    rw [Machine.obj?_setObj_map] at found'
    simpa [e] using found'

theorem ends_many : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Queued m n ps
  | [], m, n, ps, ok => by
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact fun _ d => .inl d
  | o :: os, m, n, ps, ok => by
    simp only [endHandles] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    exact (ends_one first).append (ends_many rest)

theorem ends_statement : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Queued m n ps
  | [], m, n, ps, ok => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact fun _ d => .inl d
  | o :: os, m, n, ps, ok => by
    simp only [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i m₁ p₁ first
    split at ok <;> try contradiction
    rename_i m₂ p₂ rest
    cases ok
    exact ((quiet_emit _ _ _).then (ends_one first)).append (ends_statement rest)

theorem ends_close {hs : List ObjId} {p d : Place} {ps : List Pending} (ok : close m y hs p d = .ok (n, ps)) :
    Queued m n ps := by
  simp only [close] at ok
  split at ok <;> try contradiction
  exact Quiet.then (quiet_stored _ _ _ _) (ends_one ok)

theorem ends_release {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : release walk m y p = .ok (n, ps)) : Queued m n ps := by
  simp only [release] at ok
  split at ok <;> try contradiction
  split at ok
  · cases ok
    exact fun o d => .inl (quiet_stored _ _ _ _ o d)
  · cases ok
    exact fun o d => .inl (quiet_stored _ _ _ _ o d)
  · refine Quiet.then ?_ (ends_many ok)
    split
    · exact quiet_stored _ _ _ _
    · exact (quiet_stored _ _ _ _).trans (quiet_emit _ _ _)

/-- After its end of life an object's is not due. -/
theorem ends_life {r : Option Place} {ps : List Pending} (ok : endOfLife m y o r = .ok (n, ps)) :
    ∀ i, Due n i → Due m i ∧ i ≠ o := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob look
  split at ok <;> try contradiction
  have objects : n.objects = (m.setObj o { ob with live := false }).objects := by
    cases r with
    | none =>
      dsimp only at ok
      split at ok <;> try contradiction
      cases ok
      exact ReplaySteps.emit_objects _ _ _
    | some d =>
      dsimp only at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact (ReplaySteps.emit_objects _ _ _).trans (ReplaySteps.emit_objects _ _ _))
  intro i d
  obtain ⟨v, found, live, zero⟩ := Quiet.same objects i d
  rw [Machine.obj?_setObj_map] at found
  obtain ⟨x, old, eq⟩ := Option.map_eq_some_iff.mp found
  by_cases e : i = o
  · simp only [e, ite_true] at eq
    subst eq
    cases live
  · simp only [e, ite_false] at eq
    subst eq
    exact ⟨⟨x, old, live, zero⟩, e⟩

/-! ## A step a strand owes -/

/-- What a strand owes of the ends of life, with its next owed step taken. -/
theorem owed_pending {x st : Strand P} {p : Pending} {es : List Effect} (nd : (a.strands.map (·.id)).Nodup)
    (h : Owed a) (hs : x ∈ a.strands) (id : st.id = x.id) (queue : x.pending = p :: st.pending)
    (ok : pendingStep a st p = .next n es) : Owed n := by
  have only : ∀ t ∈ a.strands, t.id = st.id → t = x := fun t ht e =>
    Option.some.inj ((strand?_of_nodup nd ht).symm.trans
      (by rw [e, id]; exact strand?_of_nodup nd hs))
  -- What the step leaves of the queue, and what it brings.
  have settle : ∀ {u : Machine P} {st' : Strand P} {ps : List Pending}, u.strands = a.strands →
      st'.id = st.id → st'.pending = ps ++ st.pending →
      (∀ o, Due u o → (Due a o ∧ ∀ r, p ≠ .endOfLife o r) ∨ ∃ r, Pending.endOfLife o r ∈ ps) →
      Owed (u.setStrand st') := by
    intro u st' ps strands id' queue' ends o d
    have here : st' ∈ (u.setStrand st').strands :=
      Ordinary.inserted (a := x) (by rw [strands]; exact hs) (id'.trans id)
    rcases ends o d with ⟨d, ne⟩ | ⟨r, mem⟩
    · obtain ⟨t, ht, r, mem⟩ := h o d
      by_cases e : t.id = st.id
      · obtain rfl := only t ht e
        rw [queue] at mem
        rcases List.mem_cons.mp mem with eq | mem
        · exact absurd eq.symm (ne r)
        · exact ⟨st', here, r, by rw [queue']; exact List.mem_append_right _ mem⟩
      · exact ⟨t, Ordinary.untouched (by rw [strands]; exact ht) (by rw [id']; exact e), r, mem⟩
    · exact ⟨st', here, r, by rw [queue']; exact List.mem_append_left _ mem⟩
  cases p with
  | release q walk =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i u ps made
    cases ok
    exact settle (st' := { st with pending := ps ++ st.pending }) (release_strands made) rfl rfl fun o d =>
      (ends_release made o d).imp_left fun d => ⟨d, fun _ e => by cases e⟩
  | endOfLife i r =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i u ps made
    cases ok
    refine settle (st' := { st with pending := ps ++ st.pending }) (endOfLife_strands made) rfl rfl fun o d => .inl ?_
    obtain ⟨old, ne⟩ := ends_life made o d
    exact ⟨old, fun _ e => by cases e; exact ne rfl⟩
  | drop act =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    cases ok
    refine settle (st' := { st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) })
      (ps := []) ?_ rfl rfl fun o d => .inl ⟨Quiet.same ?_ o d, fun _ e => by cases e⟩
    · rw [Machine.dropActivation_strands, Machine.emit_strands]
    · exact ReplaySteps.emit_objects _ _ _

/-! ## Any other step -/

/-- What a step has done to `a` before it sets its strand's record: no
further end of life is due, and every record is there. -/
structure Rel (a m : Machine P) : Prop where
  quiet : Quiet a m
  strands : ∀ t ∈ a.strands, t ∈ m.strands

theorem Rel.next (h : Rel a m) (q : Quiet m n) (e : n.strands = m.strands) : Rel a n :=
  ⟨h.quiet.trans q, by rw [e]; exact h.strands⟩

theorem Rel.more (h : Rel a m) (q : Quiet m n) {B : List (Strand P)} (e : n.strands = m.strands ++ B) : Rel a n :=
  ⟨h.quiet.trans q, fun t ht => by rw [e]; exact List.mem_append_left _ (h.strands t ht)⟩

/-- What a step of a strand that owes nothing leaves: every end of life due
is owed again. -/
def Kept (s : StrandId) (a m : Machine P) : Prop :=
  (∀ t ∈ a.strands, t.id = s → t.pending = []) → Owed a → Owed m

/-- The stepping strand owed nothing, so its new record loses nothing. -/
theorem Rel.set (h : Rel a m) {st : Strand P} {ps : List Pending} (ends : Queued m n ps)
    (e : n.strands = m.strands) {x : Strand P} (hs : a.strand? s = some x) (id : st.id = s)
    (queue : ∀ q ∈ ps, q ∈ st.pending) : Kept s a (n.setStrand st) := by
  intro none owed o d
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
  have here : st ∈ (n.setStrand st).strands :=
    Ordinary.inserted (a := x) (by rw [e]; exact h.strands x mem) (id.trans (Machine.strand?_id hs).symm)
  rcases ends o d with d | ⟨r, mem⟩
  · obtain ⟨t, ht, r, mem⟩ := owed o (h.quiet o d)
    refine ⟨t, Ordinary.untouched (by rw [e]; exact h.strands t ht) (fun e' => ?_), r, mem⟩
    rw [none t ht (e'.trans id)] at mem
    cases mem
  · exact ⟨st, here, r, queue _ mem⟩

theorem Rel.kept (h : Rel a m) : Kept s a m := by
  intro _ owed o d
  obtain ⟨t, ht, rest⟩ := owed o (h.quiet o d)
  exact ⟨t, h.strands t ht, rest⟩

theorem walk [Code C P] (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Rel (P := P)) (Kept s) where
  pending := by
    intro a n x st p es _ hs _ _ owes _ _ _ _ none
    have empty := none x (List.mem_of_find?_eq_some hs) (Machine.strand?_id hs)
    rw [owes] at empty
    cases empty
  row := by
    intro a r code t evs ctl y h _ _
    refine h.next ?_ (by rw [Machine.noteClaims_strands, Machine.emit_strands])
    exact (quiet_stored _ _ _ _).trans (quiet_claims _ _)
  set := by
    intro a m x st h hs id _ _ _ _ _ _
    exact h.set (ps := []) (fun _ d => .inl d) rfl hs id (by simp)
  emit := fun h _ _ => h.next (quiet_emit _ _ _) (Machine.emit_strands _ _ _)
  ended := fun h => h.next (.same rfl) rfl
  drop := fun h _ => h.next (.same rfl) rfl
  write := fun h ok _ => h.next (quiet_write ok) (lifecycleWrite_strands ok)
  counts := fun h _ _ _ _ => h.next (.same rfl) rfl
  call := fun h _ _ => h.next (.same (ReplaySteps.emit_objects _ _ _)) (Machine.emit_strands _ _ _)
  start := by
    intro a m y z entry args dest walk h _ _ _
    exact h.more (.same (ReplaySteps.emit_objects _ _ _)) (Machine.emit_strands _ _ _)
  launch := by
    intro a m y z site cells r j entries h _ _
    obtain ⟨B, strands, _⟩ := FrameReach.startMembers_strands y z site cells r entries m j
    exact h.more (.same (start_objects y z site cells r entries m j)) strands
  inOrder := fun h _ _ => h.next (.same (inOrder_objects _ _ _ _ _)) (inOrderMembers_strands _ _ _ _ _)
  create := by
    intro a m n y hs z k w v p h _ ok _ _ _
    exact h.next ((quiet_create ok).trans (.same rfl)) (show n.strands = _ from create_strands ok)
  share := fun h ok _ => h.next (quiet_share ok) (OwnStep.share_strands ok)
  close := by
    intro a m n y hs p d pend x st h ok here id owes _ _ _ _ _ _ _
    exact h.set (ends_close ok) (OwnStep.close_strands ok) here id (by rw [owes]; exact fun _ h => h)
  begin := fun h ok => h.next (quiet_begin ok) (OwnStep.begin_strands ok)
  complete := by
    intro a m n y os pend x st h ok here id owes _ _ _ _ _
    exact h.set (ends_statement ok) (OwnStep.complete_strands os ok) here id (by rw [owes]; exact fun _ h => h)
  reduce := fun h ok _ => h.next (quiet_reduces ok) (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.next (quiet_results ok) (OwnStep.joinResults_strands _ ok)
  commit := fun h => h
  finish := fun h => h.kept

/-- A step of a source keeps every due end of life owed. -/
theorem Owed.step [Code C P] {c : C} {env : Env} {src : StepSource} (h : Owed a)
    (nd : (a.strands.map (·.id)).Nodup) (step : stepAt c env a src = some n) : Owed n := by
  have start : Rel a a := ⟨.refl a, fun _ ht => ht⟩
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨u, eff, raw⟩ := stepBy_next step
    obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some here
    cases owes : x.pending with
    | nil =>
      refine (walk c env s).step start step (fun t ht e => ?_) h
      have eq : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
      rw [eq]
      exact owes
    | cons p rest =>
      have eqn : n = commit u eff := by
        simp only [stepBy, raw] at step
        split at step
        · cases step
          rfl
        · cases step
      rw [stepStrand_pending going here live room owes] at raw
      rw [eqn]
      exact owed_pending (n := u) (st := { x with steps := x.steps + 1, pending := rest }) nd h mem rfl owes raw
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i x here
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      cases step
      have strands : u.strands = a.strands := by rw [writePairs_strands hpairs, Machine.emit_strands]
      have quiet : Quiet a u := (quiet_emit _ _ _).trans (.same (ReplayTurn.writes_objects _ hpairs))
      intro o d
      obtain ⟨t, ht, r, owes⟩ := h o (quiet o d)
      by_cases e : t.id = x.id
      · have eq : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans
          (by rw [e, Machine.strand?_id here]; exact here))
        subst eq
        exact ⟨_, Ordinary.inserted (v := u.markHost a.trace.size) (a := t)
          (by show t ∈ u.strands; rw [strands]; exact ht) rfl, r, owes⟩
      · exact ⟨t, Ordinary.untouched (v := u.markHost a.trace.size)
          (by show t ∈ u.strands; rw [strands]; exact ht) e, r, owes⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact h

/-- Every machine an execution reaches owes each end of life that is due. -/
theorem owed_reaches [Code C P] {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m) : Owed m := by
  refine reaches_invariant Owed ?_ (fun _ _ _ reached h step => h.step (strandIds_nodup reached) step) reach
  intro o ⟨ob, found, _⟩
  simp [Machine.start, Machine.obj?] at found

end OwedEnds
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

theorem Kernel.OwedEnds.mem_setStrand :
    type_of% @Kernel.Ordinary.untouched := @Kernel.Ordinary.untouched

namespace Kernel.OwedEnds
theorem self_setStrand {P : Type} {m : Machine P} {x st : Strand P} (h : x ∈ m.strands)
    (id : x.id = st.id) : st ∈ (m.setStrand st).strands :=
  List.mem_map.mpr ⟨x, h, by simp [id]⟩
end Kernel.OwedEnds
