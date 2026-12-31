module

public import Whitefoot.ConcurrencyProof.MemberRowRun
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.ReplayPlaces
public import Whitefoot.ConcurrencyProof.ReplayTurn
public import Whitefoot.OwnProofs.HandleCount
public import Whitefoot.OwnProofs.RowNext

/-! # A row's control carried out in isolation is carried out in the actual run (#1124)

After a member's row has run in the isolated machine `v` and in the actual one
`u`, its control goes on in both. `controlRuns` takes the isolated control's
result and gives the actual one, for an environment that runs every overlap
site in order; `asOrdered` replaces the environment by the given one where the
site at hand is not taken. The two stores receive the same edits
(`MemberEdits.Edited`).

A control reads the running frame, what the strand reaches, the counts of the
frame's origin and the inputs, which are the same on both sides, and the
store. Its writes, a new handle's, a host's, an input's or a return's, are at
places the isolated step's events show (`Shown`), where the stores agree
(`StorePut.Agrees`). A new activation has no value on either side. A return
also reads whether a binding of the activation holds a value whose release
does work (`Store.held`), and the bindings agree. A share needs a live handle
of the object in the actual machine.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's comparison.
-/

@[expose] public section


namespace Kernel
namespace MemberRowControl

open StorePut (Agrees)
open MemberEdits (Edited)
open MemberRowRun (definedSame)
open ReplayPlaces (redirectOf)
open ReplayTurn (none_of_absent)

variable {P : Type} {u v v' : Machine P} {y : StrandId} {hs : List ObjId} {p : Place}

/-! ## What a step's trace shows -/

/-- `n` was built from `m` by adding events. -/
def Logs (m n : Machine P) : Prop :=
  n.record = m.record ∧ ∃ es, n.trace.toList = m.trace.toList ++ es

/-- An event `n` has over `m` is a write of the place, which what the strand
writes admits. The root a creation begins is written with no such admission. -/
def Shown (m n : Machine P) (hs : List ObjId) (p : Place) : Prop :=
  ({ kind := .write, place := p } : Access).admitted hs = true ∧
  ∃ es, n.trace.toList = m.trace.toList ++ es ∧
    ∃ e ∈ es, e.kind = .access { kind := .write, place := p }

theorem Logs.refl (m : Machine P) : Logs m m := ⟨rfl, [], by simp⟩

theorem Logs.trans {m n o : Machine P} (h : Logs m n) (g : Logs n o) : Logs m o := by
  obtain ⟨r, es, t⟩ := h
  obtain ⟨r', es', t'⟩ := g
  exact ⟨r'.trans r, es ++ es', by rw [t', t, List.append_assoc]⟩

theorem Logs.emit (m : Machine P) (s : StrandId) (ks : List EvKind) : Logs m (m.emit s ks) := by
  refine ⟨Machine.emit_record _ _ _, ?_⟩
  by_cases r : m.record = true
  · exact ⟨_, PlaceFrame.emit_trace m s ks r⟩
  · exact ⟨[], by unfold Machine.emit; simp [r]⟩

theorem Shown.within {m a b n : Machine P} (h : Logs m a) (s : Shown a b hs p) (g : Logs b n) :
    Shown m n hs p := by
  obtain ⟨_, es, t⟩ := h
  obtain ⟨admits, es', t', e, he, shown⟩ := s
  obtain ⟨_, es'', t''⟩ := g
  exact ⟨admits, es ++ es' ++ es'', by rw [t'', t', t]; simp only [List.append_assoc],
    e, List.mem_append_left _ (List.mem_append_right _ he), shown⟩

/-! ## The writes of a control -/

/-- The parts of a lifecycle write that succeeded. -/
theorem writeParts {h : Held} (ok : lifecycleWrite v y hs p h = .ok v') :
    ({ kind := .write, place := p } : Access).defined v.store hs = true ∧
      ∃ store, v.store.put p (some h) = some store ∧
        v' = ({ v with store } : Machine P).emit y (EvKind.ofWrite { kind := .write, place := p } p h) := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok
  · rename_i store d put
    cases ok
    exact ⟨d, store, put, rfl⟩
  · cases ok

theorem writeShown {h : Held} (record : v.record = true) (ok : lifecycleWrite v y hs p h = .ok v') :
    Logs v v' ∧ Shown v v' hs p := by
  obtain ⟨d, store, _, rfl⟩ := writeParts ok
  refine ⟨Logs.emit { v with store } y _, (Bool.and_eq_true_iff.mp d).2, _,
    PlaceFrame.emit_trace { v with store } y _ record, ?_⟩
  refine ⟨_, List.mem_map.mpr ⟨.access { kind := .write, place := p }, ?_, rfl⟩, rfl⟩
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [RowEvent.toEvKind]

/-- A write that succeeds in isolation succeeds in the actual machine. -/
theorem writeRuns {h : Held} (same : Agrees u.store v.store p)
    (ok : lifecycleWrite v y hs p h = .ok v') :
    ∃ u', lifecycleWrite u y hs p h = .ok u' ∧ Edited u.store v.store u'.store v'.store := by
  obtain ⟨d, store, put, rfl⟩ := writeParts ok
  have d' := (definedSame (x := { kind := .write, place := p }) (hs := hs) same.1).trans d
  obtain ⟨store', put'⟩ := same.putDefined (ReplayRows.defined_exists d) put
  refine ⟨({ u with store := store' } : Machine P).emit y
    (EvKind.ofWrite { kind := .write, place := p } p h), ?_, ?_⟩
  · simp only [lifecycleWrite, d', put']
  · rw [Machine.emit_store, Machine.emit_store]
    exact Edited.put put' put (ReplayRows.defined_exists d') (ReplayRows.defined_exists d)

theorem pairsShown : ∀ (pairs : List (Place × Held)) {v v' : Machine P}, v.record = true →
    writePairs v y hs pairs = .ok v' → Logs v v' ∧ ∀ pr ∈ pairs, Shown v v' hs pr.1
  | [], v, v', _, ok => by
    simp only [writePairs, Except.ok.injEq] at ok
    subst ok
    exact ⟨.refl _, by simp⟩
  | (p, h) :: rest, v, v', record, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i w first
      obtain ⟨logs, shown⟩ := writeShown record first
      obtain ⟨logs', shown'⟩ := pairsShown rest (logs.1.trans record) ok
      refine ⟨logs.trans logs', fun pr mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Shown.within (.refl _) shown logs'
      · exact Shown.within logs (shown' pr mem) (.refl _)
    · cases ok

theorem pairsRun : ∀ (pairs : List (Place × Held)) {u v v' : Machine P},
    writePairs v y hs pairs = .ok v' → (∀ pr ∈ pairs, Agrees u.store v.store pr.1) →
    ∃ u', writePairs u y hs pairs = .ok u' ∧ Edited u.store v.store u'.store v'.store
  | [], u, v, v', ok, _ => by
    simp only [writePairs, Except.ok.injEq] at ok
    subst ok
    exact ⟨u, rfl, .refl _ _⟩
  | (p, h) :: rest, u, v, v', ok, same => by
    simp only [writePairs] at ok
    split at ok
    · rename_i w first
      obtain ⟨x, first', edited⟩ := writeRuns (u := u) (same (p, h) List.mem_cons_self) first
      obtain ⟨u', ok', edited'⟩ := pairsRun rest (u := x) ok
        (fun pr mem => edited.entry _ (same pr (List.mem_cons_of_mem _ mem)))
      exact ⟨u', by simp only [writePairs, first', ok'], edited.trans edited'⟩
    · cases ok

/-- What a step shows after its first events, it shows from its start. -/
theorem Shown.after {m n o : Machine P} {s : StrandId} {ks : List EvKind} (trace : n.trace = m.trace)
    (record : n.record = m.record) (h : Shown (n.emit s ks) o hs p) : Shown m o hs p := by
  refine Shown.within ?_ h (.refl _)
  obtain ⟨r, es, t⟩ := Logs.emit n s ks
  exact ⟨r.trans record, es, by rw [t, trace]⟩

/-- A creation: the object's root, then the new handle. -/
theorem createRuns {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (record : v.record = true) (same : Shown v v' hs p → Agrees u.store v.store p)
    (ok : create v y hs o kind walk value p = .ok v') :
    ∃ u', create u y hs o kind walk value p = .ok u' ∧ Edited u.store v.store u'.store v'.store := by
  have start := Edited.setRoot u.store v.store (kind.root o) (some (.owned value))
    (by cases kind <;> rfl)
  unfold create at ok
  dsimp only at ok
  have shown := (writeShown (by rw [Machine.emit_record]; exact record) ok).2
  have here := start.entry _ (same (by refine Shown.after ?_ ?_ shown <;> rfl))
  obtain ⟨x, ok', edited⟩ := writeRuns
    (u := ({ u with store := u.store.setRoot (kind.root o) (some (.owned value)),
                    objects := u.objects ++ [(o, { kind, handles := 1 })],
                    walks := u.walks ++ [(o, walk)] } : Machine P).emit y
      [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }])
    (by rw [Machine.emit_store, Machine.emit_store]; exact here) ok
  rw [Machine.emit_store, Machine.emit_store] at edited
  exact ⟨x, ok', start.trans edited⟩

/-- A share of an object the actual machine holds a handle of. -/
theorem shareRuns {o : ObjId} {ob : Obj} (look : u.obj? o = some ob) (alive : 0 < ob.handles)
    (record : v.record = true) (same : Shown v v' hs p → Agrees u.store v.store p)
    (ok : share v y hs o p = .ok v') :
    ∃ u', share u y hs o p = .ok u' ∧ Edited u.store v.store u'.store v'.store := by
  unfold share at ok
  split at ok
  case h_2 => cases ok
  split at ok
  case isFalse => cases ok
  have shown := (writeShown (by rw [Machine.emit_record]; exact record) ok).2
  have here := same (by refine Shown.after ?_ ?_ shown <;> rfl)
  obtain ⟨x, ok', edited⟩ := writeRuns
    (u := (u.setObj o { ob with handles := ob.handles + 1 }).emit y [.share o])
    (by rw [Machine.emit_store, Machine.emit_store]; exact here) ok
  rw [Machine.emit_store, Machine.emit_store] at edited
  refine ⟨x, ?_, edited⟩
  have counted : (ob.handles != 0) = true := by simp; omega
  unfold share
  simp only [look, counted, ↓reduceIte]
  exact ok'

/-- A host call's writes, then its outcome. -/
theorem hostRuns {ks : List EvKind} {pairs : List (Place × Held)} {h : Held} {w : Machine P}
    (record : v.record = true) (same : ∀ q, Shown v v' hs q → Agrees u.store v.store q)
    (first : writePairs (v.emit y ks) y hs pairs = .ok w) (last : lifecycleWrite w y hs p h = .ok v') :
    ∃ x u', writePairs (u.emit y ks) y hs pairs = .ok x ∧ lifecycleWrite x y hs p h = .ok u' ∧
      Edited u.store v.store u'.store v'.store := by
  have recordE : (v.emit y ks).record = true := by rw [Machine.emit_record]; exact record
  obtain ⟨logs, shown⟩ := pairsShown _ recordE first
  obtain ⟨logs', shown'⟩ := writeShown (logs.1.trans recordE) last
  obtain ⟨x, first', edited⟩ := pairsRun _ (u := u.emit y ks) first (fun pr mem => by
    rw [Machine.emit_store, Machine.emit_store]
    exact same _ (Shown.within (Logs.emit v y ks) (shown pr mem) logs'))
  rw [Machine.emit_store, Machine.emit_store] at edited
  obtain ⟨u', last', edited'⟩ := writeRuns (u := x)
    (edited.entry _ (same _ (Shown.within ((Logs.emit v y ks).trans logs) shown' (.refl _)))) last
  exact ⟨x, u', first', last', edited.trans edited'⟩

/-! ## The members of a site run in order -/

/-- The activations of a site's members, begun in order in both machines. -/
theorem inOrderEdited {a b : Machine P} {o : StrandId} (originA : a.originOf y = o)
    (foundA : ∃ x, a.strand? y = some x) (originB : b.originOf y = o)
    (foundB : ∃ x, b.strand? y = some x) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (u v : Machine P) (i : Nat),
      FrameStep.Rel y a u → FrameStep.Rel y b v → u.counts o = v.counts o →
      Edited u.store v.store (inOrderMembers u o site i entries).1.store
        (inOrderMembers v o site i entries).1.store
  | [], _, _, _, _, _, _ => .refl _ _
  | (entry, args) :: rest, u, v, i, relU, relV, same => by
    rw [inOrderMembers_cons, inOrderMembers_cons]
    refine Edited.trans ?_ (inOrderEdited originA foundA originB foundB site rest
      (inOrderNext u o site i args) (inOrderNext v o site i args) (i + 1)
      (relU.inOrderStep originA foundA site i args) (relV.inOrderStep originB foundB site i args) ?_)
    · show Edited u.store v.store (bindArgs u.store (o ++ [(u.counts o).started], 0) args)
        (bindArgs v.store (o ++ [(v.counts o).started], 0) args)
      rw [same]
      refine Edited.bind args (none_of_absent relU.now ?_) (none_of_absent relV.now ?_)
      · rw [← same]
        exact (FrameStep.Rel.refl (s := y) relU.now).freshChild o
      · exact (FrameStep.Rel.refl (s := y) relV.now).freshChild o
    · simp only [inOrderNext, StepWalk.counts_setCounts, same]

/-! ## What a return leaves behind -/

/-- Bindings that agree hold the same values whose release does work. -/
theorem heldFree {a b : Store} {act : ActId} {copies : List Place} (unique : HandleCount.Unique a)
    (bind : ∀ name, PlaceAgrees a b (Place.binding act name))
    (free : ¬ (b.held act copies).any Held.releaseWork = true) :
    ¬ (a.held act copies).any Held.releaseWork = true := by
  intro busy
  obtain ⟨h, mem, work⟩ := List.any_eq_true.mp busy
  obtain ⟨⟨r, h'⟩, inRoots, pick⟩ := List.mem_filterMap.mp mem
  cases r with
  | binding x name =>
    dsimp only at pick
    split at pick
    · rename_i cond
      cases pick
      have own : x = act := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cond).1
      subst x
      have look : b.root? (.binding act name) = some h :=
        ((bind name).2 (Place.binding act name) (ov_covers_refl _)).symm.trans
          (Store.root?_of_mem unique inRoots)
      obtain ⟨⟨r', h''⟩, found, eq⟩ := Option.map_eq_some_iff.mp look
      have test := List.find?_some found
      have key : r' = .binding act name := beq_iff_eq.mp test
      change h'' = h at eq
      subst key eq
      exact free (List.any_eq_true.mpr
        ⟨h'', List.mem_filterMap.mpr ⟨_, List.mem_of_find?_eq_some found, by simp only [cond, ↓reduceIte]⟩,
          work⟩)
    · cases pick
  | _ => cases pick

/-! ## The control -/

/-- The two machines after the row, `u` and `v`, built from `a` and `b` by the
strand `y`, whose records are `s` and `t`. -/
structure Sides (a b u v : Machine P) (y : StrandId) (s t : Strand P) (f : Frame P) : Prop where
  relU : FrameStep.Rel y a u
  relV : FrameStep.Rel y b v
  originA : a.originOf y = f.origin
  originB : b.originOf y = f.origin
  foundA : ∃ x, a.strand? y = some x
  foundB : ∃ x, b.strand? y = some x
  counts : u.counts f.origin = v.counts f.origin
  id : s.id = t.id
  reach : s.reach = t.reach
  memberS : s.member = true
  memberT : t.member = true
  toS : s.resultTo = none
  toT : t.resultTo = none
  named : t.id.isEmpty = false
  unique : HandleCount.Unique u.store
  bind : ∀ name, PlaceAgrees u.store v.store (Place.binding f.act name)

variable {a b v₂ : Machine P} {s t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff e₂ : List Effect} {env : Env}

theorem Sides.reached (S : Sides a b u v y s t f) : s.reached = t.reached := by
  funext p
  unfold Strand.reached
  rw [S.reach]

theorem Sides.writes (S : Sides a b u v y s t f) : s.writes = t.writes := by
  unfold Strand.writes
  rw [S.reach]

theorem Sides.redirect (S : Sides a b u v y s t f) : s.redirect = t.redirect := by
  rw [← redirectOf, ← redirectOf, S.reach]

/-- A new activation of the running origin, begun in both machines. -/
theorem Sides.begun (S : Sides a b u v y s t f) (args : List (String × Held)) :
    Edited u.store v.store (bindArgs u.store (f.origin, (v.counts f.origin).acts) args)
      (bindArgs v.store (f.origin, (v.counts f.origin).acts) args) := by
  refine Edited.bind args (none_of_absent S.relU.now ?_) (none_of_absent S.relV.now ?_)
  · rw [← S.counts]
    exact (FrameStep.Rel.refl (s := y) S.relU.now).freshCall f.origin
  · exact (FrameStep.Rel.refl (s := y) S.relV.now).freshCall f.origin

/-- A site that is not taken runs as in an environment that takes none. -/
theorem asOrdered (choice : ∀ members cells next, ctl = .overlap members cells next →
      env.overlap f.origin (u.counts f.origin).sites = false) :
    applyControl env u s f fs ctl accs eff = applyControl env.solo u s f fs ctl accs eff := by
  cases ctl
  case overlap members cells next =>
    have here := choice members cells next rfl
    have there : env.solo.overlap f.origin (u.counts f.origin).sites = false := rfl
    simp only [applyControl, here, there]
  all_goals rfl

/-- The return of a member's activation. -/
theorem returnRuns {results : List Owned} (S : Sides a b u v y s t f)
    (agree : ∀ p, Shown v v₂ t.writes p → Agrees u.store v.store p)
    (ok : applyControl env v t f fs (.ret results) accs eff = .next v₂ e₂) :
    ∃ u₂ e, applyControl env u s f fs (.ret results) accs eff = .next u₂ e ∧
      Edited u.store v.store u₂.store v₂.store := by
  cases fs with
  | cons g gs =>
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · cases ok
    rename_i sized
    split at ok
    · cases ok
    rename_i free
    split at ok
    · cases ok
    rename_i idle
    split at ok
    case h_2 => cases ok
    rename_i w pairs
    cases ok
    have free' := heldFree S.unique S.bind free
    have dropped : Edited u.store v.store
        ((u.emit t.id (activationEnd u f.act)).dropActivation f.act).store
        ((v.emit t.id (activationEnd v f.act)).dropActivation f.act).store := by
      rw [Machine.dropActivation_store, Machine.dropActivation_store, Machine.emit_store,
        Machine.emit_store]
      exact Edited.drop _ _ _
    have recordV : ((v.emit t.id (activationEnd v f.act)).dropActivation f.act).record = true :=
      (Machine.emit_record _ _ _).trans S.relV.now.record
    have shown := (pairsShown _ recordV pairs).2
    obtain ⟨u', pairs', edited⟩ := pairsRun _
      (u := (u.emit t.id (activationEnd u f.act)).dropActivation f.act) pairs
      (fun pr mem => dropped.entry _ (agree _ (Shown.within (Logs.emit v t.id (activationEnd v f.act))
        (shown pr mem) (.refl _))))
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      S.id, S.reached, S.writes, S.redirect]
    rw [ite_eq_right joined, ite_eq_right sized, ite_eq_right free', ite_eq_right idle, pairs']
    exact ⟨_, _, rfl, dropped.trans edited⟩
  | nil =>
    have joins : (t.member = true) = True := eq_true S.memberT
    have joins' : (s.member = true) = True := eq_true S.memberS
    simp only [applyControl, S.toT, S.named, joins, Option.toList_none, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · cases ok
    rename_i free
    split at ok
    · cases ok
    rename_i idle
    cases ok
    have free' := heldFree S.unique S.bind free
    simp only [applyControl, S.toS, S.id, S.redirect, S.named, joins', Option.toList_none,
      List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right joined, ite_eq_right free', ite_eq_right idle]
    refine ⟨_, _, rfl, ?_⟩
    show Edited u.store v.store (u.lastReturn t.id f.act).store (v.lastReturn t.id f.act).store
    rw [Machine.lastReturn_store, Machine.lastReturn_store]
    split
    · exact .refl _ _
    · exact Edited.drop _ _ _

/-- The isolated control's result gives the actual one, where every site runs
in order. -/
theorem controlRuns (S : Sides a b u v y s t f) (order : ∀ o i, env.overlap o i = false)
    (now : ctl.waits = false) (notEnd : ∀ k, ctl ≠ .atomicEnd k)
    (shares : ∀ o dest next, ctl = .share o dest next → ∃ ob, u.obj? o = some ob ∧ 0 < ob.handles)
    (agree : ∀ p, Shown v v₂ t.writes p → Agrees u.store v.store p)
    (ok : applyControl env v t f fs ctl accs eff = .next v₂ e₂) :
    ∃ u₂ e, applyControl env u s f fs ctl accs eff = .next u₂ e ∧
      Edited u.store v.store u₂.store v₂.store := by
  have record : v.record = true := S.relV.now.record
  cases ctl
  case atomicEnd k => exact absurd rfl (notEnd k)
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case ret results => exact returnRuns S agree ok
  case goto k =>
    simp only [applyControl] at ok ⊢
    cases ok
    exact ⟨_, _, rfl, .refl _ _⟩
  case call entry args dests resume =>
    simp only [applyControl] at ok ⊢
    rw [S.counts]
    cases ok
    refine ⟨_, _, rfl, ?_⟩
    simp only [ReplayEffects.setStrand_store, ReplayEffects.setCounts_store, Machine.emit_store]
    exact S.begun args
  case tail entry args rel =>
    simp only [applyControl] at ok ⊢
    rw [S.counts, S.reached, S.writes]
    split at ok
    · cases ok
    rename_i joined
    split at ok
    · cases ok
    rename_i admits
    cases ok
    rw [ite_eq_right joined, ite_eq_right admits]
    refine ⟨_, _, rfl, ?_⟩
    simp only [ReplayEffects.setStrand_store, ReplayEffects.setCounts_store, Machine.emit_store]
    exact S.begun args
  case overlap members cells next =>
    simp only [applyControl, order, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    rw [S.counts]
    cases ok
    refine ⟨_, _, rfl, ?_⟩
    simp only [ReplayEffects.setStrand_store, Machine.noteLaunch_store, Machine.emit_store]
    refine inOrderEdited S.originA S.foundA S.originB S.foundB _ members _ _ 0
      (S.relU.setCounts S.originA { v.counts f.origin with sites := (v.counts f.origin).sites + 1 } ?_ ?_)
      (S.relV.setCounts S.originB { v.counts f.origin with sites := (v.counts f.origin).sites + 1 }
        (Nat.le_refl _) (Nat.le_refl _)) ?_
    · rw [S.counts]
      exact Nat.le_refl _
    · rw [S.counts]
      exact Nat.le_refl _
    · rw [StepWalk.counts_setCounts, StepWalk.counts_setCounts]
  case create kind walk value dest next =>
    simp only [applyControl] at ok ⊢
    rw [S.counts, S.reached, S.writes, S.id]
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    obtain ⟨x, made', edited⟩ := createRuns (u := u) (v' := w) record (fun h => agree _ h) made
    rw [made']
    exact ⟨_, _, rfl, edited⟩
  case share o dest next =>
    simp only [applyControl] at ok ⊢
    rw [S.reached, S.writes, S.id]
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    obtain ⟨ob, look, alive⟩ := shares o dest next rfl
    obtain ⟨x, made', edited⟩ := shareRuns (v' := w) look alive record (fun h => agree _ h) made
    rw [made']
    exact ⟨_, _, rfl, edited⟩
  case scopeExit ends rel next =>
    simp only [applyControl] at ok ⊢
    rw [S.reached, S.writes, S.id]
    split at ok
    case isFalse => cases ok
    rename_i admits
    cases ok
    rw [ite_eq_left admits]
    refine ⟨_, _, rfl, ?_⟩
    cases (ends.map (Root.binding f.act)).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, ReplayEffects.setStrand_store, Machine.emit_store]
      exact .refl _ _
    · exact .refl _ _
  case host fn args waits dest writes next =>
    cases waits
    case true => simp [Control.waits] at now
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok ⊢
    rw [S.counts, S.reached, S.writes, S.id]
    split at ok
    · cases ok
    rename_i w pairs
    split at ok
    case h_2 => cases ok
    rename_i w' last
    cases ok
    obtain ⟨x, x', pairs', last', edited⟩ := hostRuns
      (u := u.setCounts f.origin
        { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 })
      (v := v.setCounts f.origin
        { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 })
      (v' := w') record (fun q h => agree q h) pairs last
    rw [pairs']
    simp only [last']
    exact ⟨_, _, rfl, edited⟩
  case input dest next =>
    simp only [applyControl] at ok ⊢
    rw [S.counts, S.reached, S.writes, S.id]
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    obtain ⟨x, made', edited⟩ := writeRuns (u := u)
      (agree _ (Shown.within (.refl _) (writeShown record made).2 (.refl _))) made
    rw [made']
    exact ⟨_, _, rfl, edited⟩

end MemberRowControl
end Kernel
