import Whitefoot.ConcurrencyProof.ReplayKeep
import Whitefoot.ConcurrencyProof.ReplayEntry
import Whitefoot.ConcurrencyProof.ObjectBirths
import Whitefoot.ConcurrencyProof.SoloHeld
import Whitefoot.ConcurrencyProof.JoinStorage
import Whitefoot.ConcurrencyProof.ChildObjectEvents

/-! # The paired release of the child and the starter (#1679)

The shared statements are `MemberReplayRelease` and `MemberReplayCleanup` in
`ConcurrencyLemmas.lean`. A release the running child owes, other than the
cleanup of an object older than the replay, stands beside the release of the
place it stands for on the starter's stack (`MemberSite.onStack`).

The two places hold the same value (`sameValue`):

* under one of the child's copies, the copy projects onto its target;
* at another place the child's writes admit, a binding or the state of an
  object the statement around the site holds, the child's run accesses the
  place at this step, and the access is no object's cleanup, since the
  object lives through that run (`SoloHeld.keptAlong`);
* at the root of an object born in the child's subtree, the child's trace
  has the write that created the root (`ObjectBirths.written`).

So both sides consume the same value and end the same handles, which change
the records of the subtree's objects alike and queue the same ends of life
of them (`releasePaired`). The storage relation is kept by one paired edit of
the two stores (`ReplayKeep.Paired.put`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayRelease

open ReplayCleanup ReplayKeep

variable {C P Q : Type}

/-! ## The handles both releases end -/

section
variable {b : MemberSite P} {z : StrandId} {m n m' n' : Machine P} {s s₂ : StrandId}
  {pend pend₂ : List Pending}

/-- The objects of the child's subtree have the same records in both. -/
def SameObjects (z : StrandId) (m n : Machine P) : Prop :=
  ∀ o : ObjId, z <+: o.1 → n.obj? o = m.obj? o

/-- The steps queued agree but for the cleanup of older objects, whatever
machines classify them. -/
def SameQueued (b : MemberSite P) (z : StrandId) (pend pend₂ : List Pending) : Prop :=
  ∀ X Y : Machine P, pend₂.filter (Pending.replayed z Y) =
    (pend.filter (Pending.replayed z X)).map (Pending.onStack b z)

/-- The end of one handle on both sides. -/
theorem endPaired {o : ObjId} (same : SameObjects z m n)
    (okM : endHandle m s o none = .ok (m', pend)) (okN : endHandle n s₂ o none = .ok (n', pend₂)) :
    SameObjects z m' n' ∧ SameQueued b z pend pend₂ := by
  by_cases pre : z <+: o.1
  · have look := same o pre
    have pre' : z.isPrefixOf o.1 = true := List.isPrefixOf_iff_prefix.mpr pre
    simp only [endHandle] at okM okN
    rw [look] at okN
    cases found : m.obj? o with
    | none =>
      rw [found] at okM
      cases okM
    | some ob =>
      rw [found] at okM okN
      dsimp only at okM okN
      by_cases c0 : (ob.handles == 0) = true
      · rw [ite_eq_left c0] at okM
        cases okM
      · rw [ite_eq_right c0] at okM okN
        have objs : SameObjects z
            ((m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s
              [.handleEnd o])
            ((n.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s₂
              [.handleEnd o]) := by
          intro k hk
          rw [HeldLive.obj?_emit, HeldLive.obj?_emit, ReplayOwed.obj_set, ReplayOwed.obj_set,
            same k hk]
        by_cases c1 : (ob.handles - 1 == 0) = true
        · rw [ite_eq_left c1] at okM okN
          cases okM
          cases okN
          refine ⟨objs, fun X Y => ?_⟩
          simp [Pending.replayed, pre', Pending.onStack]
        · rw [ite_eq_right c1] at okM okN
          cases okM
          cases okN
          exact ⟨objs, fun _ _ => rfl⟩
  · have E := ReplayOwed.endOne okM
    have E₂ := ReplayOwed.endOne okN
    have none : ∀ {ps : List Pending}, (∀ q ∈ ps, ∃ x ∈ [o], q = .endOfLife x none) →
        ∀ X : Machine P, ps.filter (Pending.replayed z X) = [] := by
      intro ps queued X
      refine filterNone fun q hq => ?_
      obtain ⟨x, hx, rfl⟩ := queued q hq
      obtain rfl := List.mem_singleton.mp hx
      exact notPrefix pre
    refine ⟨fun k hk => ?_, fun X Y => ?_⟩
    · have ne : k ∉ [o] := fun h => pre (List.mem_singleton.mp h ▸ hk)
      rw [E.others k ne, E₂.others k ne]
      exact same k hk
    · rw [none E.queued X, none E₂.queued Y]
      rfl

/-- The ends of the same handles on both sides, in order. -/
theorem endsPaired : ∀ {os : List ObjId} {m n m' n' : Machine P} {pend pend₂ : List Pending},
    SameObjects z m n → endHandles m s os = .ok (m', pend) → endHandles n s₂ os = .ok (n', pend₂) →
    SameObjects z m' n' ∧ SameQueued b z pend pend₂
  | [], _, _, _, _, _, _, same, okM, okN => by
    cases okM
    cases okN
    exact ⟨same, fun _ _ => rfl⟩
  | o :: os, m, n, m', n', pend, pend₂, same, okM, okN => by
    rw [endHandles] at okM okN
    split at okM
    · cases okM
    · rename_i m₁ p₁ firstM
      split at okM
      · cases okM
      · rename_i m₂ q₁ restM
        cases okM
        split at okN
        · cases okN
        · rename_i n₁ p₂ firstN
          split at okN
          · cases okN
          · rename_i n₂ q₂ restN
            cases okN
            obtain ⟨same₁, queued₁⟩ := endPaired (b := b) same firstM firstN
            obtain ⟨same₂, queued₂⟩ := endsPaired same₁ restM restN
            refine ⟨same₂, fun X Y => ?_⟩
            rw [List.filter_append, List.filter_append, List.map_append, queued₁ X Y, queued₂ X Y]

/-- The releases of the same value on both sides: the records of the
subtree's objects stay the same and the steps queued agree. -/
theorem releasePaired {walk : Owned → List ObjId} {p p₂ : Place} (same : SameObjects z m n)
    (value : n.store.get? p₂ = m.store.get? p)
    (okM : release walk m s p = .ok (m', pend)) (okN : release walk n s₂ p₂ = .ok (n', pend₂)) :
    SameObjects z m' n' ∧ SameQueued b z pend pend₂ := by
  unfold release at okM okN
  split at okM
  · rename_i held store getM _
    split at okN
    · rename_i held₂ store₂ getN _
      obtain rfl : held₂ = held := Option.some.inj (getN.symm.trans (value.trans getM))
      have base : SameObjects z
          (({ m with store := store } : Machine P).emit s [.access { kind := .consume, place := p }])
          (({ n with store := store₂ } : Machine P).emit s₂ [.access { kind := .consume, place := p₂ }]) := by
        intro k hk
        rw [HeldLive.obj?_emit, HeldLive.obj?_emit]
        exact same k hk
      cases held₂ with
      | owned val =>
        dsimp only at okM okN
        by_cases c0 : (val.allocations == 0) = true
        · rw [ite_eq_left c0] at okM okN
          exact endsPaired base okM okN
        · rw [ite_eq_right c0] at okM okN
          exact endsPaired (fun k hk => (HeldLive.obj?_emit _ _ _ _).trans
            ((base k hk).trans (HeldLive.obj?_emit _ _ _ _).symm)) okM okN
      | _ =>
        cases okM
        cases okN
        exact ⟨base, fun _ _ => rfl⟩
    · cases okN
  · cases okM

/-- A release by its first event: the machine after the consumption, and
events that access nothing. -/
theorem releaseParts {walk : Owned → List ObjId} {p : Place}
    (ok : release walk m s p = .ok (m', pend)) :
    ∃ held store, m.store.get? p = some held ∧ m.store.put p none = some store ∧
      m'.store = store ∧ m'.walks = m.walks ∧ m'.strands = m.strands ∧
      ReplaySides.Adds ReplayOwed.NoAccess
        (({ m with store := store } : Machine P).emit s [.access { kind := .consume, place := p }]) m' := by
  have ends : ∀ {M : Machine P} {held : Held} {store : Store},
      M.store = store → M.walks = m.walks → M.strands = m.strands →
      ReplaySides.Adds ReplayOwed.NoAccess (({ m with store := store } : Machine P).emit s
        [.access { kind := .consume, place := p }]) M →
      ∀ {os}, endHandles M s os = .ok (m', pend) →
      m'.store = store ∧ m'.walks = m.walks ∧ m'.strands = m.strands ∧
      ReplaySides.Adds ReplayOwed.NoAccess (({ m with store := store } : Machine P).emit s
        [.access { kind := .consume, place := p }]) m' := by
    intro M held store hs hw ht adds os h
    have E := ReplayOwed.ends h
    exact ⟨E.store.trans hs, E.walks.trans hw, E.strands.trans ht, adds.trans E.trace⟩
  unfold release at ok
  split at ok
  · rename_i held store get put
    refine ⟨held, store, get, put, ?_⟩
    have bs : (({ m with store := store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).store = store := Machine.emit_store _ _ _
    have bw : (({ m with store := store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).walks = m.walks := Machine.emit_walks _ _ _
    have bt : (({ m with store := store } : Machine P).emit s
        [.access { kind := .consume, place := p }]).strands = m.strands := Machine.emit_strands _ _ _
    cases held with
    | owned val =>
      dsimp only at ok
      by_cases c0 : (val.allocations == 0) = true
      · rw [ite_eq_left c0] at ok
        exact ends (held := .owned val) bs bw bt (.refl _) ok
      · rw [ite_eq_right c0] at ok
        refine ends (held := .owned val) ((Machine.emit_store _ _ _).trans bs)
          ((Machine.emit_walks _ _ _).trans bw) ((Machine.emit_strands _ _ _).trans bt) ?_ ok
        refine (ReplaySides.Adds.refl _).emit fun k hk a e => ?_
        rw [List.mem_singleton.mp hk] at e
        cases e
    | _ =>
      cases ok
      exact ⟨bs, bw, bt, .refl _⟩
  · cases ok

/-- The release a strand owes, as its step. -/
theorem releaseNext {walk : Owned → List ObjId} {p : Place} {st : Strand P} {nn : Machine P}
    {e : List Effect} (h : pendingStep m st (.release p walk) = .next nn e) :
    ∃ m' pend, release walk m st.id p = .ok (m', pend) ∧
      nn = m'.setStrand { st with pending := pend ++ st.pending } := by
  simp only [pendingStep] at h
  cases rel : release walk m st.id p with
  | error msg =>
    rw [rel] at h
    cases h
  | ok res =>
    obtain ⟨m', pend⟩ := res
    rw [rel] at h
    dsimp only at h
    injection h with h1 _
    exact ⟨m', pend, rfl, h1.symm⟩

end

/-! ## Places that hold a value, and roots a release consumes -/

/-- A place that holds a value exists, where every binding that holds one
belongs to an activation that exists. -/
theorem existsOfGet {s : Store} (bound : FrameStep.Bound s) {p : Place} {held : Held}
    (get : s.get? p = some held) : s.placeExists p = true := by
  have roots : ∀ r, (s.root? r).isSome = true → s.rootExists r = true := by
    intro r some
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (bound act name some)
    | _ => rfl
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.get?_root] at get
    rw [JoinStorage.exists_root]
    exact roots r (by rw [get]; rfl)
  | cons i path =>
    cases held with
    | owned val => exact (rel_placeExists_of_get roots get).1
    | _ =>
      exfalso
      simp only [Store.get?] at get
      split at get
      · contradiction
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp get
        cases e
      · cases get

/-- A root a strand may consume is free (`ReplayKeep.Free`). -/
theorem free_of_consume {z : StrandId} {holding hs : List ObjId} {p : Place}
    (adm : ({ kind := .consume, place := p } : Access).admitted hs = true)
    (sub : ∀ o ∈ hs, o ∈ holding) : Free z holding p.root := by
  unfold Access.admitted at adm
  dsimp only at adm
  intro o
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at adm
    exact .inr (sub o (List.contains_iff_mem.mp adm))
  · rcases h with h | h <;> simp [h] at adm

/-- The root of an object of the child's subtree is free. -/
theorem free_of_born {z : StrandId} {holding : List ObjId} {kind : ObjKind} {o : ObjId}
    (pre : z <+: o.1) : Free z holding (kind.root o) := by
  intro o'
  refine ⟨fun h => .inl ?_, fun h => ?_⟩
  · rw [← kindRoot_inj (.inl h)]
    exact pre
  · rw [← kindRoot_inj (.inr h)]
    exact pre

/-- A root a strand may consume is compared (`ReplayCompared`). -/
theorem compared_of_consume {z : StrandId} {holding hs : List ObjId} {alive : ObjId → Prop}
    {p : Place} (adm : ({ kind := .consume, place := p } : Access).admitted hs = true)
    (sub : ∀ o ∈ hs, o ∈ holding) : ReplayCompared z holding alive p.root := by
  unfold Access.admitted at adm
  dsimp only at adm
  cases h : p.root with
  | state o =>
    rw [h] at adm
    exact .inr (sub o (List.contains_iff_mem.mp adm))
  | frozen o => simp [h] at adm
  | word o => simp [h] at adm
  | _ => exact True.intro

theorem compared_of_born {z : StrandId} {holding : List ObjId} {alive : ObjId → Prop}
    {kind : ObjKind} {o : ObjId} (pre : z <+: o.1) : ReplayCompared z holding alive (kind.root o) := by
  cases kind
  all_goals first
    | exact pre
    | exact .inl pre

/-- An access event of a place that is no object's cleanup at the machine
releases no object. -/
theorem noRelease {x : Machine P} {i : Nat} {e : Event} {a : Access} (found : x.trace[i]? = some e)
    (kind : e.kind = .access a) (free : a.kind ≠ .consume ∨ x.cleanupObject? a.place = none) :
    x.objectReleaseAt i = false := by
  cases rel : x.objectReleaseAt i with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, p, _, o, at', cl, _⟩ := ChildEvents.objectReleaseAt_cases rel
    obtain rfl := Option.some.inj (found.symm.trans at')
    injection kind with same
    subst same
    rcases free with h | h
    · exact h rfl
    · rw [h] at cl
      cases cl

/-! ## The replay's position -/

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- The targets' layout and the site's condition along the child's run. -/
theorem viewOf
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u : Machine P} (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u) :
    ReplayKeep.View b z v current u := by
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨_, _, _, _, _, _, _, _, sites, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal given.input.isolated
  refine ⟨⟨(given.facts.sites b given.ready.wait.launch).1.1, targetRoots given⟩, ?_, ?_⟩
  · have grown := (ReplaySides.grows begun (variedInv given)).length_le
    simpa using grown
  · intro e mem x kind i cl hi
    exact sites e mem x kind i cl hi

/-- The objects the statement around the site holds live along the child's
actual run. -/
theorem heldAlong
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u₀ : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start u₀) :
    ∀ o ∈ current.reach.holding, ∃ ob, u₀.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨_, birth, _, _⟩ := ReplaySides.childBirth given
  obtain ⟨t₀, look₀, empty₀, kept⟩ := SoloHeld.keptAlong given.facts given.ready.live birth
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp given.input.child
  have lt : j < b.entries.length := by
    rw [← given.launch.size]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := given.launch.stack
  obtain ⟨_, _, _, _, _, _, _, _,
      ⟨child, look, _, _, _, _, _, _, _, _, holding, _⟩, _⟩ :=
    indexed j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem lt)
  obtain rfl : t₀ = child := Option.some.inj (look₀.symm.trans look)
  have within : t₀.within = current.reach.holding := by
    have h : t₀.reach.holding = t₀.within := by simp [Strand.reach, empty₀]
    rw [← h, holding, given.input.running.2.2.2.2]
  intro o ho
  exact ((kept u₀ path).inherited o (by rw [within]; exact ho)).1

/-- The same at the end of the child's run from varied copies. -/
theorem heldAtEnd
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∀ o ∈ current.reach.holding, ∃ ob, v.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨_, _, _, starts⟩ := ReplaySides.childBirth given
  obtain ⟨v₀, path₀, _, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch starts given.input.legal given.input.isolated
  intro o ho
  obtain ⟨ob, found, live⟩ := heldAlong given path₀ o ho
  refine ⟨ob, ?_, live⟩
  unfold Machine.obj? at found ⊢
  rw [← objects₀]
  exact found

/-- The place the child releases holds in the child's machine what the place
it stands for holds in the starter's. -/
theorem sameValue
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w : Machine P} {t : Strand P} {p : Place} {e : Event}
    (begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u)
    (S : ReplayStorage b z v q current u w) (site : OnSite b z p)
    (holdT : t.reach.holding = current.reach.holding)
    (found : v.trace[u.trace.size]? = some e) (kind : e.kind = .access { kind := .consume, place := p })
    (owed : ({ kind := .consume, place := p } : Access).admitted t.writes = true ∨
      ∃ o ob, z <+: o.1 ∧ u.obj? o = some ob ∧ p = ⟨ob.kind.root o, []⟩) :
    w.store.get? (b.onStack z p) = u.store.get? p := by
  rcases owed with adm | ⟨o, ob, pre, look, rfl⟩
  · have sub : ∀ o ∈ t.writes, o ∈ current.reach.holding := fun o ho => by
      rw [← holdT]
      exact ReplayPlaces.writesHeld ho
    rcases placeCases site with ⟨i, cl, hi, at', stands⟩ | ⟨off, stands⟩
    · rw [stands]
      refine ((S.copies i cl hi).2 p.path).trans ?_
      have h : (⟨(copyPlace (z, 0) i).root, (copyPlace (z, 0) i).path ++ p.path⟩ : Place) = p :=
        at'.symm
      rw [h]
    · rw [stands]
      have quiet : v.cleanupObject? p = none :=
        cleanup_admitted adm (by rw [holdT]; exact heldAtEnd given)
      exact (S.ahead _ e _ (Nat.le_refl _) found kind (noRelease found kind (.inr quiet)) off
        (compared_of_consume adm sub)).2 p (ov_covers_refl p)
  · rw [onStack_plain b z fun i => FrameStep.root_not_binding ob.kind o _ _]
    obtain ⟨i, e', le, at', kind'⟩ := ObjectBirths.written (variedInv given).record begun
      (ReplayEntry.startUnborn given pre) look
    exact ((S.written ⟨ob.kind.root o, []⟩ (fun name => FrameStep.root_not_binding ob.kind o _ _)
      (fun cl mem => site.apart mem) (compared_of_born pre) i e' _ le at' kind'
      (noRelease at' kind' (.inl (by simp [ObjectBirths.rootWrite]))) rfl
      (ov_covers_refl _)).2 _ (ov_covers_refl _)).symm

/-- #1679. The paired release. -/
theorem released (held : SoloHeldObjectsLive)
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {u w u' : Machine P} {t : Strand P} {p : Place} {walk : Owned → List ObjId} {xs : List Pending}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w)
    (pos : ReplayAt c env b z varied v q current rest u w) (look : u.strand? z = some t)
    (active : t.completed = false) (hp : t.pending = .release p walk :: xs)
    (step : stepBy c env.solo u z = some u')
    (keep : Pending.replayed z u (.release p walk) = true) {s : Strand P} {ys : List Pending}
    (lookS : w.strand? b.starter.id = some s)
    (owes : s.pending = Pending.onStack b z (.release p walk) :: ys) :
    ∃ w', stepBy c env.solo w b.starter.id = some w' ∧ ReplayStorage b z v q current u' w' ∧
      ∃ t' s', u'.strand? z = some t' ∧ w'.strand? b.starter.id = some s' ∧
        s'.pending.filter (Pending.replayed z w') =
          (t'.pending.filter (Pending.replayed z u')).map (Pending.onStack b z) := by
  obtain ⟨t₀, look₀, running, _⟩ := pos.child
  obtain rfl : t = t₀ := Option.some.inj (look.symm.trans look₀)
  have R := running active
  obtain ⟨s₀, lookS₀, eqS, holdS, _, filterS⟩ := R.stack
  obtain rfl : s = s₀ := Option.some.inj (lookS.symm.trans lookS₀)
  obtain ⟨sK, lookK, _, holdK, roK⟩ := ReplayControl.keepsAt given path
  obtain rfl : s = sK := Option.some.inj (lookS.symm.trans lookK)
  have reachS : s.reach = current.reach := starterReach eqS holdK roK
  have holdT : t.reach.holding = current.reach.holding := by rw [← holdS, reachS]
  obtain ⟨t₂, look₂, record⟩ := ReplayControl.childAt given pos.begun
  obtain rfl : t = t₂ := Option.some.inj (look.symm.trans look₂)
  have sActive : s.completed = false := by
    have e : s.completed = current.completed := by rw [eqS]
    rw [e]
    exact given.input.running.2.2.2.1
  have inside : z <+: w.originOf b.starter.id := by
    have fr : s.frames = t.frames ++ rest := by rw [eqS]
    cases hf : t.frames with
    | nil => exact absurd hf (record.frames active)
    | cons g gs =>
      have org := (record.origins g (by rw [hf]; exact List.mem_cons_self)).1
      unfold Machine.originOf
      rw [lookS]
      simp only [Strand.origin, fr, hf, List.cons_append]
      exact org
  -- The two steps, and what the runs alone say of their machines.
  obtain ⟨birth, _⟩ := ReplayControl.starterBirth given
  have idY : b.starter.id = y := given.paused.id
  have soloW := ReplayControl.starterPath given path
  have F := ReplaySides.soloFacts given.facts birth given.ready.live soloW
  have defined : ∀ why, stepStrand c env.solo w b.starter.id ≠ .stop (.stuck why) := by
    rw [idY]
    exact F.defined
  obtain ⟨nn₂, e₂, hstepS, stepW⟩ := owedExists F.live lookS sActive owes defined
  obtain ⟨nn₁, e₁, hstep, rfl⟩ := ReplaySteps.pendingNext step look hp
  have hS : pendingStep w { s with steps := s.steps + 1, pending := ys } (.release (b.onStack z p) walk) =
      .next nn₂ e₂ := hstepS
  obtain ⟨_, birthZ, _, startsZ⟩ := ReplaySides.childBirth given
  obtain ⟨u₀, path₀, strand₀, _, _, objects₀, _⟩ :=
    ReplaySides.paired given.facts given.ready.wait.launch startsZ given.input.legal pos.begun
  have F₀ := ReplaySides.soloFacts given.facts birthZ given.ready.live path₀
  have look₀' : u₀.strand? z = some t := strand₀.trans look
  have objEq : ∀ k, u₀.obj? k = u.obj? k := fun k => by unfold Machine.obj?; rw [objects₀]
  have owesT : OtherStep.Owes u t := owesSame objEq (F₀.inv.owes t (List.mem_of_find?_eq_some look₀'))
  have owesW : OtherStep.Owes w s := F.inv.owes s (List.mem_of_find?_eq_some lookS)
  have begun₁ := ReplayControl.snoc pos.begun trivial step
  have path₁ := ReplayControl.snoc path inside stepW
  have invU : FrameStep.Inv u := FrameStep.inv_reaches pos.begun.reaches (variedInv given)
  have invU' : FrameStep.Inv (commit nn₁ e₁) := FrameStep.inv_reaches begun₁.reaches (variedInv given)
  have liveU := ReplaySides.childHeld held given pos.begun look active
  have liveW := ReplayControl.starterHeld held given path lookS sActive
  have V₀ := viewOf given pos.begun
  have S := pos.storage
  -- Each release by its parts.
  obtain ⟨m', pend, relU, eqU⟩ := releaseNext hstep
  obtain ⟨n', pend₂, relW, eqW⟩ := releaseNext hS
  obtain ⟨hv, store, getU, putU, storeU, walksU, strandsU, addsU⟩ := releaseParts relU
  obtain ⟨hv₂, store₂, getW, putW, storeW, walksW, strandsW, _⟩ := releaseParts relW
  obtain ⟨ev, kindEv, traceBase⟩ : ∃ ev : Event, ev.kind = .access { kind := .consume, place := p } ∧
      (({ u with store := store } : Machine P).emit
        ({ t with steps := t.steps + 1, pending := xs } : Strand P).id
        [.access { kind := .consume, place := p }]).trace.toList = u.trace.toList ++ [ev] := by
    refine ⟨_, ?_, PlaceFrame.emit_trace ({ u with store := store } : Machine P)
      ({ t with steps := t.steps + 1, pending := xs } : Strand P).id
      [.access { kind := .consume, place := p }] invU.record⟩
    rfl
  obtain ⟨es, traceEnds, silent⟩ := addsU
  -- The child's run makes this consumption at the machine's next index.
  have later := ReplaySides.grows
    (ReplayControl.remaining_next pos.remaining step given.input.complete) invU'
  obtain ⟨e, foundV, kindV⟩ : ∃ e : Event, v.trace[u.trace.size]? = some e ∧
      e.kind = .access { kind := .consume, place := p } := by
    obtain ⟨more, grown⟩ := later
    have tr : (commit nn₁ e₁).trace.toList = m'.trace.toList := by rw [eqU] <;> rfl
    rw [tr, traceEnds, traceBase] at grown
    refine ⟨ev, ?_, kindEv⟩
    rw [← Array.getElem?_toList, ← grown]
    simp
  have site : OnSite b z p :=
    V₀.seen e (drop_of_index V₀.after foundV) _ kindV
  -- What the child owes is admitted, or the root of an object of its subtree.
  have memX : Pending.release p walk ∈ t.pending := by rw [hp]; exact List.mem_cons_self
  have sub : ∀ o ∈ t.writes, o ∈ current.reach.holding := fun o ho => by
    rw [← holdT]
    exact ReplayPlaces.writesHeld ho
  have owed : ({ kind := .consume, place := p } : Access).admitted t.writes = true ∨
      ∃ o ob, z <+: o.1 ∧ u.obj? o = some ob ∧ ob.live = false ∧ ob.handles = 0 ∧
        p = ⟨ob.kind.root o, []⟩ := by
    rcases (show OtherStep.Clean u p ∨ (t.completed = false ∧
        ({ kind := .consume, place := p } : Access).admitted t.writes = true) from owesT _ memX) with
      ⟨o, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
    · refine .inr ⟨o, ob, ?_, hob, dead, zero, rfl⟩
      have r : (((u.cleanupObject? ⟨ob.kind.root o, []⟩).map fun o => z.isPrefixOf o.1).getD true) =
        true := keep
      rw [cleanup_clean hob dead zero] at r
      exact List.isPrefixOf_iff_prefix.mp r
    · exact .inl adm
  have value : w.store.get? (b.onStack z p) = u.store.get? p := by
    refine sameValue given pos.begun S site holdT foundV kindV ?_
    rcases owed with adm | ⟨o, ob, pre, hob, _, _, at'⟩
    · exact .inl adm
    · exact .inr ⟨o, ob, pre, hob, at'⟩
  have free : Free z current.reach.holding p.root := by
    rcases owed with adm | ⟨o, ob, pre, _, _, _, rfl⟩
    · exact free_of_consume adm sub
    · exact free_of_born pre
  have headW : Pending.replayed z w (Pending.onStack b z (.release p walk)) = true := by
    show (((w.cleanupObject? (b.onStack z p)).map fun o => z.isPrefixOf o.1).getD true) = true
    rcases owed with adm | ⟨o, ob, pre, hob, dead, zero, rfl⟩
    · have none : w.cleanupObject? (b.onStack z p) = none := by
        rcases placeCases site with ⟨i, cl, hi, _, stands⟩ | ⟨_, stands⟩
        · rw [stands]
          rcases targetRoots given cl (List.mem_of_getElem? hi) with ⟨a, name, root⟩ | ⟨o, ho, root⟩
          · exact cleanup_binding root
          · exact cleanup_live (.inl root) (liveW o (by rw [reachS]; exact ho))
        · rw [stands]
          exact cleanup_admitted adm (by rw [holdT, ← reachS]; exact liveW)
      rw [none]
      rfl
    · rw [onStack_plain b z fun i => FrameStep.root_not_binding ob.kind o _ _,
        cleanup_clean ((S.fresh o pre).1.trans hob) dead zero]
      exact List.isPrefixOf_iff_prefix.mpr pre
  -- The storage relation, by one paired edit.
  have sameObjs : SameObjects z u w := fun o pre => (S.fresh o pre).1
  obtain ⟨objs, queued⟩ := releasePaired (b := b) sameObjs value relU relW
  have lifeOf : ∀ {x x' : Machine P} {sid : StrandId} {r : Place} {ps : List Pending},
      release walk x sid r = .ok (x', ps) → OtherStep.Life x x' := by
    intro x x' sid r ps ok
    obtain ⟨_, _, _, _, _, _, _, _, mobjects, _, E, count, _, _⟩ := ReplayOwed.released ok
    exact lifeEnded mobjects E count
  have lifeU : OtherStep.Life u (commit nn₁ e₁) := by
    have life := lifeOf relU
    rw [eqU]
    exact fun o => life o
  have lifeW : OtherStep.Life w (commit nn₂ e₂) := by
    have life := lifeOf relW
    rw [eqW]
    exact fun o => life o
  have invW : FrameStep.Inv w := F.frame
  have stage : Stage b z v q current u w (commit nn₁ e₁) (commit nn₂ e₂) := by
    obtain ⟨es₀, L₀, tr₀, log₀, R₀⟩ := (Stage.start S invU.record).runs
    have edited := R₀.put (x := { kind := .consume, place := p }) (h := none) V₀.layout V₀.ahead site free
      (existsOfGet invU.bound getU) (existsOfGet invW.bound getW) rfl putU putW
    refine ⟨invU'.record, ⟨es₀ ++ ev :: es,
      L₀ ++ [{ kind := .consume, place := p }], ?_, ?_, ?_⟩, ?_⟩
    · have tr : (commit nn₁ e₁).trace.toList = m'.trace.toList := by rw [eqU] <;> rfl
      rw [tr, traceEnds, traceBase]
      have t0 : u.trace.toList = u.trace.toList ++ es₀ := tr₀
      have es0 : es₀ = [] := by simpa using t0
      rw [es0]
      simp
    · intro x
      rw [List.mem_append, List.mem_singleton]
      constructor
      · rintro (mem | rfl)
        · obtain ⟨e, he, kind⟩ := (log₀ x).mp mem
          exact ⟨e, List.mem_append_left _ he, kind⟩
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, kindEv⟩
      · rintro ⟨e, he, kind⟩
        rcases List.mem_append.mp he with he | he
        · exact .inl ((log₀ x).mpr ⟨e, he, kind⟩)
        · rcases List.mem_cons.mp he with rfl | he
          · injection kindEv.symm.trans kind with same
            exact .inr same.symm
          · exact absurd kind (silent e he x)
    · have a : (commit nn₁ e₁).store = store := by rw [eqU]; exact storeU
      have d : (commit nn₂ e₂).store = store₂ := by rw [eqW]; exact storeW
      rw [a, d]
      exact edited
    · intro o pre
      have a : ∀ i, (commit nn₁ e₁).obj? i = m'.obj? i := fun i => by rw [eqU] <;> rfl
      have d : ∀ i, (commit nn₂ e₂).obj? i = n'.obj? i := fun i => by rw [eqW] <;> rfl
      have a' : (commit nn₁ e₁).walks = u.walks := by rw [eqU]; exact walksU
      have d' : (commit nn₂ e₂).walks = w.walks := by rw [eqW]; exact walksW
      refine ⟨by rw [a, d]; exact objs o pre, ?_⟩
      have h := (S.fresh o pre).2
      unfold Machine.walk? at h ⊢
      rw [a', d']
      exact h
  have storage : ReplayStorage b z v q current (commit nn₁ e₁) (commit nn₂ e₂) :=
    stage.close V₀.after lifeU lifeW
  -- The queues.
  have setU : nn₁.strands = Strands.setL u.strands
      { t with steps := t.steps + 1, pending := pend ++ xs } := by
    rw [eqU, Strands.setStrand_strands, strandsU]
  have setW : nn₂.strands = Strands.setL w.strands
      { s with steps := s.steps + 1, pending := pend₂ ++ ys } := by
    rw [eqW, Strands.setStrand_strands, strandsW]
  have lookT := ReplaySteps.found (n := commit nn₁ e₁) look
    (by show t.id = _; exact Machine.strand?_id look) setU
  have lookW := ReplaySteps.found (n := commit nn₂ e₂) lookS
    (by show s.id = _; exact Machine.strand?_id lookS) setW
  have aliveU := ReplaySides.childHeld held given begun₁ lookT active
  have aliveW := ReplayControl.starterHeld held given path₁ lookW sActive
  have keptU : ∀ x ∈ xs, Pending.replayed z (commit nn₁ e₁) x = Pending.replayed z u x := fun x hx =>
    replayedKept owesT lifeU liveU aliveU x
      (by rw [hp]; exact List.mem_cons_of_mem _ hx)
  have keptW : ∀ x ∈ ys, Pending.replayed z (commit nn₂ e₂) x = Pending.replayed z w x := fun x hx =>
    replayedKept owesW lifeW liveW aliveW x
      (by rw [owes]; exact List.mem_cons_of_mem _ hx)
  have tails : ys.filter (Pending.replayed z w) =
      (xs.filter (Pending.replayed z u)).map (Pending.onStack b z) := by
    have f := filterS
    rw [owes, hp, ReplayPlaces.filterKeep headW, ReplayPlaces.filterKeep keep, List.map_cons] at f
    exact (List.cons.inj f).2
  refine ⟨commit nn₂ e₂, stepW, storage, _, _, lookT, lookW, ?_⟩
  show (pend₂ ++ ys).filter (Pending.replayed z (commit nn₂ e₂)) =
    ((pend ++ xs).filter (Pending.replayed z (commit nn₁ e₁))).map (Pending.onStack b z)
  rw [List.filter_append, List.filter_append, List.map_append, queued (commit nn₁ e₁) (commit nn₂ e₂),
    List.filter_congr keptW, List.filter_congr keptU, tails]

end

end ReplayRelease

/-- #1614, #1679. The release the child owes beside the starter's. -/
theorem memberReplayRelease : MemberReplayRelease := by
  intro held C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest given
    u w u' t p walk xs path pos look active hp step keep s ys lookS owes
  exact ReplayRelease.released held given path pos look active hp step keep lookS owes

/-- #1614. The cleanup steps either side owes. -/
theorem memberReplayCleanup : MemberReplayCleanup :=
  ReplayCleanup.memberReplayCleanup_of memberReplayRelease

end Kernel
