import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Store
import Whitefoot.ConcurrencyProof.ReplaySides

/-! # Store edits that keep the replay's storage relation (#1614)

The replay pairs a machine `u` of the child's run with a machine `w` of the
starter's (`ReplayStorage`). A step either strand owes edits the two
machines in one of four ways, and three are here: an edit of an older
object's root on one side alone (`starterOlder`, `childOlder`); the same end
of life of an object born in the child's subtree on both sides (`bothLife`);
and the same drop of an activation of the subtree on both sides
(`bothDrop`). Each lemma states one kind of edit over the two machines,
without the step that makes it, and keeps the relation. The fourth, the same
edit of a place on the child's side and of the place it stands for on the
starter's, is `Paired.put` in `ReplayKeep.lean`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayEdits

variable {P : Type}

/-! ## Agreement read at a root -/

theorem placeExists_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : s.placeExists p = t.placeExists p := by
  have get : ∀ path, s.get? ⟨p.root, path⟩ = t.get? ⟨p.root, path⟩ :=
    fun path => StateProof.get?_of_same_root ⟨p.root, path⟩ h
  simp only [Store.placeExists, Store.holds, e, get]

/-- Agreement at a place reads only what its root holds and whether the
root exists. -/
theorem agrees_left {s s' t : Store} {p : Place} (h : s'.root? p.root = s.root? p.root)
    (e : s'.rootExists p.root = s.rootExists p.root) (a : PlaceAgrees s t p) :
    PlaceAgrees s' t p := by
  refine ⟨(placeExists_of_root h e).trans a.1, ?_⟩
  rintro ⟨root, path⟩ cover
  have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
  subst he
  exact (StateProof.get?_of_same_root ⟨p.root, path⟩ h).trans (a.2 _ cover)

theorem agrees_right {s t t' : Store} {p : Place} (h : t'.root? p.root = t.root? p.root)
    (e : t'.rootExists p.root = t.rootExists p.root) (a : PlaceAgrees s t p) :
    PlaceAgrees s t' p := by
  refine ⟨a.1.trans (placeExists_of_root h e).symm, ?_⟩
  rintro ⟨root, path⟩ cover
  have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
  subst he
  exact (a.2 _ cover).trans (StateProof.get?_of_same_root ⟨p.root, path⟩ h).symm

theorem projects_left {s s' t : Store} {p p' : Place} (h : s'.root? p.root = s.root? p.root)
    (e : s'.rootExists p.root = s.rootExists p.root) (a : PlaceProjects s p t p') :
    PlaceProjects s' p t p' :=
  ⟨(placeExists_of_root h e).trans a.1, fun path =>
    (StateProof.get?_of_same_root ⟨p.root, p.path ++ path⟩ h).trans (a.2 path)⟩

theorem projects_right {s t t' : Store} {p p' : Place} (h : t'.root? p'.root = t.root? p'.root)
    (e : t'.rootExists p'.root = t.rootExists p'.root) (a : PlaceProjects s p t p') :
    PlaceProjects s p t' p' :=
  ⟨a.1.trans (placeExists_of_root h e).symm, fun path =>
    (a.2 path).trans (StateProof.get?_of_same_root ⟨p'.root, p'.path ++ path⟩ h).symm⟩

theorem observe_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : s.observe p = t.observe p := by
  simp only [Store.observe, placeExists_of_root h e, StateProof.get?_of_same_root _ h]

/-- An event of a trace stays at its index in a longer one. -/
theorem trace_old {u u' : Machine P} {es : List Event} (trace : u'.trace.toList = u.trace.toList ++ es)
    {i : Nat} {e : Event} (h : u.trace[i]? = some e) : u'.trace[i]? = some e :=
  at_longer ⟨es, trace.symm⟩ h

theorem rootExists_acts {s t : Store} (h : s.acts = t.acts) (r : Root) :
    s.rootExists r = t.rootExists r := by
  cases r <;> simp [Store.rootExists, h]

/-! ## The roots a drop ends -/

theorem rootExists_drop (s : Store) (act : ActId) {r : Root} (h : ∀ n, r ≠ .binding act n) :
    (s.dropActivation act).rootExists r = s.rootExists r := by
  cases r
  case binding a n =>
    have ne : a ≠ act := fun e => h n (by rw [e])
    show (s.dropActivation act).acts.contains a = s.acts.contains a
    cases hc : s.acts.contains a with
    | true => exact List.contains_iff_mem.mpr (FrameStep.mem_drop.mpr ⟨List.contains_iff_mem.mp hc, ne⟩)
    | false =>
      cases hd : (s.dropActivation act).acts.contains a with
      | false => rfl
      | true =>
        rw [List.contains_iff_mem.mpr (FrameStep.mem_drop.mp (List.contains_iff_mem.mp hd)).1] at hc
        cases hc
  all_goals rfl

theorem absentExists {s : Store} {act : ActId} (h : act ∉ s.acts) (n : String) :
    s.rootExists (.binding act n) = false := by
  show s.acts.contains act = false
  cases hc : s.acts.contains act with
  | false => rfl
  | true => exact absurd (List.contains_iff_mem.mp hc) h

theorem rootExists_dropped (s : Store) (act : ActId) (n : String) :
    (s.dropActivation act).rootExists (.binding act n) = false :=
  absentExists (fun h => (FrameStep.mem_drop.mp h).2 rfl) n

/-! ## What a comparison covers -/

theorem compared_mono {z : StrandId} {holding : List ObjId} {A B : ObjId → Prop} {r : Root}
    (h : ReplayCompared z holding A r) (ab : ∀ o, A o → B o) : ReplayCompared z holding B r := by
  cases r with
  | word o =>
    show z <+: o.1 ∨ B o
    exact (show z <+: o.1 ∨ A o from h).imp id (ab o)
  | _ => exact h

/-- The root of an object older than the replay of child `z`, outside
`holding`, of which `A` fails, is compared nowhere. -/
theorem notCompared {z : StrandId} {holding : List ObjId} {A : ObjId → Prop} {o : ObjId}
    {r : Root} (older : ¬ z <+: o.1) (out : o ∉ holding) (dead : ¬ A o)
    (root : r = .state o ∨ r = .frozen o ∨ r = .word o) : ¬ ReplayCompared z holding A r := by
  rcases root with rfl | rfl | rfl
  · intro h
    rcases (show z <+: o.1 ∨ o ∈ holding from h) with h | h
    · exact older h
    · exact out h
  · exact older
  · intro h
    rcases (show z <+: o.1 ∨ A o from h) with h | h
    · exact older h
    · exact dead h

/-! ## The trace -/

theorem footprint_grows {m u u' : Machine P} {es : List Event} {p : Place}
    (trace : u'.trace.toList = u.trace.toList ++ es) (acts : u'.store.acts = u.store.acts)
    (h : InFootprint m u p) : InFootprint m u' p := by
  rcases h with ⟨e, he, a, kind, writes, over⟩ | ⟨act, name, root, differ⟩
  · refine .inl ⟨e, ?_, a, kind, writes, over⟩
    unfold stepEvents at he ⊢
    have le : m.trace.size ≤ u.trace.toList.length ∨ u.trace.toList.length < m.trace.size := by omega
    rcases le with le | gt
    · rw [trace, List.drop_append_of_le_length le]
      exact List.mem_append_left _ he
    · rw [List.drop_eq_nil_of_le (Nat.le_of_lt gt)] at he
      cases he
  · exact .inr ⟨act, name, root, by rw [acts]; exact differ⟩

/-- The footprint grows as the trace does, where the activations of the
bindings at its root are kept. -/
theorem footprint_mono {m u u' : Machine P} {es : List Event} {p : Place}
    (trace : u'.trace.toList = u.trace.toList ++ es)
    (acts : ∀ a n, p.root = .binding a n → (a ∈ u'.store.acts ↔ a ∈ u.store.acts))
    (h : InFootprint m u p) : InFootprint m u' p := by
  rcases h with ⟨e, he, a, kind, writes, over⟩ | ⟨act, name, root, differ⟩
  · refine .inl ⟨e, ?_, a, kind, writes, over⟩
    unfold stepEvents at he ⊢
    have le : m.trace.size ≤ u.trace.toList.length ∨ u.trace.toList.length < m.trace.size := by omega
    rcases le with le | gt
    · rw [trace, List.drop_append_of_le_length le]
      exact List.mem_append_left _ he
    · rw [List.drop_eq_nil_of_le (Nat.le_of_lt gt)] at he
      cases he
  · exact .inr ⟨act, name, root, by rw [acts act name root]; exact differ⟩

theorem stepEvent {u u' : Machine P} {es : List Event} (trace : u'.trace.toList = u.trace.toList ++ es)
    {e : Event} (mem : e ∈ es) : e ∈ stepEvents u u' := by
  unfold stepEvents
  have len : u.trace.toList.length = u.trace.size := by simp
  rw [trace, ← len, List.drop_left]
  exact mem

/-! ## An older object's root on one side alone -/

/-- Each target of the site is a binding or the state of an object the
statement around the site holds. -/
def TargetRoots (b : MemberSite P) (holding : List ObjId) : Prop :=
  ∀ cl ∈ b.cells, (∃ a name, (b.starter.reached cl.cell).root = .binding a name) ∨
    ∃ o ∈ holding, (b.starter.reached cl.cell).root = .state o

/-- The roots an edit changes from `m` to `m'`: each is a root of an object
older than the replay of child `z`, outside `holding`, whose life has ended
at `m'`, and holds nothing there. -/
def OlderRoots (z : StrandId) (holding : List ObjId) (m m' : Machine P) : Prop :=
  ∀ r, m'.store.root? r ≠ m.store.root? r →
    m'.store.root? r = none ∧ ∃ o, ¬ z <+: o.1 ∧ o ∉ holding ∧ (m'.obj? o).all Obj.live = false ∧
      (r = .state o ∨ r = .frozen o ∨ r = .word o)

/-- What an edit of one side keeps: the activations, the records and walks
of the subtree's objects, and every object's end of life. -/
structure OneSide (z : StrandId) (m m' : Machine P) : Prop where
  acts : m'.store.acts = m.store.acts
  fresh : ∀ o, z <+: o.1 → m'.obj? o = m.obj? o ∧ m'.walk? o = m.walk? o
  alive : ∀ o, (m'.obj? o).all Obj.live = true → (m.obj? o).all Obj.live = true

/-- A root an edit of older roots changes is compared nowhere where the
compared objects live after it. -/
theorem kept {z : StrandId} {holding : List ObjId} {m m' : Machine P} (roots : OlderRoots z holding m m')
    {A : ObjId → Prop} {r : Root} (cmp : ReplayCompared z holding A r)
    (live : ∀ o, A o → (m'.obj? o).all Obj.live = true) : m'.store.root? r = m.store.root? r := by
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨_, o, older, out, dead, root⟩ := roots r ne
  refine notCompared older out (fun a => ?_) root cmp
  have alive := live o a
  rw [dead] at alive
  cases alive

/-- Such a root is no ordinary root the comparison covers. -/
theorem keptOrdinary {z : StrandId} {holding : List ObjId} {m m' : Machine P}
    (roots : OlderRoots z holding m m') {A : ObjId → Prop} {r : Root} (ord : OrdinaryRoot r)
    (cmp : ReplayCompared z holding A r) : m'.store.root? r = m.store.root? r := by
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨_, o, older, out, _, root⟩ := roots r ne
  rcases root with rfl | rfl | rfl
  · rcases (show z <+: o.1 ∨ o ∈ holding from cmp) with h | h
    · exact older h
    · exact out h
  · exact ord
  · exact ord

/-- Nor is it the word of an object still live after the edit. -/
theorem keptWord {z : StrandId} {holding : List ObjId} {m m' : Machine P}
    (roots : OlderRoots z holding m m') {o : ObjId} (live : (m'.obj? o).all Obj.live = true) :
    m'.store.root? (.word o) = m.store.root? (.word o) := by
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨_, o', _, _, dead, root⟩ := roots _ ne
  rcases root with h | h | h <;> cases h
  rw [dead] at live
  cases live

variable {b : MemberSite P} {z : StrandId} {v q : Machine P} {current : Strand P}

/-- The starter's cleanup of an older object, which the child does not owe. -/
theorem starterOlder {u w w' : Machine P} (S : ReplayStorage b z v q current u w)
    (targets : TargetRoots b current.reach.holding)
    (roots : OlderRoots z current.reach.holding w w') (side : OneSide z w w') :
    ReplayStorage b z v q current u w' := by
  have exists' : ∀ r, w'.store.rootExists r = w.store.rootExists r := rootExists_acts side.acts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i cl hi
    have mem : cl ∈ b.cells := List.mem_of_getElem? hi
    have keep : w'.store.root? (b.starter.reached cl.cell).root =
        w.store.root? (b.starter.reached cl.cell).root := by
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨_, o, _, out, _, root⟩ := roots _ ne
      rcases targets cl mem with ⟨a, name, hr⟩ | ⟨o', ho', hr⟩
      · rw [hr] at root
        rcases root with h | h | h <;> cases h
      · rw [hr] at root
        rcases root with h | h | h <;> cases h
        exact out ho'
    exact projects_left keep (exists' _) (S.copies i cl hi)
  · intro i e a le found kind rel copies cmp
    have keep := kept roots cmp (fun _ h => h.2)
    exact agrees_left keep (exists' _)
      (S.ahead i e a le found kind rel copies (compared_mono cmp fun o h => ⟨h.1, side.alive o h.2⟩))
  · intro p names apart cmp foot
    have keep := kept roots cmp (fun _ h => h)
    exact agrees_right keep (exists' _)
      (S.untouched p names apart (compared_mono cmp fun o h => side.alive o h) foot)
  · intro p names apart cmp i e a le found kind rel writes covers
    have keep := kept roots cmp (fun _ h => h.2)
    exact agrees_right keep (exists' _)
      (S.written p names apart (compared_mono cmp fun o h => ⟨h.1, side.alive o h.2⟩)
        i e a le found kind rel writes covers)
  · intro o pre
    obtain ⟨obj, walk⟩ := side.fresh o pre
    rw [obj, walk]
    exact S.fresh o pre
  · refine ⟨S.older.1, ?_⟩
    intro o x r h older out root stored pre
    by_cases same : w'.store.root? r = w.store.root? r
    · exact S.older.2 o x r h older out root (same.symm.trans stored) pre
    · rw [(roots r same).1] at stored
      cases stored
  · intro o older live
    exact (keptWord roots live).trans (S.words o older (side.alive o live))
  · intro p ord names apart cmp writes acts
    have keep := keptOrdinary roots ord cmp
    exact (S.observed p ord names apart cmp writes acts).trans (observe_of_root keep (exists' _)).symm

/-- The child's cleanup of an older object, which the starter does not owe:
the step appends events whose writes reach only the roots it changes, and
keeps every earlier release of an object's root one. -/
theorem childOlder {u u' w : Machine P} {es : List Event} (S : ReplayStorage b z v q current u w)
    (roots : OlderRoots z current.reach.holding u u') (side : OneSide z u u')
    (trace : u'.trace.toList = u.trace.toList ++ es)
    (events : ∀ e ∈ es, ∀ a, e.kind = .access a → a.writes = true →
      u'.store.root? a.place.root ≠ u.store.root? a.place.root)
    (release : ∀ i, u.objectReleaseAt i = true → u'.objectReleaseAt i = true) :
    ReplayStorage b z v q current u' w := by
  have exists' : ∀ r, u'.store.rootExists r = u.store.rootExists r := rootExists_acts side.acts
  have size : u.trace.size ≤ u'.trace.size := by
    have h := congrArg List.length trace
    simp only [Array.length_toList, List.length_append] at h
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i cl hi
    have keep : u'.store.root? (copyPlace (z, 0) i).root = u.store.root? (copyPlace (z, 0) i).root := by
      refine Classical.byContradiction fun ne => ?_
      obtain ⟨_, o, _, _, _, root⟩ := roots _ ne
      rcases root with h | h | h <;> cases h
    exact projects_right keep (exists' _) (S.copies i cl hi)
  · intro i e a le found kind rel copies cmp
    have keep := kept roots cmp (fun _ h => h.1)
    exact agrees_right keep (exists' _)
      (S.ahead i e a (Nat.le_trans size le) found kind rel copies
        (compared_mono cmp fun o h => ⟨side.alive o h.1, h.2⟩))
  · intro p names apart cmp foot
    exact S.untouched p names apart cmp (fun h => foot (footprint_grows trace side.acts h))
  · intro p names apart cmp i e a le found kind rel writes covers
    have keep := kept roots cmp (fun _ h => h.1)
    have he : p.root = a.place.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp covers).1
    rcases ReplaySides.traceAt trace found with ⟨_, old⟩ | ⟨_, new⟩
    · have before : u.objectReleaseAt i = false := by
        cases h : u.objectReleaseAt i with
        | false => rfl
        | true =>
          rw [release i h] at rel
          cases rel
      exact agrees_left keep (exists' _)
        (S.written p names apart (compared_mono cmp fun o h => ⟨side.alive o h.1, h.2⟩)
          i e a le old kind before writes covers)
    · rw [he] at keep
      exact absurd keep (events e new a kind writes)
  · intro o pre
    obtain ⟨obj, walk⟩ := side.fresh o pre
    rw [obj, walk]
    exact S.fresh o pre
  · refine ⟨?_, S.older.2⟩
    intro o x r h older out root stored pre
    by_cases same : u'.store.root? r = u.store.root? r
    · exact S.older.1 o x r h older out root (same.symm.trans stored) pre
    · rw [(roots r same).1] at stored
      cases stored
  · exact S.words
  · intro p ord names apart cmp writes acts
    refine S.observed p ord names apart cmp (fun i e a le found kind w => ?_) (fun act name root => ?_)
    · exact writes i e a le (trace_old trace found) kind w
    · rw [← side.acts]
      exact acts act name root

/-! ## The same edit on both sides -/

/-- The same drop on both sides of an activation `act` of the child's
subtree: no target is one of its bindings, it is not the child's first
where the site has a cell, and `q` holds it only if it is. The drop ends its
bindings on both sides and appends events that access nothing. -/
theorem bothDrop {u u' w w' : Machine P} {es : List Event} {act : ActId}
    (S : ReplayStorage b z v q current u w)
    (copiesKept : b.cells ≠ [] → act ≠ (z, 0))
    (entry : act ≠ (z, 0) → act ∉ q.store.acts ∧ ∀ n, q.store.root? (.binding act n) = none)
    (targets : ∀ cl ∈ b.cells, ∀ n, (b.starter.reached cl.cell).root ≠ .binding act n)
    (storeU : u'.store = u.store.dropActivation act) (storeW : w'.store = w.store.dropActivation act)
    (objU : ∀ o, u'.obj? o = u.obj? o) (objW : ∀ o, w'.obj? o = w.obj? o)
    (walkU : ∀ o, u'.walk? o = u.walk? o) (walkW : ∀ o, w'.walk? o = w.walk? o)
    (trace : u'.trace.toList = u.trace.toList ++ es) (events : ∀ e ∈ es, ∀ x, e.kind ≠ .access x)
    (release : ∀ i, u.objectReleaseAt i = true → u'.objectReleaseAt i = true) :
    ReplayStorage b z v q current u' w' := by
  have size : u.trace.size ≤ u'.trace.size := by
    have h := congrArg List.length trace
    simp only [Array.length_toList, List.length_append] at h
    omega
  have both : ∀ {r : Root}, (∀ n, r ≠ .binding act n) →
      (u'.store.root? r = u.store.root? r ∧ u'.store.rootExists r = u.store.rootExists r) ∧
      (w'.store.root? r = w.store.root? r ∧ w'.store.rootExists r = w.store.rootExists r) := by
    intro r h
    rw [storeU, storeW]
    exact ⟨⟨FrameStep.root?_drop_other _ _ h, rootExists_drop _ _ h⟩,
      ⟨FrameStep.root?_drop_other _ _ h, rootExists_drop _ _ h⟩⟩
  have goneU : ∀ n, u'.store.root? (.binding act n) = none ∧ u'.store.rootExists (.binding act n) = false :=
    fun n => by rw [storeU]; exact ⟨FrameStep.root?_drop_self _ _ _, rootExists_dropped _ _ _⟩
  have goneW : ∀ n, w'.store.root? (.binding act n) = none ∧ w'.store.rootExists (.binding act n) = false :=
    fun n => by rw [storeW]; exact ⟨FrameStep.root?_drop_self _ _ _, rootExists_dropped _ _ _⟩
  have liveU : ∀ o, (u'.obj? o).all Obj.live = true → (u.obj? o).all Obj.live = true :=
    fun o h => by rw [← objU]; exact h
  have liveW : ∀ o, (w'.obj? o).all Obj.live = true → (w.obj? o).all Obj.live = true :=
    fun o h => by rw [← objW]; exact h
  have actsU : ∀ a, a ≠ act → (a ∈ u'.store.acts ↔ a ∈ u.store.acts) := fun a ne => by
    rw [storeU, FrameStep.mem_drop]
    exact ⟨fun h => h.1, fun h => ⟨h, ne⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i cl hi
    have ne : act ≠ (z, 0) := copiesKept (fun e => by rw [e] at hi; simp at hi)
    have tgt := targets cl (List.mem_of_getElem? hi)
    have cpy : ∀ n, (copyPlace (z, 0) i).root ≠ .binding act n := by
      intro n h
      have h' : Root.binding (z, 0) (copyName i) = Root.binding act n := h
      exact ne (Root.binding.inj h').1.symm
    exact projects_right (both cpy).1.1 (both cpy).1.2
      (projects_left (both tgt).2.1 (both tgt).2.2 (S.copies i cl hi))
  · intro i e x le found kind rel copies cmp
    by_cases hb : ∃ n, x.place.root = .binding act n
    · obtain ⟨n, hr⟩ := hb
      exact PlaceFrame.by_root (by rw [hr, (goneW n).2, (goneU n).2]) (by rw [hr, (goneW n).1, (goneU n).1])
    · have away : ∀ n, x.place.root ≠ .binding act n := fun n h => hb ⟨n, h⟩
      exact agrees_right (both away).1.1 (both away).1.2 (agrees_left (both away).2.1 (both away).2.2
        (S.ahead i e x (Nat.le_trans size le) found kind rel copies
          (compared_mono cmp fun o h => ⟨liveU o h.1, liveW o h.2⟩)))
  · intro p names apart cmp foot
    by_cases hb : ∃ n, p.root = .binding act n
    · obtain ⟨n, hr⟩ := hb
      have ne : act ≠ (z, 0) := fun e => names n (by rw [hr, e])
      obtain ⟨notIn, none⟩ := entry ne
      exact PlaceFrame.by_root (by rw [hr, (goneW n).2, absentExists notIn]) (by rw [hr, none, (goneW n).1])
    · have away : ∀ n, p.root ≠ .binding act n := fun n h => hb ⟨n, h⟩
      refine agrees_right (both away).2.1 (both away).2.2
        (S.untouched p names apart (compared_mono cmp fun o h => liveW o h) fun h => foot ?_)
      refine footprint_mono trace (fun a n hr => actsU a fun e => away n (by rw [hr, e])) h
  · intro p names apart cmp i e x le found kind rel writes covers
    by_cases hb : ∃ n, p.root = .binding act n
    · obtain ⟨n, hr⟩ := hb
      exact PlaceFrame.by_root (by rw [hr, (goneU n).2, (goneW n).2]) (by rw [hr, (goneU n).1, (goneW n).1])
    · have away : ∀ n, p.root ≠ .binding act n := fun n h => hb ⟨n, h⟩
      rcases ReplaySides.traceAt trace found with ⟨_, old⟩ | ⟨_, new⟩
      · have before : u.objectReleaseAt i = false := by
          cases h : u.objectReleaseAt i with
          | false => rfl
          | true =>
            rw [release i h] at rel
            cases rel
        exact agrees_left (both away).1.1 (both away).1.2 (agrees_right (both away).2.1 (both away).2.2
          (S.written p names apart (compared_mono cmp fun o h => ⟨liveU o h.1, liveW o h.2⟩)
            i e x le old kind before writes covers))
      · exact absurd kind (events e new x)
  · intro o pre
    rw [objU, objW, walkU, walkW]
    exact S.fresh o pre
  · intro o x r h older out root stored pre
    have away : ∀ n, r ≠ .binding act n := by
      rcases root with rfl | rfl | rfl <;> intro n h <;> cases h
    rw [(both away).1.1] at stored
    exact S.older.1 o x r h older out root stored pre
  · intro o x r h older out root stored pre
    have away : ∀ n, r ≠ .binding act n := by
      rcases root with rfl | rfl | rfl <;> intro n h <;> cases h
    rw [(both away).2.1] at stored
    exact S.older.2 o x r h older out root stored pre
  · intro o older live
    have away : ∀ n, Root.word o ≠ .binding act n := fun n h => by cases h
    rw [(both away).2.1]
    exact S.words o older (liveW o live)
  · intro p ord names apart cmp writes acts
    by_cases hb : ∃ n, p.root = .binding act n
    · obtain ⟨n, hr⟩ := hb
      have ne : act ≠ (z, 0) := fun e => names n (by rw [hr, e])
      obtain ⟨notIn, none⟩ := entry ne
      exact observe_of_root (by rw [hr, none, (goneW n).1]) (by rw [hr, (goneW n).2, absentExists notIn])
    · have away : ∀ n, p.root ≠ .binding act n := fun n h => hb ⟨n, h⟩
      refine (S.observed p ord names apart cmp
        (fun i e x le found kind wr => writes i e x le (trace_old trace found) kind wr) ?_).trans
        (observe_of_root (both away).2.1 (both away).2.2).symm
      intro a n hr
      exact (acts a n hr).trans (actsU a fun e => away n (by rw [hr, e]))

/-- The same end of life on both sides of an object born in the child's
subtree: its two records, equal before, change alike, every other object
keeps its record, the stores do not change, and the events access nothing. -/
theorem bothLife {u u' w w' : Machine P} {es : List Event} {o : ObjId}
    (S : ReplayStorage b z v q current u w) (pre : z <+: o.1)
    (storeU : u'.store = u.store) (storeW : w'.store = w.store)
    (objU : ∀ k, k ≠ o → u'.obj? k = u.obj? k) (objW : ∀ k, k ≠ o → w'.obj? k = w.obj? k)
    (same : w'.obj? o = u'.obj? o)
    (liveU : ∀ k, (u'.obj? k).all Obj.live = true → (u.obj? k).all Obj.live = true)
    (liveW : ∀ k, (w'.obj? k).all Obj.live = true → (w.obj? k).all Obj.live = true)
    (walkU : ∀ k, u'.walk? k = u.walk? k) (walkW : ∀ k, w'.walk? k = w.walk? k)
    (trace : u'.trace.toList = u.trace.toList ++ es) (events : ∀ e ∈ es, ∀ x, e.kind ≠ .access x)
    (release : ∀ i, u.objectReleaseAt i = true → u'.objectReleaseAt i = true) :
    ReplayStorage b z v q current u' w' := by
  have size : u.trace.size ≤ u'.trace.size := by
    have h := congrArg List.length trace
    simp only [Array.length_toList, List.length_append] at h
    omega
  have acts : u'.store.acts = u.store.acts := by rw [storeU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i cl hi
    rw [storeU, storeW]
    exact S.copies i cl hi
  · intro i e x le found kind rel copies cmp
    rw [storeU, storeW]
    exact S.ahead i e x (Nat.le_trans size le) found kind rel copies
      (compared_mono cmp fun k h => ⟨liveU k h.1, liveW k h.2⟩)
  · intro p names apart cmp foot
    rw [storeW]
    exact S.untouched p names apart (compared_mono cmp fun k h => liveW k h)
      fun h => foot (footprint_grows trace acts h)
  · intro p names apart cmp i e x le found kind rel writes covers
    rw [storeU, storeW]
    rcases ReplaySides.traceAt trace found with ⟨_, old⟩ | ⟨_, new⟩
    · have before : u.objectReleaseAt i = false := by
        cases h : u.objectReleaseAt i with
        | false => rfl
        | true =>
          rw [release i h] at rel
          cases rel
      exact S.written p names apart (compared_mono cmp fun k h => ⟨liveU k h.1, liveW k h.2⟩)
        i e x le old kind before writes covers
    · exact absurd kind (events e new x)
  · intro k pre'
    rw [walkU, walkW]
    by_cases hk : k = o
    · subst hk
      exact ⟨same, (S.fresh k pre').2⟩
    · rw [objU k hk, objW k hk]
      exact S.fresh k pre'
  · rw [storeU, storeW]
    exact S.older
  · intro k older live
    rw [storeW]
    exact S.words k older (liveW k live)
  · intro p ord names apart cmp writes acts'
    rw [storeW]
    refine S.observed p ord names apart cmp
      (fun i e x le found kind wr => writes i e x le (trace_old trace found) kind wr) ?_
    intro a n hr
    rw [← acts]
    exact acts' a n hr

end ReplayEdits

theorem bindArgs_exists_other (s : Store) (act : ActId) (args : List (String × Held)) {r : Root}
    (other : ∀ n, r ≠ .binding act n) : (bindArgs s act args).rootExists r = s.rootExists r := by
  cases r with
  | binding x n =>
    have ne : x ≠ act := fun e => other n (by rw [e])
    show (bindArgs s act args).acts.contains x = s.acts.contains x
    rw [(FrameStep.bindArgs_roots s act args).1, List.contains_cons]
    simp [ne]
  | _ => rfl

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.ReplayEdits
export Kernel.FrameStep (get?_of_root)

theorem agrees_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : PlaceAgrees s t p := by
  intros; apply @Kernel.PlaceFrame.by_root <;> assumption
end Kernel.ReplayEdits
