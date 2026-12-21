import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Store
import Whitefoot.ConcurrencyProof.ReplaySides

/-! # Store edits that keep the replay's storage relation (#1614)

The replay pairs a machine `u` of the child's run with a machine `w` of the
starter's (`ReplayStorage`). A step either strand owes edits the two
machines in one of four ways: an edit of an older object's root on one side
alone (`starterOlder`, `childOlder`); the same edit of an object born in the
child's subtree on both sides; the same edit of a place on the child's side
and of the place it stands for on the starter's; and the same drop of an
activation of the subtree on both sides. Each lemma states one kind of edit
over the two machines, without the step that makes it, and keeps the
relation.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayEdits

variable {P : Type}

/-! ## Agreement read at a root -/

theorem get?_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root) :
    s.get? p = t.get? p := by
  simp only [Store.get?, h]

theorem placeExists_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : s.placeExists p = t.placeExists p := by
  have get : ∀ path, s.get? ⟨p.root, path⟩ = t.get? ⟨p.root, path⟩ :=
    fun path => get?_of_root (p := ⟨p.root, path⟩) h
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
  exact (get?_of_root (p := ⟨p.root, path⟩) h).trans (a.2 _ cover)

theorem agrees_right {s t t' : Store} {p : Place} (h : t'.root? p.root = t.root? p.root)
    (e : t'.rootExists p.root = t.rootExists p.root) (a : PlaceAgrees s t p) :
    PlaceAgrees s t' p := by
  refine ⟨a.1.trans (placeExists_of_root h e).symm, ?_⟩
  rintro ⟨root, path⟩ cover
  have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
  subst he
  exact (a.2 _ cover).trans (get?_of_root (p := ⟨p.root, path⟩) h).symm

theorem projects_left {s s' t : Store} {p p' : Place} (h : s'.root? p.root = s.root? p.root)
    (e : s'.rootExists p.root = s.rootExists p.root) (a : PlaceProjects s p t p') :
    PlaceProjects s' p t p' :=
  ⟨(placeExists_of_root h e).trans a.1, fun path =>
    (get?_of_root (p := ⟨p.root, p.path ++ path⟩) h).trans (a.2 path)⟩

theorem projects_right {s t t' : Store} {p p' : Place} (h : t'.root? p'.root = t.root? p'.root)
    (e : t'.rootExists p'.root = t.rootExists p'.root) (a : PlaceProjects s p t p') :
    PlaceProjects s p t' p' :=
  ⟨a.1.trans (placeExists_of_root h e).symm, fun path =>
    (a.2 path).trans (get?_of_root (p := ⟨p'.root, p'.path ++ path⟩) h).symm⟩

theorem observe_of_root {s t : Store} {p : Place} (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : s.observe p = t.observe p := by
  simp only [Store.observe, placeExists_of_root h e, get?_of_root h]

/-- An event of a trace stays at its index in a longer one. -/
theorem trace_old {u u' : Machine P} {es : List Event} (trace : u'.trace.toList = u.trace.toList ++ es)
    {i : Nat} {e : Event} (h : u.trace[i]? = some e) : u'.trace[i]? = some e := by
  rw [← Array.getElem?_toList] at h ⊢
  rw [trace, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem rootExists_acts {s t : Store} (h : s.acts = t.acts) (r : Root) :
    s.rootExists r = t.rootExists r := by
  cases r <;> simp [Store.rootExists, h]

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

end ReplayEdits
end Kernel
