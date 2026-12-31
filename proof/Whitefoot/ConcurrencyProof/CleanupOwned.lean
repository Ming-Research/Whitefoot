module

public import Whitefoot.ConcurrencyProof.HandleSources
public import Whitefoot.ConcurrencyProof.RootChanges
public import Whitefoot.OwnProofs.ObjectWalks

/-! # The cleanup of frozen objects and words ends the handles their values hold

`FrozenHoldsNoShared` and `CleanupOwned` (`Concurrency.lean`) of every machine
an execution reaches, over any code, from what the rows and the inputs do with
handles (`HandlesNotMade`, `CreationsListHandles`, `RowsStayLocalIn`) and, for
live handles, from the count of handles at the machines passed.

`Own` is what holds of one frozen object or word. Its creation gives a value
and a walk that lists the value's handles. A claim puts a value without
handles in a word, and no other row and no control changes either root
(`RootChanges.lean`). The last end of a handle queues the object's end of
life, that end of life queues the one release of the root, at the head of the
queue of the strand that took it, and only that release empties the root.
`Sound` says so of all objects at once, and `Sound.step` carries it over a
step of any source. The handles of a frozen value were stored before the
creation, so the objects they name have a record then, whose kind never
changes: none of them is shared later.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's premises on handles.
-/

@[expose] public section


namespace Kernel
namespace OwnedCleanup

open HandleCount (Unique put_count set_count unique_set put_root_value heldCount)
open HeldLive (Alive)
open ObjectPlaces (Target)
open RootChanges
open HandleSources (Standing Only)
open Strands (setL mem_setL)

variable {C P : Type} {o : ObjId} {m n u v : Machine P} {k : ObjKind} {walk : Owned → List ObjId}

/-! ## A claim of a word -/

/-- An owned value that holds no handle. -/
def Plain (h : Held) : Prop := ∃ w, h = .owned w ∧ w.handles = []

/-- A value without handles put in a part of a value without handles. -/
theorem claimed {s t : Store} {p : Place} {w : Owned} (unique : Unique s)
    (plain : ∀ h, s.root? p.root = some h → Plain h) (free : w.handles = [])
    (put : s.put p (some (.owned w)) = some t) :
    ∃ x, t.root? p.root = some (.owned x) ∧ x.handles = [] := by
  have shape : ∃ x, t.root? p.root = some (.owned x) := by
    have raw := put
    unfold Store.put at raw
    split at raw
    · cases raw
      exact ⟨w, Store.root?_setRoot_self _ _ _⟩
    · split at raw <;> first
        | contradiction
        | (obtain ⟨x, _, eq⟩ := rel_map_some raw
           exact ⟨x, by rw [← eq]; exact Store.root?_setRoot_self _ _ _⟩)
  obtain ⟨x, root⟩ := shape
  refine ⟨x, root, List.eq_nil_iff_forall_not_mem.mpr fun o mem => ?_⟩
  obtain ⟨nv, eq, _⟩ := put_root_value put
  have here : nv = some (.owned x) := by
    rw [eq, Store.root?_setRoot_self] at root
    exact root
  have lower := put_count unique put o
  have upper := set_count unique p.root nv o
  rw [← eq, here] at upper
  have old : heldCount o (s.root? p.root) = 0 := HandleSources.heldCount_zero fun h at_ => by
    obtain ⟨w₀, rfl, none_⟩ := plain h at_
    simp [Held.handleList, none_]
  have new : heldCount o (some (.owned x)) = x.handles.count o := rfl
  have given : heldCount o (some (.owned w)) = 0 := by
    show w.handles.count o = 0
    rw [free]
    rfl
  have pos := List.count_pos_iff.mpr mem
  omega

/-- What a row whose records are valid leaves of a frozen root or a word: the
root as it was, or a word that held a value and now holds one without
handles. -/
theorem row_root {r : Root} (target : Target o r) (reach : StrandReach) (act : ActId) (row : Row P)
    {s t s₀ : Store} {acc evs : List RowEvent} {ctl : Control P} (unique : Unique s)
    (run : execRow reach row s acc = .ok t evs ctl)
    (valid : ∀ e ∈ evs, RowEvent.validOrigin s₀ act e = true)
    (plain : r = .word o → ∀ h, s.root? r = some h → Plain h) :
    t.root? r = s.root? r ∨
      (r = .word o ∧ s.root? r ≠ none ∧ ∃ w, t.root? r = some (.owned w) ∧ w.handles = []) := by
  have kept : ∀ {s s' : Store} {p : Place} {w : Option Held}, Unique s → s.put p w = some s' → Unique s' := by
    intro s s' p w h put
    obtain ⟨_, eq, _⟩ := put_root_value put
    rw [eq]
    exact unique_set h _ _
  induction row generalizing s acc with
  | outside => simp [execRow] at run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    exact .inl (by rw [run.1])
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ unique run plain
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have eq := root_put put (target.other (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    have next := ih _ (kept unique put) run (by rw [eq]; exact plain)
    rw [eq] at next
    exact next
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have eq := root_put put (target.other (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    have next := ih (kept unique put) run (by rw [eq]; exact plain)
    rw [eq] at next
    exact next
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok get
    split at run
    · exact ih _ unique run plain
    · rename_i new _
      split at run <;> try contradiction
      rename_i store put
      by_cases atRoot : r = (p.redirectBy reach.redirect).root
      · have word : r = .word o := by
          rcases target with frozen | word
          · simp [Access.defined, Access.admitted, ← atRoot, frozen] at ok
          · exact word
        obtain ⟨more, eq⟩ := own_execRow_extends reach (k old) _ _ _ _ _ run
        have origin := valid (.access ⟨.write, p.redirectBy reach.redirect, true, false, []⟩ (some new))
          (by rw [eq]; simp)
        obtain ⟨w, rfl, free⟩ : Plain new := by
          simp only [RowEvent.validOrigin, ← atRoot, word] at origin
          cases new with
          | owned w => exact ⟨w, rfl, by simpa using origin⟩
          | ref | range => simp at origin
        have present : s.root? r ≠ none := fun none_ => by
          rw [atRoot] at none_
          rw [FrameStep.get?_of_root?_none none_] at get
          cases get
        obtain ⟨x, root, none_⟩ := claimed unique (fun h at_ => plain word h (by rw [atRoot]; exact at_)) free put
        rw [← atRoot] at root
        rcases ih _ (kept unique put) run (fun _ h at_ => by
          rw [root] at at_
          cases at_
          exact ⟨x, rfl, none_⟩) with same | ⟨_, _, now⟩
        · exact .inr ⟨word, present, x, same.trans root, none_⟩
        · exact .inr ⟨word, present, now⟩
      · have eq := root_put put atRoot
        have next := ih _ (kept unique put) run (by rw [eq]; exact plain)
        rw [eq] at next
        exact next

/-! ## One object -/

/-- The queue has a release of root `r`. -/
def Owes (r : Root) (ps : List Pending) : Prop := ∃ p w, Pending.release p w ∈ ps ∧ p.root = r

/-- Walk `walk` lists the handles of `v`, the value of an object of kind `k`:
a frozen value holds none of a shared object, and a word none at all. -/
structure Good (m : Machine P) (k : ObjKind) (walk : Owned → List ObjId) (v : Owned) : Prop where
  lists : (walk v).Perm v.handles
  frozen : k = .frozen → ∀ x ∈ v.handles, ∃ q, KindIs m x q ∧ q ≠ .shared
  word : k = .word → v.handles = [] ∧ ∀ w : Owned, w.handles = [] → walk w = []

theorem Good.later {w : Owned} (h : Good m k walk w) (kinds : ∀ x q, KindIs m x q → KindIs n x q) :
    Good n k walk w :=
  ⟨h.lists, fun f x mem => by
    obtain ⟨q, kind, ne⟩ := h.frozen f x mem
    exact ⟨q, kinds x q kind, ne⟩, h.word⟩

/-- What holds of an object `o` of kind `k`, frozen or a word, whose creation
gave `walk`: its root's value has the handles the walk lists, the root holds a
value while the object lives and until the release of the root, and that
release is owed by one strand at most, next, with this walk. -/
structure Own (m : Machine P) (o : ObjId) (k : ObjKind) (walk : Owned → List ObjId) : Prop where
  known : KindIs m o k
  gives : m.walk? o = some walk
  value : ∀ h, m.store.root? (k.root o) = some h → ∃ w, h = .owned w ∧ Good m k walk w
  present : Alive m o → m.store.root? (k.root o) ≠ none
  queued : ∀ t ∈ m.strands, Owes (k.root o) t.pending → m.store.root? (k.root o) ≠ none ∧
    ∃ rest, t.pending = .release ⟨k.root o, []⟩ walk :: rest ∧ ¬ Owes (k.root o) rest
  single : ∀ t ∈ m.strands, ∀ t' ∈ m.strands, Owes (k.root o) t.pending → Owes (k.root o) t'.pending →
    t.id = t'.id

theorem fair_none {ps : List Pending} (fair : RootChanges.Fair o m ps) (ne : k ≠ .shared) :
    ¬ Owes (k.root o) ps := by
  rintro ⟨p, w, mem, at_⟩
  exact fair.other p w mem (at_ ▸ target_root ne)

/-- What a change that leaves the root and the walk, and queues no release of
the root, keeps. -/
theorem Own.shift (own : Own m o k walk) (kinds : ∀ x q, KindIs m x q → KindIs n x q)
    (root : n.store.root? (k.root o) = m.store.root? (k.root o)) (same : n.walk? o = m.walk? o)
    (alive : Alive n o → Alive m o)
    (queue : ∀ t ∈ n.strands, (∃ t₀ ∈ m.strands, t₀.id = t.id ∧ t₀.pending = t.pending) ∨
      ¬ Owes (k.root o) t.pending) : Own n o k walk := by
  refine ⟨kinds _ _ own.known, same.trans own.gives, fun h at_ => ?_, fun live => ?_, fun t ht owes => ?_,
    fun t ht t' ht' owes owes' => ?_⟩
  · obtain ⟨w, eq, good⟩ := own.value h (root.symm.trans at_)
    exact ⟨w, eq, good.later kinds⟩
  · rw [root]
    exact own.present (alive live)
  · rcases queue t ht with ⟨t₀, mem, _, eq⟩ | none_
    · rw [← eq] at owes ⊢
      rw [root]
      exact own.queued t₀ mem owes
    · exact absurd owes none_
  · rcases queue t ht with ⟨t₀, mem, id, eq⟩ | none_
    · rcases queue t' ht' with ⟨t₁, mem₁, id₁, eq₁⟩ | none_
      · rw [← id, ← id₁]
        exact own.single t₀ mem t₁ mem₁ (by rw [eq]; exact owes) (by rw [eq₁]; exact owes')
      · exact absurd owes' none_
    · exact absurd owes none_

/-- What the row of a step keeps. -/
theorem Own.row (own : Own u o k walk) (ne : k ≠ .shared) (unique : Unique u.store) {reach : StrandReach}
    {act : ActId} {row : Row P} {t s₀ : Store} {evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row u.store [] = .ok t evs ctl)
    (valid : ∀ e ∈ evs, RowEvent.validOrigin s₀ act e = true) :
    Own ({ u with store := t } : Machine P) o k walk := by
  have word : ∀ {k' : ObjKind}, k'.root o = .word o → k' = .word := by
    intro k' h
    cases k' <;> simp [ObjKind.root] at h ⊢
  rcases row_root (target_root ne) reach act row unique run valid (fun h x at_ => by
    obtain ⟨w, eq, good⟩ := own.value x at_
    exact ⟨w, eq, (good.word (word h)).1⟩) with eq | ⟨isWord, present, w, root, free⟩
  · exact own.shift (fun _ _ h => h) eq rfl (fun h => h) fun t ht => .inl ⟨t, ht, rfl, rfl⟩
  · have some_ : ({ u with store := t } : Machine P).store.root? (k.root o) ≠ none := by
      show t.root? _ ≠ none
      rw [root]
      simp
    refine ⟨own.known, own.gives, fun h at_ => ?_, fun _ => some_, fun x hx owes =>
      ⟨some_, (own.queued x hx owes).2⟩, own.single⟩
    cases root.symm.trans at_
    obtain ⟨h₀, at₀⟩ := Option.ne_none_iff_exists'.mp present
    obtain ⟨_, _, good⟩ := own.value h₀ at₀
    have none_ := (good.word (word isWord)).2
    exact ⟨w, rfl, by rw [none_ w free, free], fun f => absurd ((word isWord).symm.trans f) (by simp),
      fun _ => ⟨free, none_⟩⟩

/-! ## All objects -/

/-- What holds of every object at once: an end of life that gives a state to a
close is of a shared object, a frozen root or a word not of its object's kind
holds nothing, and `Own` of each frozen object and word. -/
structure Sound (m : Machine P) : Prop where
  receivers : ∀ t ∈ m.strands, ∀ x d, Pending.endOfLife x (some d) ∈ t.pending → KindIs m x .shared
  lone : ∀ o k, KindIs m o k → ∀ r, Target o r → r ≠ k.root o → m.store.root? r = none
  own : ∀ o k, KindIs m o k → k ≠ .shared → ∃ walk, Own m o k walk

theorem kind_unique {k' : ObjKind} (h : KindIs m o k) (g : KindIs m o k') : k = k' := by
  obtain ⟨a, look, rfl⟩ := h
  obtain ⟨b, look', rfl⟩ := g
  cases look.symm.trans look'
  rfl

theorem kind_some (h : KindIs m o k) : m.obj? o ≠ none := by
  obtain ⟨a, look, _⟩ := h
  rw [look]
  simp

theorem kind_of_some (h : m.obj? o ≠ none) : ∃ k, KindIs m o k := by
  obtain ⟨ob, look⟩ := Option.ne_none_iff_exists'.mp h
  exact ⟨ob.kind, ob, look, rfl⟩

section
variable [Code C P] {c : C} {env : Env}

/-- A live object's root is in no queue of releases. -/
theorem quiet_alive (path : Reaches c env (Machine.start c) u) (ne : k ≠ .shared) (alive : Alive u o) :
    ∀ t ∈ u.strands, ¬ Owes (k.root o) t.pending := by
  rintro t ht ⟨p, w, mem, at_⟩
  have valid := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) path).2 o (k.root o) (target_root ne)
  have dead := (valid.threads t ht).2.1 _ mem at_.symm
  obtain ⟨ob, look, live⟩ := alive
  simp [ObjectPlaces.life, look, live] at dead

/-- What a step whose machine part `Follow` covers keeps: from the machine
before the step, with the store its row leaves, to the machine after it. -/
theorem Sound.through (h : Sound u) (path : Reaches c env (Machine.start c) u)
    (dead : OtherStep.DeadStays u v)
    (parts : ∀ o : ObjId, ∃ (t : Store) (b : Machine P) (Made : ObjKind → (Owned → List ObjId) → Owned → Prop),
      Keeps o ({ u with store := t } : Machine P) b ∧ RootChanges.Follow Made o b v ∧
      (∀ k w, k ≠ .shared → Own u o k w → Own ({ u with store := t } : Machine P) o k w) ∧
      (∀ r, Target o r → u.store.root? r = none → t.root? r = none) ∧
      ∀ k w x, k ≠ .shared → Made k w x → Good u k w x) : Sound v := by
  have base : ∀ o : ObjId, Base o u v := fun o => by
    obtain ⟨t, b, _, keep, follow, _⟩ := parts o
    exact (show Base o u b from ⟨keep.kinds, keep.count, keep.queue⟩).trans follow.base
  refine ⟨fun t ht x d mem => ?_, fun o k kind r target ne => ?_, fun o k kind ne => ?_⟩
  · rcases (base x).queue t ht with ⟨t₀, mem₀, _, eq⟩ | fair
    · exact (base x).kinds _ _ (h.receivers t₀ mem₀ x d (by rw [eq]; exact mem))
    · exact fair.close x d mem
  · obtain ⟨t, b, Made, keep, follow, _, empty, _⟩ := parts o
    by_cases gone : u.obj? o = none
    · have roots := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) path).1 o
        ((ObjectPlaces.life_none u o).mpr gone)
      have none_ : u.store.root? r = none := by
        rcases target with rfl | rfl
        · exact roots.1
        · exact roots.2
      rcases follow.new (keep.absent gone) with ⟨absent, _⟩ | ⟨k', w, x, _, kind', _, _, others⟩
      · exact absurd absent (kind_some kind)
      · cases kind_unique kind kind'
        exact ((others r target ne).trans (keep.root r target)).trans (empty r target none_)
    · obtain ⟨k', was⟩ := kind_of_some gone
      cases kind_unique kind ((base o).kinds _ _ was)
      have there : b.obj? o ≠ none := kind_some (keep.kinds _ _ was)
      exact (((follow.old there).1 r target).trans (keep.root r target)).trans
        (empty r target (h.lone o _ was r target ne))
  · obtain ⟨t, b, Made, keep, follow, row, _, made⟩ := parts o
    have queue : ∀ x ∈ v.strands, (∃ t₀ ∈ u.strands, t₀.id = x.id ∧ t₀.pending = x.pending) ∨
        ¬ Owes (k.root o) x.pending := fun x hx =>
      ((base o).queue x hx).imp id fun fair => fair_none fair ne
    by_cases gone : u.obj? o = none
    · rcases follow.new (keep.absent gone) with ⟨absent, _⟩ | ⟨k', w, x, isMade, kind', walk, root, _⟩
      · exact absurd absent (kind_some kind)
      · cases kind_unique kind kind'
        have none_ : ∀ x ∈ v.strands, ¬ Owes (k.root o) x.pending := fun x hx owes => by
          rcases queue x hx with ⟨t₀, mem, _, eq⟩ | none_
          · rw [← eq] at owes
            obtain ⟨p, w, mem', at_⟩ := owes
            have valid := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) path).2 o (k.root o) (target_root ne)
            have dead := (valid.threads t₀ mem).2.1 _ mem' at_.symm
            simp [ObjectPlaces.life, gone] at dead
          · exact none_ owes
        refine ⟨w, kind, walk, fun h at_ => ?_, fun _ => ?_, fun x hx owes => absurd owes (none_ x hx),
          fun x hx _ _ owes _ => absurd owes (none_ x hx)⟩
        · cases (root ne).symm.trans at_
          exact ⟨x, rfl, (made k w x ne isMade).later (base o).kinds⟩
        · rw [root ne]
          simp
    · obtain ⟨k', was⟩ := kind_of_some gone
      cases kind_unique kind ((base o).kinds _ _ was)
      obtain ⟨w, own⟩ := h.own o _ was ne
      have there : b.obj? o ≠ none := kind_some (keep.kinds _ _ was)
      refine ⟨w, (row _ w ne own).shift (base o).kinds ?_ ?_ ?_ queue⟩
      · exact ((follow.old there).1 _ (target_root ne)).trans (keep.root _ (target_root ne))
      · exact (follow.old there).2.trans keep.walk
      · intro live
        obtain ⟨ob, look, alive⟩ := live
        obtain ⟨ob', look', _⟩ := was
        refine ⟨ob', look', ?_⟩
        cases l : ob'.live with
        | true => rfl
        | false =>
          obtain ⟨b', hb, no⟩ := dead o ob' look' l
          rw [look] at hb
          cases hb
          rw [alive] at no
          cases no

/-! ## A step a strand owes -/

/-- An end of life that gives the state to a close. -/
theorem life_some {s : StrandId} {z : ObjId} {d : Place} {pend : List Pending}
    (h : endOfLife m s z (some d) = .ok (n, pend)) :
    ∃ ob, ∃ state : Held, m.obj? z = some ob ∧ pend = [] ∧
      (m.store.setRoot (ob.kind.root z) none).put d (some state.received) = some n.store ∧ n.walks = m.walks ∧
      n.strands = m.strands ∧ ∀ x q, KindIs m x q → KindIs n x q := by
  simp only [endOfLife] at h
  split at h <;> try contradiction
  rename_i ob found
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i state _
  split at h <;> try contradiction
  rename_i store put
  cases h
  rw [Machine.emit_store] at put
  refine ⟨ob, state, found, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Machine.emit_store]
    exact put
  · rw [ReplayOwed.emit_walks]
    exact ReplayOwed.emit_walks _ _ _
  · rw [Machine.emit_strands]
    exact Machine.emit_strands _ _ _
  · intro x q kind
    have first : KindIs ((m.setObj z { ob with live := false }).emit s [.endOfLife z true]) x q :=
      (Keeps.emitted (Keeps.object (o := x) found (v := { ob with live := false }) rfl) _ _).kinds x q kind
    obtain ⟨b, look, e⟩ := first
    exact ⟨b, (ReplayOwed.emit_obj _ _ _ _).trans look, e⟩

/-- What a step a strand owes does: the strand's new queue `new` in front of
the rest, the objects' kinds and walks as they were, and each frozen root and
word as it was, but the one the step releases. -/
theorem owed_parts {x : Strand P} {s : StrandId} {p : Pending} {rest : List Pending} {es : List Effect}
    {st : Strand P} (h : Sound u) (path : Reaches c env (Machine.start c) u) (look : u.strand? s = some x)
    (owed : x.pending = p :: rest) (id : st.id = s) (after : st.pending = rest)
    (step : pendingStep u st p = .next n es) :
    ∃ (X : Strand P) (new : List Pending), n.strands = setL u.strands X ∧ X.id = s ∧ X.pending = new ++ rest ∧
      n.walks = u.walks ∧ (∀ x q, KindIs u x q → KindIs n x q) ∧
      (∀ x d, Pending.endOfLife x (some d) ∉ new) ∧
      (∀ (o : ObjId) (r : Root), Target o r → n.store.root? r = u.store.root? r ∨
        ∃ q w, p = .release q w ∧ q.root = r ∧ u.store.root? r ≠ none ∧
          (q.path = [] → n.store.root? r = none)) ∧
      ((∀ q w, Pending.release q w ∉ new) ∨ ∃ z ob w, p = .endOfLife z none ∧ u.obj? z = some ob ∧
        ob.live = true ∧ u.walk? z = some w ∧ new = [.release ⟨ob.kind.root z, []⟩ w]) := by
  have mem : x ∈ u.strands := (Strands.strandAt_some look).1
  cases p with
  | release q w =>
    simp only [pendingStep] at step
    split at step
    · rename_i m' pend rel
      cases step
      obtain ⟨held, store, mid, get, put, mstore, mwalks, mstrands, mobjects, _, E, _, _, _⟩ :=
        ReplayOwed.released rel
      refine ⟨{ st with pending := pend ++ st.pending }, pend, ?_, id, by rw [after],
        E.walks.trans mwalks, ?_, ?_, ?_, .inl ?_⟩
      · rw [Strands.setStrand_strands, E.strands, mstrands]
      · rintro z k ⟨ob, found, kind⟩
        have same := E.kinds z
        have old : mid.obj? z = u.obj? z := by
          unfold Machine.obj?
          rw [mobjects]
        rw [old, found] at same
        cases now : m'.obj? z with
        | none =>
          rw [now] at same
          cases same
        | some b =>
          rw [now] at same
          exact ⟨b, now, (Option.some.inj same).trans kind⟩
      · intro z d has
        obtain ⟨_, _, eq⟩ := E.queued _ has
        cases eq
      · intro o r target
        have stored : m'.store = store := E.store.trans mstore
        show m'.store.root? r = _ ∨ _
        rw [stored]
        by_cases at_ : r = q.root
        · refine .inr ⟨q, w, rfl, at_.symm, fun none_ => ?_, fun whole => ?_⟩
          · rw [at_] at none_
            rw [FrameStep.get?_of_root?_none none_] at get
            cases get
          · show m'.store.root? r = none
            rw [stored]
            obtain ⟨r', path'⟩ := q
            cases whole
            cases put
            rw [at_]
            exact Store.root?_setRoot_self _ _ _
        · exact .inl (root_put put at_)
      · intro q w has
        obtain ⟨_, _, eq⟩ := E.queued _ has
        cases eq
    · cases step
  | endOfLife z d =>
    simp only [pendingStep] at step
    split at step
    · rename_i m' pend life
      cases step
      cases d with
      | none =>
        obtain ⟨ob, w, found, live, hw, rfl, store, walks, strands, others, now, _⟩ := ReplayOwed.lifeNone life
        refine ⟨{ st with pending := [.release ⟨ob.kind.root z, []⟩ w] ++ st.pending }, _, ?_, id, by rw [after],
          walks, ?_, ?_, fun o r _ => .inl ?_, .inr ⟨z, ob, w, rfl, found, live, hw, rfl⟩⟩
        · rw [Strands.setStrand_strands, strands]
        · rintro y k ⟨b, look', kind⟩
          by_cases eq : y = z
          · subst eq
            rw [found] at look'
            cases look'
            exact ⟨_, now, kind⟩
          · exact ⟨b, (others y eq).trans look', kind⟩
        · intro _ _ has
          cases List.mem_singleton.mp has
        · show m'.store.root? r = _
          rw [store]
      | some d =>
        obtain ⟨ob, state, found, rfl, put, walks, strands, kinds⟩ := life_some life
        refine ⟨{ st with pending := [] ++ st.pending }, [], ?_, id, by rw [after], walks, kinds,
          fun _ _ => List.not_mem_nil, fun o r target => .inl ?_, .inl fun _ _ => List.not_mem_nil⟩
        · rw [Strands.setStrand_strands, strands]
        · have valid := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) path).2 o r target
          have apart : r ≠ d.root := (valid.threads x mem).2.1 (.endOfLife z (some d))
            (by rw [owed]; exact List.mem_cons_self) d rfl
          have shared := h.receivers x mem z d (by rw [owed]; exact List.mem_cons_self)
          have kind : ob.kind = .shared := kind_unique ⟨ob, found, rfl⟩ shared
          show m'.store.root? r = _
          rw [root_put put apart]
          refine Store.root?_setRoot_other _ _ fun eq => ?_
          rw [kind] at eq
          rcases target with e | e <;> (rw [e] at eq; cases eq)
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      have keep : ∀ o : ObjId, Keeps o u ((u.emit st.id (activationEnd u act)).dropActivation act) := fun o =>
        (Keeps.emit u st.id (activationEnd u act)).trans (.of (fun _ t => ObjectPlaces.dropRoot (.inl t) _ _) rfl rfl
          (Nat.le_refl _) fun _ g => .inl g)
      refine ⟨{ st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }, [], ?_, id,
        after, ?_, fun y k kind => (keep y).kinds y k kind, fun _ _ => List.not_mem_nil,
        fun o r target => .inl ((keep o).root r target), .inl fun _ _ => List.not_mem_nil⟩
      · rw [Strands.setStrand_strands, Machine.dropActivation_strands, Machine.emit_strands]
      · exact ReplayOwed.emit_walks _ _ _

theorem Sound.owed {x : Strand P} {s : StrandId} {p : Pending} {rest : List Pending} {es : List Effect}
    {st : Strand P} (h : Sound u) (path : Reaches c env (Machine.start c) u) (dead : OtherStep.DeadStays u n)
    (births : ∀ o, n.obj? o ≠ none → u.obj? o ≠ none) (look : u.strand? s = some x)
    (owed : x.pending = p :: rest) (id : st.id = s) (after : st.pending = rest)
    (step : pendingStep u st p = .next n es) : Sound n := by
  obtain ⟨X, new, strands, idX, pending, walks, kinds, noClose, roots, releases⟩ :=
    owed_parts h path look owed id after step
  obtain ⟨mem, idx⟩ := Strands.strandAt_some look
  have was : ∀ {o k}, KindIs n o k → KindIs u o k := fun {o k} kind => by
    obtain ⟨k', old⟩ := kind_of_some (births o (kind_some kind))
    cases kind_unique kind (kinds o k' old)
    exact old
  have back : ∀ o, Alive n o → Alive u o := fun o live => by
    obtain ⟨ob, look', alive⟩ := live
    obtain ⟨ob', old⟩ := Option.ne_none_iff_exists'.mp (births o (by rw [look']; simp))
    refine ⟨ob', old, ?_⟩
    cases l : ob'.live with
    | true => rfl
    | false =>
      obtain ⟨b, hb, no⟩ := dead o ob' old l
      rw [look'] at hb
      cases hb
      rw [alive] at no
      cases no
  refine ⟨fun t ht z d has => ?_, fun o k kind r target ne => ?_, fun o k kind ne => ?_⟩
  · rw [strands] at ht
    rcases mem_setL ht with ⟨rfl, _⟩ | ⟨old, _⟩
    · rw [pending] at has
      rcases List.mem_append.mp has with a | b
      · exact absurd a (noClose z d)
      · exact kinds _ _ (h.receivers x mem z d (by rw [owed]; exact List.mem_cons_of_mem _ b))
    · exact kinds _ _ (h.receivers t old z d has)
  · have none_ := h.lone o k (was kind) r target ne
    rcases roots o r target with same | ⟨_, _, _, _, some_, _⟩
    · exact same.trans none_
    · exact absurd none_ some_
  · obtain ⟨walk, own⟩ := h.own o k (was kind) ne
    have same : n.walk? o = u.walk? o := by
      unfold Machine.walk?
      rw [walks]
    refine ⟨walk, ?_⟩
    by_cases mine : ∃ q w, p = .release q w ∧ q.root = k.root o
    · obtain ⟨q, w, rfl, at_⟩ := mine
      have owes : Owes (k.root o) x.pending := ⟨q, w, by rw [owed]; exact List.mem_cons_self, at_⟩
      obtain ⟨some_, rest', eq, clean⟩ := own.queued x mem owes
      rw [owed] at eq
      injection eq with first others
      injection first with whole _
      subst whole
      subst others
      have none_ : n.store.root? (k.root o) = none := by
        rcases roots o _ (target_root ne) with same | ⟨q', w', e, _, _, gone⟩
        · exfalso
          simp only [pendingStep] at step
          split at step
          · rename_i m' pend rel
            cases step
            obtain ⟨held, store, mid, _, put, mstore, _, _, _, _, E, _, _, _⟩ := ReplayOwed.released rel
            cases put
            have stored := E.store.trans mstore
            have : m'.store.root? (k.root o) = none := by
              rw [stored]
              exact Store.root?_setRoot_self _ _ _
            exact some_ (same.symm.trans this)
          · cases step
        · injection e with whole _
          subst whole
          exact gone rfl
      have clear : ∀ t ∈ n.strands, ¬ Owes (k.root o) t.pending := by
        intro t ht has
        rw [strands] at ht
        rcases mem_setL ht with ⟨rfl, _⟩ | ⟨old, other⟩
        · rw [pending] at has
          obtain ⟨q, w, inside, here⟩ := has
          rcases List.mem_append.mp inside with a | b
          · rcases releases with none_ | ⟨_, _, _, e, _⟩
            · exact none_ q w a
            · cases e
          · exact clean ⟨q, w, b, here⟩
        · exact other ((own.single t old x mem has owes).trans (idx.trans idX.symm))
      refine ⟨kind, same.trans own.gives, fun h at' => ?_, fun live => ?_, fun t ht has => absurd has (clear t ht),
        fun t ht _ _ has _ => absurd has (clear t ht)⟩
      · rw [none_] at at'
        cases at'
      · exact absurd owes (quiet_alive path ne (back o live) x mem)
    · have keep : n.store.root? (k.root o) = u.store.root? (k.root o) := by
        rcases roots o _ (target_root ne) with same | ⟨q, w, e, at_, _⟩
        · exact same
        · exact absurd ⟨q, w, e, at_⟩ mine
      have headless : ¬ Owes (k.root o) rest := by
        rintro ⟨q, w, inside, at_⟩
        obtain ⟨_, rest', eq, _⟩ := own.queued x mem ⟨q, w, by rw [owed]; exact List.mem_cons_of_mem _ inside, at_⟩
        rw [owed] at eq
        injection eq with first _
        exact mine ⟨_, _, first, rfl⟩
      by_cases ends : ∃ ob w, p = .endOfLife o none ∧ u.obj? o = some ob ∧ ob.live = true ∧
          u.walk? o = some w ∧ new = [.release ⟨ob.kind.root o, []⟩ w]
      · obtain ⟨ob, w, _, found, live, hw, rfl⟩ := ends
        have kindOb : ob.kind = k := kind_unique ⟨ob, found, rfl⟩ (was kind)
        have walkEq : w = walk := Option.some.inj (hw.symm.trans own.gives)
        subst walkEq
        rw [kindOb] at pending
        have alive : Alive u o := ⟨ob, found, live⟩
        have only : ∀ t ∈ n.strands, Owes (k.root o) t.pending → t = X := by
          intro t ht has
          rw [strands] at ht
          rcases mem_setL ht with ⟨eq, _⟩ | ⟨old, _⟩
          · exact eq
          · exact absurd has (quiet_alive path ne alive t old)
        refine ⟨kind, same.trans own.gives, fun h at_ => ?_, fun live => ?_, fun t ht has => ?_,
          fun t ht t' ht' has has' => ?_⟩
        · obtain ⟨v, eq, good⟩ := own.value h (keep.symm.trans at_)
          exact ⟨v, eq, good.later kinds⟩
        · rw [keep]
          exact own.present alive
        · cases only t ht has
          rw [keep]
          exact ⟨own.present alive, rest, pending, headless⟩
        · rw [only t ht has, only t' ht' has']
      · refine own.shift kinds keep same (back o) fun t ht => ?_
        rw [strands] at ht
        rcases mem_setL ht with ⟨rfl, _⟩ | ⟨old, _⟩
        · refine .inr ?_
          rw [pending]
          rintro ⟨q, w, inside, at_⟩
          rcases List.mem_append.mp inside with a | b
          · rcases releases with none_ | ⟨z, ob, w', e, found, live, hw, rfl⟩
            · exact none_ q w a
            · injection List.mem_singleton.mp a with whole _
              subst whole
              have eq : o = z := (target_root ne).identity at_.symm
              subst eq
              exact ends ⟨ob, w', e, found, live, hw, rfl⟩
          · exact headless ⟨q, w, b, at_⟩
        · exact .inl ⟨t, old, rfl, rfl⟩

/-! ## A step of any source -/

theorem bare_of (h : ObjectWalks.Keyed m) (none_ : m.obj? o = none) : m.walk? o = none := by
  cases look : m.walk? o with
  | none => rfl
  | some w =>
    unfold Machine.walk? at look
    obtain ⟨⟨j, w'⟩, found, _⟩ := Option.map_eq_some_iff.mp look
    have key : j = o := by simpa using List.find?_some found
    subst key
    have mem : j ∈ m.objects.map Prod.fst := by
      rw [h]
      exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩
    obtain ⟨⟨i, ob⟩, hw, rfl⟩ := List.mem_map.mp mem
    unfold Machine.obj? at none_
    have no := List.find?_eq_none.mp (Option.map_eq_none_iff.mp none_) _ hw
    simp at no

/-- `Follow` begins at the machine the row of a step leaves. -/
theorem follow_start {Made : ObjKind → (Owned → List ObjId) → Owned → Prop} {t : Store} {b : Machine P}
    (path : Reaches c env (Machine.start c) u) (keep : Keeps o ({ u with store := t } : Machine P) b) :
    RootChanges.Follow Made o b b := by
  have valid := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) path).2 o (.frozen o) (.inl rfl)
  have first : RootChanges.Follow Made o ({ u with store := t } : Machine P) { u with store := t } :=
    .refl (fun here => valid.bound ((ObjectPlaces.life_ne u o).mpr here)) fun none_ =>
      (bare_of (ObjectWalks.reached path) none_ : u.walk? o = none)
  have next := first.keep keep
  exact .refl next.low next.bare

theorem kept_some {src : StepSource} (path : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (here : u.obj? o ≠ none) : v.obj? o ≠ none := by
  have g := (OtherStep.Inv.step (OtherStep.Inv.path path (OtherStep.Inv.start c)) step).life o
  obtain ⟨ob, found⟩ := Option.ne_none_iff_exists'.mp here
  intro gone
  rw [found, gone] at g
  simp only [OtherStep.Progress] at g

/-- A step keeps `Sound`, where the steps the execution takes make no handle,
the creations list their values' handles and the rows name what they may. -/
theorem Sound.step {src : StepSource} (made : HandlesNotMade c env m) (lists : CreationsListHandles c env m)
    (rows : RowsStayLocalIn c env m) (path : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (after : Reaches c env v m) (h : Sound u)
    (recorded : ∀ x ∈ storeHandles u.store, u.obj? x ≠ none) : Sound v := by
  have dead := OtherStep.deadStays_step path step
  have still : ∀ (Made : ObjKind → (Owned → List ObjId) → Owned → Prop),
      (∀ k w x, ¬ Made k w x) → (∀ o : ObjId, RootChanges.Follow Made o u v) → Sound v := fun Made none_ follow =>
    h.through path dead fun o => ⟨u.store, u, Made, .refl u, follow o, fun _ _ _ own => own, fun _ _ e => e,
      fun k w x _ made => absurd made (none_ k w x)⟩
  cases src with
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact still (fun _ _ _ => False) (fun _ _ _ h => h) fun o => (follow_start path (.refl u)).keep
      (.of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ g => .inl g)
  | host y =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i a found
    split at step <;> try contradiction
    rename_i k dest writes pt mode
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made'
    unfold produce at made'
    generalize hpairs : writePairs _ _ _ _ = result at made'
    cases result with
    | error => contradiction
    | ok w =>
      change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok b at made'
      cases made'
      cases step
      refine still (fun _ _ _ => False) (fun _ _ _ h => h) fun o => (follow_start path (.refl u)).keep ?_
      have pairs : Keeps o u w := (Keeps.emit _ _ _).trans (.pairs hpairs)
      have strands : w.strands = u.strands := by
        rw [writePairs_strands hpairs, Machine.emit_strands]
      refine ⟨⟨fun x q kind => pairs.kinds x q kind, pairs.count, fun t ht => ?_⟩,
        fun r target => pairs.root r target, pairs.walk, pairs.absent⟩
      have ht : t ∈ setL w.strands { a with mode := .host k dest writes pt (some (env.inputs.hostOutcome a.origin k)) } := ht
      rcases mem_setL ht with ⟨rfl, _⟩ | ⟨old, _⟩
      · exact .inl ⟨a, (Strands.strandAt_some found).1, rfl, rfl⟩
      · exact .inl ⟨t, strands ▸ old, rfl, rfl⟩
  | strand s =>
    have whole : stepBy c env u s = some v := step
    obtain ⟨n, e, raw⟩ := stepBy_next whole
    have ends := ReplaySteps.commitOf whole raw
    obtain ⟨live, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
    obtain ⟨mem, id⟩ := Strands.strandAt_some look
    have commits : ∀ o : ObjId, Keeps o n v := fun o => by
      rw [ends]
      exact .of (fun _ _ => rfl) rfl rfl (Nat.le_refl _) fun _ g => .inl g
    cases hp : x.pending with
    | cons p rest =>
      rw [stepStrand_pending live look active room hp] at raw
      have births : ∀ o, n.obj? o ≠ none → u.obj? o ≠ none := by
        intro o here gone
        cases p with
        | release q w =>
          simp only [pendingStep] at raw
          split at raw
          · rename_i m' pend rel
            cases raw
            obtain ⟨_, _, mid, _, _, _, _, _, mobjects, _, E, _, _, _⟩ := ReplayOwed.released rel
            have same := E.live o
            have old : mid.obj? o = u.obj? o := by
              unfold Machine.obj?
              rw [mobjects]
            rw [old, gone] at same
            exact here (Option.map_eq_none_iff.mp same)
          · cases raw
        | endOfLife z d =>
          simp only [pendingStep] at raw
          split at raw
          · rename_i m' pend life
            cases raw
            refine here ?_
            show m'.obj? o = none
            simp only [endOfLife] at life
            split at life <;> try contradiction
            rename_i ob found
            split at life <;> try contradiction
            have first : ((u.setObj z { ob with live := false }).emit x.id [.endOfLife z d.isSome]).obj? o = none :=
              (Keeps.emitted (Keeps.object (o := o) found (v := { ob with live := false }) rfl) _ _).absent gone
            split at life
            · split at life <;> try contradiction
              cases life
              exact first
            · split at life <;> try contradiction
              split at life <;> try contradiction
              split at life <;> try contradiction
              cases life
              rw [ReplayOwed.emit_obj]
              exact first
          · cases raw
        | drop act =>
          simp only [pendingStep] at raw
          split at raw
          · cases raw
          · cases raw
            refine here ?_
            show (u.emit x.id (activationEnd u act)).obj? o = none
            rw [ReplayOwed.emit_obj]
            exact gone
      have deadN : OtherStep.DeadStays u n := by
        rw [ends] at dead
        exact dead
      have sound := h.owed (st := { x with pending := rest, steps := x.steps + 1 }) path deadN births look hp id rfl raw
      rw [ends]
      exact ⟨sound.receivers, sound.lone, fun o k kind ne => by
        obtain ⟨w, own⟩ := sound.own o k kind ne
        exact ⟨w, own.known, own.gives, fun h at_ => by
          obtain ⟨x, eq, good⟩ := own.value h at_
          exact ⟨x, eq, good.later fun _ _ kind => kind⟩, own.present, own.queued, own.single⟩⟩
    | nil =>
      by_cases mode : x.mode = .run
      · rw [stepStrand_row live look active room hp mode] at raw
        have taken : StepTaken c env m u x.id := ⟨path, v, by rw [id]; exact whole, after⟩
        unfold rowStep at raw
        split at raw <;> try contradiction
        rename_i f callers frames
        split at raw <;> try contradiction
        rename_i store evs ctl run
        have frames : x.frames = f :: callers := frames
        have run : execRow x.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl := run
        have sources := rows.1 u x f callers store evs ctl taken mem mode hp frames run
        have valid : ∀ e ∈ evs, RowEvent.validOrigin u.store f.act e = true := List.all_eq_true.mp sources.2.1
        have unique : Unique u.store := (Reachability.reached path).1.1
        have counts := (made.rows u x f callers store evs ctl taken mem mode hp frames run).1
        refine h.through path dead fun o => ?_
        have keep : Keeps o ({ u with store := store } : Machine P)
            ((({ u with store := store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).noteClaims
              (RowEvent.accesses evs)) := (Keeps.emit _ _ _).trans (.claims _ _)
        have found : (((({ u with store := store } : Machine P).emit x.id
            (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs))).strand? s = some x := by
          unfold Machine.strand?
          rw [Machine.noteClaims_strands, Machine.emit_strands]
          exact look
        refine ⟨store, _, fun k w z => ∃ dest next, ctl = .create k w z dest next, keep,
          (control (follow_start path keep) (fun k w z dest next eq => ⟨dest, next, eq⟩) found frames hp mode
            active rfl raw).keep (commits o),
          fun k w ne own => own.row ne unique run valid, fun r target none_ => ?_, ?_⟩
        · rcases row_root target x.reach f.act _ unique run valid (fun _ h at_ => by
            rw [none_] at at_
            cases at_) with same | ⟨_, some_, _⟩
          · exact same.trans none_
          · exact absurd none_ some_
        · rintro k w z ne ⟨dest, next, rfl⟩
          have listed := lists.rows u x f callers store evs k w z dest next taken mem mode hp frames run
          cases k with
          | shared => exact absurd rfl ne
          | frozen =>
            refine ⟨listed.1, fun _ y has => ?_, fun e => (by cases e)⟩
            have stored : y ∈ storeHandles u.store := by
              refine List.count_pos_iff.mp (Nat.lt_of_lt_of_le ?_ (counts y))
              refine List.count_pos_iff.mpr (List.mem_append_right _ (List.mem_append_right _ ?_))
              exact has
            obtain ⟨q, kind⟩ := kind_of_some (recorded y stored)
            refine ⟨q, kind, fun shared => ?_⟩
            obtain ⟨ob, at_, is⟩ := kind
            have no := listed.2
            unfold Machine.holdsShared at no
            have each := List.any_eq_false.mp no y has
            rw [at_] at each
            simp [is, shared] at each
          | word =>
            have free : z.handles = [] := by simpa [Control.receivesValue] using sources.1
            exact ⟨by rw [listed z free, free], fun e => (by cases e), fun _ => ⟨free, listed⟩⟩
      · refine still (fun _ _ _ => False) (fun _ _ _ h => h) fun o => ?_
        exact (idle (follow_start path (.refl u)) look hp mode raw).keep (commits o)

/-! ## Along an execution -/

/-- A property of the machines an execution to `m` passes. -/
theorem passed {Q : Machine P → Prop} (start : Q (Machine.start c))
    (next : ∀ u v src, Reaches c env (Machine.start c) u → stepAt c env u src = some v → Reaches c env v m →
      Q u → Q v) : ∀ u, PassesThrough c env m u → Q u := by
  intro u path
  refine reaches_invariant (fun u => Reaches c env u m → Q u) (fun _ => start) ?_ path.1 path.2
  intro u v src reach h step after
  exact next u v src reach step after (h (.step _ _ _ _ step after))

theorem standing_mono {K K' : ObjId → Prop} (h : Standing K u) (f : ∀ o, K o → K' o) : Standing K' u :=
  ⟨⟨h.store.unique, fun o mem => f o (h.store.held o mem)⟩, fun t ht joins o has => f o (h.results t ht joins o has),
    h.outcomes⟩

/-- Each handle the start brings names an object that lives there. -/
theorem start_alive {o : ObjId} (mem : o ∈ (Code.entryStart (P := P) c).handles) :
    Alive (Machine.start c : Machine P) o := by
  obtain ⟨i, rfl, lt⟩ := (Code.entryStart_formed (P := P) c).known o mem
  exact ⟨_, Machine.start_obj?_of_get (List.getElem?_eq_getElem lt), rfl⟩

/-- `Sound` holds at the start: no strand owes a step there, and each frozen
object and word the entry's call brings has the walk and the value
`CreationsListHandles` asks. -/
theorem sound_start (lists : CreationsListHandles c env m) : Sound (Machine.start c : Machine P) := by
  have idle : ∀ t ∈ (Machine.start c : Machine P).strands, t.pending = [] := fun t ht => by
    rw [List.mem_singleton.mp (show t ∈ [_] from ht)]
  refine ⟨fun t ht x d has => ?_, fun o k kind r target ne => ?_, fun o k kind ne => ?_⟩
  · rw [idle t ht] at has
    cases has
  · obtain ⟨ob, look, rfl⟩ := kind
    obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_obj?_some look
    refine Machine.start_root?_none (fun h held => ?_) fun y at_ => ?_
    · have at_ : ∃ l : ObjKind, r = l.root ([], i) := by
        rcases target with eq | eq
        · exact ⟨.frozen, eq⟩
        · exact ⟨.word, eq⟩
      obtain ⟨l, at_⟩ := at_
      obtain ⟨j, y, same, get', kind, _⟩ := held.objectRoot at_
      obtain rfl : i = j := (Prod.mk.inj same).2
      obtain rfl := Option.some.inj (get.symm.trans get')
      exact ne (by subst kind; exact at_)
    · rcases target with eq | eq <;> rw [at_] at eq <;> cases eq
  · obtain ⟨ob, look, rfl⟩ := kind
    obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_obj?_some look
    have ne : x.kind ≠ .shared := ne
    have root : (Machine.start c : Machine P).store.root? (x.kind.root ([], i)) = some (.owned x.value) :=
      Machine.start_root?_of_holds (.object get)
    have none_ : ∀ t ∈ (Machine.start c : Machine P).strands, ¬ Owes (x.kind.root ([], i)) t.pending := by
      rintro t ht ⟨p, w, mem, _⟩
      rw [idle t ht] at mem
      cases mem
    have good : Good (Machine.start c : Machine P) x.kind x.walk x.value := by
      have given := lists.start i x get
      cases kind : x.kind with
      | shared => exact absurd kind ne
      | frozen =>
        simp only [kind] at given
        refine ⟨given.1, fun _ y has => ?_, fun e => (by cases e)⟩
        obtain ⟨ob, found, _⟩ := start_alive (c := c) (P := P) ((EntryStart.Holds.object get).handles_mem has)
        refine ⟨ob.kind, ⟨ob, found, rfl⟩, fun shared => ?_⟩
        have no := given.2
        unfold Machine.holdsShared at no
        have each := List.any_eq_false.mp no y has
        rw [found] at each
        simp [shared] at each
      | word =>
        simp only [kind] at given
        exact ⟨by rw [given.2 _ given.1, given.1], fun e => (by cases e), fun _ => given⟩
    exact ⟨x.walk, ⟨_, look, rfl⟩, Machine.start_walk?_of_get get,
      fun h at_ => ⟨x.value, Option.some.inj (at_.symm.trans root), good⟩,
      fun _ gone => (by cases root.symm.trans gone), fun t ht owes => (none_ t ht owes).elim,
      fun t ht _ _ owes => (none_ t ht owes).elim⟩

theorem recorded_passed (made : HandlesNotMade c env m) :
    ∀ u, PassesThrough c env m u → Standing (fun o => u.obj? o ≠ none) u := by
  refine passed (Standing.start c fun o mem gone => by
    obtain ⟨_, found, _⟩ := start_alive mem
    cases gone.symm.trans found) fun u v src path step after h => ?_
  refine Standing.step made path step after (standing_mono h fun o here => kept_some path step here) ?_ ?_
  · rintro o ⟨ob, found, _⟩
    exact kept_some path step (by rw [found]; simp)
  · rintro o ⟨ob, found, _⟩
    rw [found]
    simp

theorem sound_passed (made : HandlesNotMade c env m) (lists : CreationsListHandles c env m)
    (rows : RowsStayLocalIn c env m) : ∀ u, PassesThrough c env m u → Sound u := by
  have recorded := recorded_passed made
  exact passed (sound_start lists) fun u v src path step after h =>
    h.step made lists rows path step after (recorded u ⟨path, .step _ _ _ _ step after⟩).store.held

/-- A frozen object or a word holds no handle of a shared object, at any
machine the execution passed. -/
theorem frozen_passed (made : HandlesNotMade c env m) (lists : CreationsListHandles c env m)
    (rows : RowsStayLocalIn c env m) : ∀ u, PassesThrough c env m u → FrozenHoldsNoShared u := by
  intro u path
  have reach := path.1
  have sound := sound_passed made lists rows u path
  rintro r h at_ ⟨o, target⟩
  have target : Target o r := target
  have here : u.obj? o ≠ none := fun gone => by
    have roots := (ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).1 o
      ((ObjectPlaces.life_none u o).mpr gone)
    rcases target with rfl | rfl
    · rw [roots.1] at at_
      cases at_
    · rw [roots.2] at at_
      cases at_
  obtain ⟨k, kind⟩ := kind_of_some here
  by_cases root : r = k.root o
  · have ne : k ≠ .shared := by
      rintro rfl
      rcases target with rfl | rfl <;> cases root
    obtain ⟨walk, own⟩ := sound.own o k kind ne
    obtain ⟨w, rfl, good⟩ := own.value h (root ▸ at_)
    unfold Machine.holdsShared
    refine List.any_eq_false.mpr fun x has => ?_
    have has : x ∈ w.handles := has
    cases k with
    | shared => exact absurd rfl ne
    | frozen =>
      obtain ⟨q, ⟨ob, look, is⟩, apart⟩ := good.frozen rfl x has
      rw [look]
      simp [is, apart]
    | word =>
      rw [(good.word rfl).1] at has
      cases has
  · rw [sound.lone o k kind r target root] at at_
    cases at_

/-- A frozen object or a word holds no handle of a shared object. -/
theorem frozenHoldsNoShared_of (reach : Reaches c env (Machine.start c) m) (made : HandlesNotMade c env m)
    (lists : CreationsListHandles c env m) (rows : RowsStayLocalIn c env m) : FrozenHoldsNoShared m :=
  frozen_passed made lists rows m ⟨reach, .refl _⟩

/-- Every handle stored, or in a result still to be joined, names a live
object, where the machines passed count their handles. -/
theorem live_passed (made : HandlesNotMade c env m) (counted : ∀ w, PassesThrough c env m w → HandlesCountedIn w) :
    ∀ u, PassesThrough c env m u → Standing (Alive u) u := by
  refine passed (Standing.start c fun _ mem => start_alive mem) fun u v src path step after h => ?_
  have here : HandlesCountedIn u := counted u ⟨path, .step _ _ _ _ step after⟩
  have inv := OtherStep.Inv.path path (OtherStep.Inv.start c)
  have positive : ∀ o, Alive u o → 0 < handlesHeld u o → HeldLive.Counted u o := by
    rintro o ⟨ob, found, live⟩ pos
    exact ⟨ob, found, by rw [here o ob found live]; exact Nat.pos_iff_ne_zero.mp pos⟩
  have keep : Standing (Alive v) u := by
    refine ⟨⟨h.store.unique, fun o mem => ?_⟩, fun t ht joins o has => ?_, h.outcomes⟩
    · refine HeldLive.keepCounted inv step (positive o (h.store.held o mem) ?_)
      have pos : 0 < (u.store.roots.flatMap fun x => x.2.handleList).count o := List.count_pos_iff.mpr mem
      unfold handlesHeld
      omega
    · refine HeldLive.keepCounted inv step (positive o (h.results t ht joins o has) ?_)
      have pos : 0 < ((u.strands.filter fun st => u.joinsLater st.id).flatMap fun st =>
          st.result.toList.flatMap Held.handleList).count o :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨ht, joins⟩, has⟩)
      unfold handlesHeld
      omega
  exact Standing.step made path step after keep (fun o pos => HeldLive.keepCounted inv step pos) fun _ live => live

theorem cleanup_place {p : Place} (h : m.cleanupObject? p = some o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = false ∧ p = ⟨ob.kind.root o, []⟩ := by
  unfold Machine.cleanupObject? at h
  split at h <;> first
    | contradiction
    | (split at h <;> try contradiction
       rename_i test
       cases h
       cases look : m.obj? o with
       | none => simp [look] at test
       | some ob =>
         simp only [look, Option.any_some, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
         exact ⟨ob, rfl, test.1.1, test.2⟩)

/-- The cleanup of every frozen object and word is owned: whichever strand
owes it and wherever it stands in that strand's queue. -/
theorem cleanupOwned_of (reach : Reaches c env (Machine.start c) m) (made : HandlesNotMade c env m)
    (lists : CreationsListHandles c env m) (rows : RowsStayLocalIn c env m)
    (counted : ∀ w, PassesThrough c env m w → HandlesCountedIn w) : CleanupOwned m := by
  have sound := sound_passed made lists rows m ⟨reach, .refl _⟩
  have live : StoredHandlesLive m := fun h mem o has =>
    (live_passed made counted m ⟨reach, .refl _⟩).store.held o (List.mem_flatMap.mpr ⟨h, mem, has⟩)
  refine ⟨live, fun o ob look ne alive => ?_, fun st ht x mem entry => ⟨live, ?_⟩⟩
  · obtain ⟨walk, own⟩ := sound.own o ob.kind ⟨ob, look, rfl⟩ ne
    obtain ⟨h, at_⟩ := Option.ne_none_iff_exists'.mp (own.present ⟨ob, look, alive⟩)
    obtain ⟨w, rfl, good⟩ := own.value h at_
    exact ⟨walk, w, own.gives, at_, good.lists⟩
  · cases x with
    | release p walk =>
      have entry : (m.cleanupObject? p).any m.unshared = true := entry
      cases clean : m.cleanupObject? p with
      | none =>
        rw [clean] at entry
        cases entry
      | some o =>
        rw [clean] at entry
        have entry : m.unshared o = true := entry
        obtain ⟨ob, look, _, place⟩ := cleanup_place clean
        have ne : ob.kind ≠ .shared := by
          unfold Machine.unshared at entry
          rw [look] at entry
          simpa using entry
        obtain ⟨walk', own⟩ := sound.own o ob.kind ⟨ob, look, rfl⟩ ne
        have owes : Owes (ob.kind.root o) st.pending := ⟨p, walk, mem, by rw [place]⟩
        obtain ⟨some_, rest, eq, clean'⟩ := own.queued st ht owes
        have same : walk = walk' := by
          rw [eq] at mem
          rcases List.mem_cons.mp mem with first | later
          · injection first
          · exact absurd ⟨p, walk, later, by rw [place]⟩ clean'
        subst same
        subst place
        refine ⟨fun v at_ => ?_, fun _ _ _ _ _ => some_⟩
        obtain ⟨w, is, good⟩ := own.value _ at_
        cases is
        exact good.lists
    | endOfLife o d =>
      have entry : m.unshared o = true := entry
      obtain ⟨ob, look, none_, alive⟩ := (reachableWellFormed C P c env m reach).2.2.2.2.2.2 st ht o d mem
      have ne : ob.kind ≠ .shared := by
        unfold Machine.unshared at entry
        rw [look] at entry
        simpa using entry
      obtain ⟨walk, own⟩ := sound.own o ob.kind ⟨ob, look, rfl⟩ ne
      have noReceiver : d = none := by
        cases d with
        | none => rfl
        | some d => exact absurd (kind_unique ⟨ob, look, rfl⟩ (sound.receivers st ht o d mem)) ne
      exact ⟨noReceiver, ob, walk, look, alive, none_, own.gives, own.present ⟨ob, look, alive⟩⟩
    | drop act => cases entry

end

end OwnedCleanup
end Kernel
