module

public import Whitefoot.ConcurrencyProof.DrainedSquare
public import Whitefoot.ConcurrencyProof.GuardPoints
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.ConcurrencyProof.StepUses

/-!
# What one step's accesses and object uses rest on (#779)

A write or consumption of a one-word cell that is no claim is of the whole
word: it creates the object or empties it at the end of its life
(`wordWhole`). A step that creates an object finds none (`created`); one that
ends an object's life owes that end, of an object with no handle left
(`ended`, `unhandled`), and no two strands owe one (`owesOnce`); one that
uses an object in any way leaves it a record (`foundAfter`); and one that
uses an object and neither creates it nor ends its life finds a handle of it
at a place it accesses or in an activation it leaves, or its strand holds the
object (`finds`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.UseSources

open StepUses (Idle idle_not_create)
open HandleRoom HandleCount HandleCells

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {e : Event}
  {o : ObjId} {x y : Strand P} {k : EvKind} {v : Bool}

/-! ## The source of an event -/

theorem sourceOf (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) :
    (∃ s x before, src = .strand s ∧ m.strand? s = some x ∧
        StepUses.Src c m x (fun o => StepUses.FirstHandle n o) before e.kind) ∨
      ∃ hs, StepUses.Kept hs e.kind := by
  have split := StepSquare.traced reach step
  rcases StepUses.sources reach step with ⟨s, x, rfl, look, es, eq, each⟩ | ⟨hs, _, es, eq, each⟩
  · have same : es = stepEvents m n := List.append_cancel_left (eq.symm.trans split)
    rw [← same] at he
    obtain ⟨pre, post, parts⟩ := List.append_of_mem he
    exact .inl ⟨s, x, pre.map (·.kind), rfl, look, (each pre e post parts).src⟩
  · have same : es = stepEvents m n := List.append_cancel_left (eq.symm.trans split)
    rw [← same] at he
    exact .inr ⟨hs, each e he⟩

/-- An event that uses no object names none. -/
theorem idle_none (h : Idle k) (use : k.objectUse = some (o, v)) : False := by
  have no := h o
  cases k <;> first
    | (cases use; done)
    | (cases use; simp [EvKind.usesObject, EvKind.objectUse] at no)

/-- A write or consumption of a word that is no claim is of the whole word. -/
theorem wordWhole (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) {a : Access} (kind : e.kind = .access a) (root : a.place.root = .word o)
    (no : a.kind ≠ .read) (plain : a.claim = false) : a.place.path = [] := by
  have used : ¬ Idle (.access a) := fun h => by
    have := h o
    simp [EvKind.usesObject, root] at this
  rcases sourceOf reach step he with ⟨s, x, _, rfl, look, from_⟩ | ⟨hs, kept⟩
  · rw [kind] at from_
    cases from_ with
    | idle h _ _ => exact absurd h used
    | @row _ _ _ _ _ _ a _ deferred ran split _ =>
      have tame := ChildEvents.execRow_tame _ ran.row (by simp [RowEvent.accesses])
        { a with deferred } (by rw [split]; simp)
      rcases (tame o).2 root with h | h
      · exact absurd h no
      · rw [plain] at h
        cases h
    | made _ _ => rfl
    | word _ _ _ _ => exact absurd rfl no
    | @test _ _ _ _ _ _ a _ _ _ _ tested split _ =>
      exact absurd (GuardPoints.test_reads _ tested (fun _ h => by cases h) a (by rw [split]; simp)) no
    | @release p walk _ owes =>
      have root : p.root = .word o := root
      exact StepHistory.releaseWhole reach x (List.mem_of_find?_eq_some look) p walk
        (by rw [owes]; exact List.mem_cons_self) (by rw [root]; exact id)
    | emptied _ _ => rfl
  · rw [kind] at kept
    exact absurd kept.1 used

/-- An object a step creates had no record, and has one after it. -/
theorem created (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) (kind : e.kind = .create o) : m.obj? o = none ∧ n.obj? o ≠ none := by
  rcases sourceOf reach step he with ⟨s, x, _, rfl, look, from_⟩ | ⟨hs, kept⟩
  · rw [kind] at from_
    cases from_ with
    | idle h _ _ => exact absurd rfl (idle_not_create h o)
    | create fresh there => exact ⟨fresh, StepUses.FirstHandle.there there⟩
  · rw [kind] at kept
    exact absurd rfl (idle_not_create kept.1 o)

/-- A strand owes the end of life its step makes. -/
theorem ended {b : Bool} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) (kind : e.kind = .endOfLife o b) :
    ∃ x r rest, m.strand? src.concerns = some x ∧ x.pending = .endOfLife o r :: rest := by
  rcases sourceOf reach step he with ⟨s, x, _, rfl, look, from_⟩ | ⟨hs, kept⟩
  · rw [kind] at from_
    cases from_ with
    | idle h _ _ => exact (idle_none h (o := o) (v := false) rfl).elim
    | life owes _ _ => exact ⟨x, _, _, look, owes⟩
  · rw [kind] at kept
    exact (idle_none kept.1 (o := o) (v := false) rfl).elim

/-- A strand that makes the completion of a statement on an object holds the
object. -/
theorem completes (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) (kind : e.kind = .atomicEnd o) :
    ∃ x, m.strand? src.concerns = some x ∧ o ∈ x.holding := by
  rcases sourceOf reach step he with ⟨s, x, _, rfl, look, from_⟩ | ⟨hs, kept⟩
  · rw [kind] at from_
    cases from_ with
    | idle h _ _ => exact (idle_none h (o := o) (v := false) rfl).elim
    | complete held => exact ⟨x, look, held⟩
  · rw [kind] at kept
    exact (idle_none kept.1 (o := o) (v := false) rfl).elim

/-- A strand that makes a statement's effect waits at the statement. -/
theorem effects (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (he : e ∈ stepEvents m n) {point : Bool} (kind : e.kind = .atomicEffect o point) :
    ∃ s x t hd seen next, src = .strand s ∧ m.strand? s = some x ∧ x.mode = .atomic t hd seen next ∧
      o ∈ hd.held t := by
  rcases sourceOf reach step he with ⟨s, x, _, rfl, look, from_⟩ | ⟨hs, kept⟩
  · rw [kind] at from_
    cases from_ with
    | idle h _ _ => exact (idle_none h (o := o) (v := false) rfl).elim
    | effect mode named => exact ⟨s, x, _, _, _, _, rfl, look, mode, named⟩
  · rw [kind] at kept
    exact (idle_none kept.1 (o := o) (v := false) rfl).elim

/-! ## The ends of life owed -/

/-- An object whose end of life is owed has no handle left. -/
theorem unhandled {r : Option Place} (reach : Reaches c env (Machine.start c) m) (hx : x ∈ m.strands)
    (owes : Pending.endOfLife o r ∈ x.pending) : m.obj? o ≠ none ∧ m.outstanding o = 0 := by
  obtain ⟨ob, look, _, zero⟩ := DrainedSquare.due_of_owed reach hx owes
  rw [outstanding_some look, look]
  exact ⟨by simp, zero⟩

theorem due_two {xs : List (Strand P)} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x.id ≠ y.id) :
    Reachability.due x.pending o + Reachability.due y.pending o ≤ Reachability.total xs o := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    rw [Reachability.total_cons]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl ne
    · have := Reachability.due_le hy' o
      omega
    · have := Reachability.due_le hx' o
      omega
    · have := ih hx' hy'
      omega

theorem due_pos {r : Option Place} {ps : List Pending} (mem : Pending.endOfLife o r ∈ ps) :
    0 < Reachability.due ps o := by
  unfold Reachability.due
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, by simp⟩)

/-- One strand owes an object's end of life. -/
theorem owesOnce {r r' : Option Place} (reach : Reaches c env (Machine.start c) m) (hx : x ∈ m.strands)
    (hy : y ∈ m.strands) (ox : Pending.endOfLife o r ∈ x.pending) (oy : Pending.endOfLife o r' ∈ y.pending) :
    x.id = y.id := by
  refine Classical.byContradiction fun ne => ?_
  have balance := ((Reachability.reached reach).2.2.2.2.2 o).2
  have two := due_two (o := o) hx hy ne
  have px := due_pos ox
  have py := due_pos oy
  cases look : m.obj? o with
  | none =>
    rw [look] at balance
    change Reachability.total m.strands o + 0 ≤ 0 at balance
    omega
  | some ob =>
    rw [look] at balance
    change Reachability.total m.strands o + (if ob.handles = 0 then 0 else 1) ≤
      (if ob.live = true then 1 else 0) at balance
    split at balance <;> split at balance <;> omega

/-! ## The objects a step uses -/

/-- A step that does not leave an object's life alone creates it or ends its
life. -/
theorem bounds (no : ¬ Lives m n o) :
    ∃ e ∈ stepEvents m n, e.kind = .create o ∨ ∃ b, e.kind = .endOfLife o b :=
  Classical.byContradiction fun none => no fun e he =>
    ⟨fun k => none ⟨e, he, .inl k⟩, fun b k => none ⟨e, he, .inr ⟨b, k⟩⟩⟩

theorem present_of_count (pos : 0 < m.outstanding o) : m.obj? o ≠ none := by
  intro look
  simp [Machine.outstanding, look] at pos

theorem stays (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (there : m.obj? o ≠ none) : n.obj? o ≠ none := by
  cases look : m.obj? o with
  | none => exact absurd look there
  | some ob =>
    obtain ⟨ob', look', _⟩ := DrainedSquare.kind_after reach step look
    rw [look']
    simp

/-- An object a step uses has a record after it. -/
theorem foundAfter (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m src = some n) (live : src ≠ .terminate) (he : e ∈ stepEvents m n)
    (use : e.kind.objectUse = some (o, v)) : n.obj? o ≠ none := by
  by_cases lives : Lives m n o
  · exact stays reach step (present_of_count (uses_here premises reach step live lives he use))
  · obtain ⟨d, hd, kind | ⟨b, kind⟩⟩ := bounds lives
    · exact (created reach step hd kind).2
    · obtain ⟨x, r, rest, look, owes⟩ := ended reach step hd kind
      exact stays reach step (unhandled reach (List.mem_of_find?_eq_some look)
        (by rw [owes]; exact List.mem_cons_self)).1

/-- A place the step accesses, or a binding of an activation it compares. -/
def Reached (m n : Machine P) (s : StrandId) (p : Place) : Prop :=
  (∃ e ∈ stepEvents m n, ∃ a, e.kind = .access a ∧ a.place = p) ∨
    ∃ act name, p.root = .binding act name ∧ act ∈ m.stepActs n s

/-- The step finds a handle of the object at or under a place it reaches, or
its strand holds the object. -/
def Finds (m n : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  (∃ p q w, Reached m n s p ∧ p.covers q = true ∧ m.store.get? q = some w ∧ o ∈ w.handleList) ∨
    ∃ x, m.strand? s = some x ∧ HeldLive.Holds x o

theorem finds (premises : HandlePremises c env) (reach : Reaches c env.unordered (Machine.start c) m)
    (step : stepAt c env.unordered m src = some n) (live : src ≠ .terminate) (lives : Lives m n o)
    (he : e ∈ stepEvents m n) (use : e.kind.objectUse = some (o, v)) : Finds m n src.concerns o := by
  by_cases pos : 0 < stepEnds m n o
  · obtain ⟨s, k, es, rfl, raw, done, ends⟩ := ends_strand reach step live pos
    obtain ⟨quiet, _, x, look, shape⟩ := ends_shape raw (o := o) (by omega)
    obtain ⟨alive, alive', balance⟩ := ends_balance reach step quiet lives pos
    rcases shape with count | ⟨going, X, strands, same⟩
    · exact .inr ⟨x, look, .inl (List.count_pos_iff.mp (by omega))⟩
    · refine Classical.byContradiction fun no => ?_
      have strands' : n.strands = Strands.setL m.strands X := by
        rw [done]
        exact strands
      have ended' : n.ended = none := by
        rw [done]
        exact going
      have same := rest_same (distinct_of_reaches reach).strands look strands' same
        (StepSquare.going step) ended' o
      have before := counted_at premises reach alive
      have after := counted_at premises (reach.tail step) alive'
      have le := count_le (o := o) (d := ({} : Store)) _ (Reachability.reached reach).1.1
        (Reachability.reached (reach.tail step)).1.1 List.nodup_nil (Nat.le_refl _) fun q get => by
          refine .inl ?_
          have away : ¬ Reached m n s q := fun there =>
            no (.inl ⟨q, q, _, there, ov_covers_refl q, get, by simp [Held.handleList, Owned.handles]⟩)
          have kept : m.store.observe q = n.store.observe q := by
            refine StepSquare.observes reach step ?_ fun act name root =>
              Classical.byContradiction fun d => away (.inr ⟨act, name, root, StepSquare.stepActs_of_changed d⟩)
            rintro ⟨e', he', a, ka, _, cover⟩
            exact no (.inl ⟨a.place, q, _, .inl ⟨e', he', a, ka, rfl⟩, cover, get,
              by simp [Held.handleList, Owned.handles]⟩)
          exact same_handle (congrArg Prod.snd kept) get
      have none_ : (storeHandles ({} : Store)).count o = 0 := by simp [storeHandles]
      rw [held_eq] at before after
      omega
  · rcases use_source premises reach step lives pos he use with ⟨q, w, get, has, e', he', a, ka, cover⟩ | held
    · exact .inl ⟨a.place, q, w, .inl ⟨e', he', a, ka, rfl⟩, cover, get, has⟩
    · exact .inr held

/-! ## Two events that use one object -/

/-- An event that uses an object, neither bounds its life nor only counts a
handle is a statement's effect or completion. -/
theorem statement (use : k.objectUse = some (o, v)) (inside : k.boundsLife = false)
    (more : k.countsHandles = false) : (∃ point, k = .atomicEffect o point) ∨ k = .atomicEnd o := by
  cases k <;> first
    | (cases use; done)
    | (cases inside; done)
    | (cases more; done)
    | (cases use; exact .inl ⟨_, rfl⟩)
    | (cases use; exact .inr rfl)

end Kernel.UseSources
