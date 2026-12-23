import Whitefoot.ConcurrencyProof.ReplaySides

/-! # What a step of a member's run alone appends at a frozen value or a word (#1600)

A step of a member `z` run alone appends, at the root of a frozen value or
a word, only the write that creates the object, the read of a frozen value
or a word's read or claim by a row, and the consumption by which the object's
release step takes the root. `Fine z` states the part the control of a row
and the steps a strand owes beyond their release leave: a write of an object
born in the subtree of `z`. The rows' accesses are admitted by their roots
(`execRow_tame`), and the release step is treated at the queue it takes its
place from (`ChildQueue.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

/-- An event that is no access. -/
def NonAcc (k : EvKind) : Prop := ∀ a, k ≠ EvKind.access a

/-- The access an event makes at a frozen value's or a word's root is a write
of an object born in the subtree of `z`. -/
def Fine (z : StrandId) (k : EvKind) : Prop :=
  ∀ (a : Access) (o : ObjId), k = EvKind.access a →
    (a.place.root = Root.frozen o ∨ a.place.root = Root.word o) → a.kind = .write ∧ z <+: o.1

theorem Fine.of_nonAcc {z : StrandId} {k : EvKind} (h : NonAcc k) : Fine z k :=
  fun a _ e _ => absurd e (h a)

/-- A write that is not a claim, admitted by its root, is not at a frozen
value's root or at a word. -/
theorem admitted_write_not_object {a : Access} {hs : List ObjId} (hw : a.kind = .write)
    (hc : a.claim = false) (h : a.admitted hs = true) {o : ObjId} :
    a.place.root ≠ Root.frozen o ∧ a.place.root ≠ Root.word o := by
  unfold Access.admitted at h
  constructor <;> intro e <;> rw [e] at h <;> simp [hw, hc] at h

theorem bindEvents_nonAcc (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, NonAcc k :=
  fun k hk => (bindEvents_still act args k hk).access

theorem activationEnd_nonAcc (x : Machine P) (act : ActId) :
    ∀ k ∈ activationEnd x act, NonAcc k :=
  fun k hk => (activationEnd_still x act k hk).access

/-! ## The ends a release and an end of life compose -/

section Operations

variable {R : EvKind → Prop} {m n u : Machine P} {s : StrandId} {x : ObjId} {ps : List Pending}

theorem addsEndOne {dest : Option Place} (nonacc : ∀ k, NonAcc k → R k) (h : Adds R m n)
    (ok : endHandle n s x dest = .ok (u, ps)) : Adds R m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine Adds.emit (h.obj _ _) ?_
       intro e he
       obtain rfl := List.mem_singleton.mp he
       exact nonacc _ (fun _ e => nomatch e))

theorem addsEndMany {xs : List ObjId} (nonacc : ∀ k, NonAcc k → R k) (h : Adds R m n)
    (ok : endHandles n s xs = .ok (u, ps)) : Adds R m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    exact ih (addsEndOne nonacc h first) rest

/-- The end of life of an object no close receives appends only its record. -/
theorem addsLife (nonacc : ∀ k, NonAcc k → R k) (h : Adds R m n)
    (ok : endOfLife n s x none = .ok (u, ps)) : Adds R m u := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  try simp only at ok
  split at ok <;> try contradiction
  cases ok
  refine (h.obj _ _).emit ?_
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact nonacc _ (fun _ e => nomatch e)

end Operations

/-! ## Rows -/

/-- A row's accesses are admitted by their roots: a frozen value's only for
reads, a word's only for reads and claims. -/
def Tame (a : Access) : Prop :=
  ∀ o : ObjId, (a.place.root = Root.frozen o → a.kind = .read) ∧
    (a.place.root = Root.word o → a.kind = .read ∨ a.claim = true)

theorem Tame.of_admitted {a : Access} {hs : List ObjId} (h : a.admitted hs = true) : Tame a := by
  intro o
  constructor
  · intro e
    unfold Access.admitted at h
    rw [e] at h
    simpa using h
  · intro e
    unfold Access.admitted at h
    rw [e] at h
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h

theorem accesses_append (es ds : List RowEvent) :
    RowEvent.accesses (es ++ ds) = RowEvent.accesses es ++ RowEvent.accesses ds := by
  simp [RowEvent.accesses, List.filterMap_append]

/-- Every access of a row that reaches its control is admitted by its root. -/
theorem execRow_tame {r : StrandReach} (row : Row P) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s acc = .ok s' evs ctl)
    (old : ∀ a ∈ RowEvent.accesses acc, Tame a) : ∀ a ∈ RowEvent.accesses evs, Tame a := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _
      refine ih _ h ?_
      intro a ha
      rw [accesses_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact old a ha
      · simp [RowEvent.accesses] at ha
        subst ha
        simp only [Access.defined, Bool.and_eq_true] at hd
        exact Tame.of_admitted hd.2
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ _ hd _ _
      refine ih _ h ?_
      intro a ha
      rw [accesses_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact old a ha
      · simp [RowEvent.accesses] at ha
        subst ha
        simp only [Access.defined, Bool.and_eq_true] at hd
        exact Tame.of_admitted hd.2
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      refine ih h ?_
      intro a ha
      rw [accesses_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact old a ha
      · obtain ⟨re, hre, e⟩ := List.mem_filterMap.mp ha
        unfold RowEvent.ofWrite at hre
        split at hre
        · rcases List.mem_cons.mp hre with rfl | hre
          · simp at e
            subst e
            simp only [Access.defined, Bool.and_eq_true] at hd
            exact Tame.of_admitted hd.2
          · obtain rfl := List.mem_singleton.mp hre
            simp at e
        · obtain rfl := List.mem_singleton.mp hre
          simp at e
          subst e
          simp only [Access.defined, Bool.and_eq_true] at hd
          exact Tame.of_admitted hd.2
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i old' hd hg
      split at h
      · refine ih _ h ?_
        intro a ha
        rw [accesses_append] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact old a ha
        · simp [RowEvent.accesses] at ha
          subst ha
          simp only [Access.defined, Bool.and_eq_true] at hd
          exact Tame.of_admitted hd.2
      · split at h
        · refine ih _ h ?_
          intro a ha
          rw [accesses_append] at ha
          rcases List.mem_append.mp ha with ha | ha
          · exact old a ha
          · simp [RowEvent.accesses] at ha
            subst ha
            simp only [Access.defined, Bool.and_eq_true] at hd
            exact Tame.of_admitted hd.2
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact old

/-! ## A step's decomposition -/

variable [Code C P] {c : C}

/-- A step of a strand that runs rows is a step it owes, or its row's. -/
theorem stepSplit {env' : Env} {x x' : Machine P} {s : StrandId}
    (mode : ∀ t, x.strand? s = some t → t.mode = .run) (step : stepBy c env' x s = some x') :
    ∃ t u e, x.strand? s = some t ∧ x.ended = none ∧ x.exhausted env' = false ∧
      t.completed = false ∧ x' = commit u e ∧
      ((∃ p rest, t.pending = p :: rest ∧
          pendingStep x { t with steps := t.steps + 1, pending := rest } p = .next u e) ∨
       (t.pending = [] ∧ rowStep c env' x { t with steps := t.steps + 1 } = .next u e)) := by
  obtain ⟨u, e, raw⟩ := stepBy_next step
  have eq : x' = commit u e := by
    simp only [stepBy, raw] at step
    split at step
    · exact (Option.some.inj step).symm
    · contradiction
  obtain ⟨live, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  refine ⟨t, u, e, found, live, room, active, eq, ?_⟩
  cases hp : t.pending with
  | cons p rest =>
    rw [stepStrand_pending live found active room hp] at raw
    exact .inl ⟨p, rest, rfl, raw⟩
  | nil =>
    rw [stepStrand_row live found active room hp (mode t found)] at raw
    rw [hp] at raw
    exact .inr ⟨rfl, raw⟩

/-- A row step runs its frame's row to a control. -/
theorem rowSplit {env' : Env} {x u : Machine P} {t : Strand P} {e : List Effect}
    (raw : rowStep c env' x { t with steps := t.steps + 1 } = .next u e) :
    ∃ f fs store evs ctl, t.frames = f :: fs ∧
      execRow t.reach (Code.rowAt c f.point f.act) x.store [] = .ok store evs ctl ∧
      applyControl env' (x.afterRow t.id store evs) { t with steps := t.steps + 1 } f fs ctl
        (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next u e := by
  cases frames : t.frames with
  | nil => simp [rowStep, frames] at raw
  | cons f fs =>
    cases row : execRow t.reach (Code.rowAt c f.point f.act) x.store [] with
    | stuck why =>
      have stuck : rowStep c env' x { t with steps := t.steps + 1 } = .stop (.stuck why) := by
        simp only [rowStep, frames, Strand.reach] at row ⊢
        rw [row]
      rw [stuck] at raw
      cases raw
    | ok store evs ctl =>
      have eqn : rowStep c env' x { t with steps := t.steps + 1 } =
          applyControl env' (x.afterRow t.id store evs) { t with steps := t.steps + 1 } f fs ctl
            (RowEvent.accesses evs)
            (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
        simp only [rowStep, frames, Strand.reach] at row ⊢
        rw [row] <;> rfl
      rw [eqn] at raw
      refine ⟨f, fs, store, evs, ctl, rfl, row, ?_⟩
      rw [← frames]
      exact raw

end ChildEvents
end Kernel
