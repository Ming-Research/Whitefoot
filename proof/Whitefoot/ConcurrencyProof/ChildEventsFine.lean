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

/-- An event that is no creation. -/
def NoCreate (k : EvKind) : Prop := ∀ o, k ≠ EvKind.create o

/-- The access an event makes at a frozen value's or a word's root is a write
of an object born in the subtree of `z`. -/
def Fine (z : StrandId) (k : EvKind) : Prop :=
  ∀ (a : Access) (o : ObjId), k = EvKind.access a →
    (a.place.root = Root.frozen o ∨ a.place.root = Root.word o) → a.kind = .write ∧ z <+: o.1

theorem Fine.of_nonAcc {z : StrandId} {k : EvKind} (h : NonAcc k) : Fine z k :=
  fun a _ e _ => absurd e (h a)

/-- The access events of a write. -/
theorem ofWrite_kinds {a : Access} {p : Place} {v : Held} :
    ∀ k ∈ EvKind.ofWrite a p v, k = EvKind.access a ∨ ∃ r ts b, k = EvKind.refBind r ts b := by
  intro k hk
  unfold EvKind.ofWrite at hk
  obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
  unfold RowEvent.ofWrite at hre
  split at hre
  · rcases List.mem_cons.mp hre with rfl | hre
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp hre
      exact .inr ⟨_, _, _, rfl⟩
  · obtain rfl := List.mem_singleton.mp hre
    exact .inl rfl

/-- A write that is not a claim, admitted by its root, is not at a frozen
value's root or at a word. -/
theorem admitted_write_not_object {a : Access} {hs : List ObjId} (hw : a.kind = .write)
    (hc : a.claim = false) (h : a.admitted hs = true) {o : ObjId} :
    a.place.root ≠ Root.frozen o ∧ a.place.root ≠ Root.word o := by
  unfold Access.admitted at h
  constructor <;> intro e <;> rw [e] at h <;> simp [hw, hc] at h

theorem fine_ofWrite {z : StrandId} {s : Store} {hs : List ObjId} {p : Place} {v : Held}
    (hd : ({ kind := .write, place := p } : Access).defined s hs = true) :
    ∀ k ∈ EvKind.ofWrite ({ kind := .write, place := p } : Access) p v, Fine z k := by
  intro k hk a o hka hroot
  rcases ofWrite_kinds k hk with e | ⟨r, ts, b, e⟩
  · rw [e] at hka
    have ha : a = { kind := .write, place := p } := (EvKind.access.inj hka).symm
    subst ha
    simp only [Access.defined, Bool.and_eq_true] at hd
    have no := admitted_write_not_object (a := { kind := .write, place := p }) (hs := hs)
      rfl rfl hd.2 (o := o)
    rcases hroot with h | h
    · exact absurd h no.1
    · exact absurd h no.2
  · rw [e] at hka
    cases hka

theorem bindEvents_refBind (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, ∃ r ts b, k = EvKind.refBind r ts b := by
  intro k hk
  unfold bindEvents at hk
  obtain ⟨⟨name, v⟩, _, h⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at h
  | some ts =>
    simp [ht] at h
    subst h
    exact ⟨_, _, _, rfl⟩

theorem bindEvents_nonAcc (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, NonAcc k := by
  intro k hk
  obtain ⟨r, ts, b, rfl⟩ := bindEvents_refBind act args k hk
  exact fun _ e => nomatch e

theorem activationEnd_nonAcc (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, NonAcc k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  exact fun _ e => nomatch e

theorem bindEvents_noCreate (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, NoCreate k := by
  intro k hk
  obtain ⟨r, ts, b, rfl⟩ := bindEvents_refBind act args k hk
  exact fun _ e => nomatch e

/-! ## The operations a control composes -/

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

theorem addsLaunch {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat}
    (hs : ∀ c, R (EvKind.start c)) (hb : ∀ act args, ∀ k ∈ bindEvents act args, R k)
    (h : Adds R m n) : Adds R m (startMembers n y o site cells r i entries).1 := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine Adds.emit (Adds.same h ?_) ?_
    · rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hs _
      · exact hb _ _ k hk

end Operations

section FineOperations

variable {z : StrandId} {m n u : Machine P} {s : StrandId} {x : ObjId} {ps : List Pending}
  {hs : List ObjId} {p : Place} {v : Held}

theorem fineNonAcc (k : EvKind) (h : NonAcc k) : Fine z k := Fine.of_nonAcc h

theorem fineWrite (h : Adds (Fine z) m n) (ok : lifecycleWrite n s hs p v = .ok u) :
    Adds (Fine z) m u := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i store hd put
    cases ok
    exact (h.store _).emit (fine_ofWrite hd)
  · cases ok

theorem fineWrites {pairs : List (Place × Held)} (h : Adds (Fine z) m n)
    (ok : writePairs n s hs pairs = .ok u) : Adds (Fine z) m u := by
  induction pairs generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨q, w⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i y hy
      exact ih (fineWrite h hy) ok
    · cases ok

theorem fineCreate {k : ObjKind} {walk : Owned → List ObjId} {val : Owned}
    (hx : z <+: x.1) (h : Adds (Fine z) m n) (ok : create n s hs x k walk val p = .ok u) :
    Adds (Fine z) m u := by
  unfold create at ok
  refine fineWrite (Adds.emit (Adds.same h ?_) ?_) ok
  · rfl
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Fine.of_nonAcc (fun _ e => nomatch e)
    · intro a o hka hroot
      have ha : a = { kind := .write, place := ⟨k.root x, []⟩ } := (EvKind.access.inj hka).symm
      subst ha
      refine ⟨rfl, ?_⟩
      rcases hroot with h' | h' <;> cases k <;> simp [ObjKind.root] at h' <;> subst h' <;> exact hx

theorem fineShare (h : Adds (Fine z) m n) (ok : share n s hs x p = .ok u) : Adds (Fine z) m u := by
  unfold share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  refine fineWrite (Adds.emit (h.obj _ _) ?_) ok
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact Fine.of_nonAcc (fun _ e => nomatch e)

/-- The end of life of an object no close receives appends only its record. -/
theorem addsLife {R : EvKind → Prop} (nonacc : ∀ k, NonAcc k → R k) (h : Adds R m n)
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

end FineOperations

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

/-- The events of a row's accesses and records, which are no creation. -/
theorem afterRow_adds {R : EvKind → Prop} (hrow : ∀ re : RowEvent, R re.toEvKind) (x : Machine P)
    (s : StrandId) (store : Store) (evs : List RowEvent) : Adds R x (x.afterRow s store evs) := by
  unfold Machine.afterRow
  refine Adds.claims (Adds.emit (Adds.store (Adds.refl x) store) ?_) _
  intro k hk
  obtain ⟨re, _, rfl⟩ := List.mem_map.mp hk
  exact hrow re

end ChildEvents
end Kernel
