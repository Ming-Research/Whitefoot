module

public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.RowPrefix
public import Whitefoot.StampedRow
public import Whitefoot.LedPlaces

/-! # What a step keeps above a place it does not write

A root there throughout changes by the writes the events name
(`FrameStep.Rel.edits`), and between two machines of one execution so does it
by those of the whole trace between them (`reaches_path`). The step of a type
[PRE-1] reads less of the values above a place than what they hold: which
variant each is and how many parts it has, its head (`SameHead`). A write below
a value keeps both. So the head of every place that no event writes or consumes
at that place or above it is kept (`Path.heads`). An event at a strict ancestor
of a place ends every reference to the place [REF-2]; the heads above a place
that no event ended are therefore the ones they were (`Path.above`), and so are
those above each place a reference refers to that is still valid
(`Path.valid`). -/

@[expose] public section


namespace Kernel

open RowKept (Edit SameHead)

theorem RowKept.SameHead.symm {x y : Option Held} (h : SameHead x y) : SameHead y x := by
  cases h with
  | same => exact .same _
  | agg len => exact .agg len.symm
  | keyed eq => exact .keyed eq.symm

theorem RowKept.SameHead.trans {x y z : Option Held} (h : SameHead x y) (k : SameHead y z) : SameHead x z := by
  cases h with
  | same => exact k
  | agg len =>
    cases k with
    | same => exact .agg len
    | agg len' => exact .agg (len.trans len')
  | keyed numbers =>
    cases k with
    | same => exact .keyed numbers
    | keyed numbers' => exact .keyed (numbers'.trans numbers)

namespace StepHeads

open FrameStep

variable {P : Type} {s : StrandId} {m n : Machine P}

/-- An event of the list writes or consumes `q` or a place above it. -/
def Covered (new : List Event) (q : Place) : Prop :=
  ∃ e ∈ new, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place.covers q = true

/-- The activation that holds `q`, where one does, is in both machines. -/
def Alive (a m : Machine P) (q : Place) : Prop :=
  ∀ act name, q.root = .binding act name → act ∈ a.store.acts ∧ act ∈ m.store.acts

/-- Writes none of which covers a place keep its head. -/
theorem edits_head {S : Place → Option Held → Prop} {r : Root} {s t : Store} {q : Place} (ed : Edits S r s t)
    (root : q.root = r) (off : ∀ p w, S p w → p.covers q ≠ true) : SameHead (s.get? q) (t.get? q) := by
  induction ed with
  | refl => exact .same _
  | put _ here _ put ih => exact ih.trans (Edit.head (.inr ⟨_, put⟩) (off _ _ here))
  | @same t u _ eq ih =>
    have value : u.get? q = t.get? q := get?_of_root (by rw [root]; exact eq)
    rw [value]
    exact ih

/-! ## An execution -/

/-- What the machines between `m` and `n` keep of the trace, the activations
and the roots. -/
structure Path (m n : Machine P) : Prop where
  trace : m.trace.toList <+: n.trace.toList
  numbered : ∀ act ∈ n.store.acts, act ∈ m.store.acts ∨ ¬ Allocated m act
  grow : ∀ act, Allocated m act → Allocated n act
  edits : ∀ r, (∀ act name, r = .binding act name → act ∈ m.store.acts ∧ act ∈ n.store.acts) →
    Edits (FrameStep.WrittenAt (stepEvents m n)) r m.store n.store

theorem Path.refl (m : Machine P) : Path m m :=
  ⟨List.prefix_refl _, fun _ ha => .inl ha, fun _ al => al, fun _ _ => .refl⟩

theorem Path.of_rel (h : FrameStep.Rel s m n) : Path m n where
  trace := h.trace
  numbered := h.numbered
  grow := fun _ al => ⟨Nat.lt_of_lt_of_le al.1 (h.grow _).1, reservedGrow al.2 (fun y => (h.grow y).2)⟩
  edits := h.edits

/-- The events of two ways, one after the other. -/
theorem Path.events {k : Machine P} (p : Path m n) (r : Path n k) :
    stepEvents m k = stepEvents m n ++ stepEvents n k := by
  obtain ⟨es, eq⟩ := r.trace
  have later : stepEvents n k = es := by
    unfold stepEvents
    rw [← eq, ← Array.length_toList, List.drop_left]
  rw [later]
  exact stepEvents_extend p.trace eq.symm

theorem Path.trans {k : Machine P} (h : Inv m) (p : Path m n) (r : Path n k) : Path m k := by
  refine ⟨p.trace.trans r.trace, ?_, fun act al => r.grow act (p.grow act al), ?_⟩
  · intro act ha
    rcases r.numbered act ha with mid | new
    · exact p.numbered act mid
    · exact .inr fun al => new (p.grow act al)
  · intro root live
    have mid : ∀ act name, root = .binding act name → act ∈ n.store.acts := fun act name eq => by
      obtain ⟨old, now⟩ := live act name eq
      rcases r.numbered act now with yes | new
      · exact yes
      · exact absurd (p.grow act (h.acts act old)) new
    rw [p.events r]
    exact ((p.edits root fun act name eq => ⟨(live act name eq).1, mid act name eq⟩).mono FrameStep.WrittenAt.left).trans
      ((r.edits root fun act name eq => ⟨mid act name eq, (live act name eq).2⟩).mono FrameStep.WrittenAt.right)

theorem reaches_path {C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (path : Reaches c env m n) (h : Inv m) : Path m n := by
  induction path with
  | refl => exact .refl _
  | step m m' m'' src first _ ih =>
    have rel := stepAt_rel h first
    exact (Path.of_rel rel).trans h (ih rel.now)

/-- The machine just after a row's events is on the way too. -/
theorem Path.row (h : Inv m) (p : Path m n) (now : Inv n) {r : StrandReach} {code : Row P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (ok : execRow r code n.store [] = .ok t evs ctl) (y : StrandId) :
    Path m (n.afterRow y t evs) :=
  p.trans h (Path.of_rel (by
    have rel := (FrameStep.Rel.refl (s := y) now).row (y := y) (stamp := ⟨none, [], none⟩) ok
    rw [WindowStamp.kinds_none] at rel
    exact rel))

/-- `n` keeps the head of every place of `m` that no event since covers. -/
theorem Path.heads (p : Path m n) (q : Place) (live : Alive m n q) :
    SameHead (m.store.get? q) (n.store.get? q) ∨ Covered (stepEvents m n) q := by
  by_cases covered : Covered (stepEvents m n) q
  · exact .inr covered
  · refine .inl (edits_head (p.edits q.root live) rfl fun p w here over => covered ?_)
    obtain ⟨e, he, x, kind, writes, rfl, _⟩ := here
    exact ⟨e, he, x, kind, writes, over⟩

/-- An event that writes or consumes a strict ancestor of `z` ends a reference
to `z` [REF-2]. -/
theorem covered_ends_for (binding : Option (Root × List Place × RefSupport)) {e : Event} {x : Access} {q z : Place} (kind : e.kind = .access x)
    (writes : x.writes = true) (covers : x.place.covers q = true) (above : q.covers z = true)
    (lt : q.path.length < z.path.length) :
    ∃ ev, invEvOf (fun _ => none) e binding = some ev ∧ invalidates machineRel ev z = true := by
  have over := ov_covers_trans covers above
  have shorter : x.place.path.length < z.path.length :=
    Nat.lt_of_le_of_lt (ov_covers_iff.mp covers).2.length_le lt
  obtain ⟨root, pre⟩ := ov_covers_iff.mp over
  have proper : invalidates machineRel (.write x.place) z = true := by
    simp [invalidates, machineRel, root, shorter, List.isPrefixOf_iff_prefix.mpr pre]
  have eaten : invalidates machineRel (.consume x.place) z = true := over
  unfold invEvOf
  rw [kind]
  dsimp only
  cases hk : x.kind with
  | read => simp [Access.writes, hk] at writes
  | write => exact ⟨_, rfl, proper⟩
  | consume =>
    refine ⟨_, rfl, ?_⟩
    split <;> split <;> first | exact proper | exact eaten

theorem covered_ends (r : Root) (ts : List Place) (base : RefSupport) {e : Event} {x : Access} {q z : Place} (kind : e.kind = .access x)
    (writes : x.writes = true) (covers : x.place.covers q = true) (above : q.covers z = true)
    (lt : q.path.length < z.path.length) :
    ∃ ev, invEvOf (fun _ => none) e (some (r, ts, base)) = some ev ∧ invalidates machineRel ev z = true :=
  covered_ends_for _ kind writes covers above lt

/-- On the way from one machine to another, the head of every place above `z` is
kept where no event between them ends a reference to `z`. -/
theorem Path.above {binding : Option (Root × List Place × RefSupport)} (path : Path m n) {z : Place} (live : Alive m n z)
    (spared : ∀ e ∈ stepEvents m n, ∀ ev, invEvOf (fun _ => none) e binding = some ev →
      invalidates machineRel ev z = false)
    {q : Place} (above : q.covers z = true) (lt : q.path.length < z.path.length) :
    SameHead (m.store.get? q) (n.store.get? q) := by
  have root := (ov_covers_iff.mp above).1
  rcases path.heads q (fun act name r => live act name (root.trans r)) with
    same | ⟨e, he, x, kind, writes, covers⟩
  · exact same
  · obtain ⟨ev, is, ends⟩ := covered_ends_for binding kind writes covers above lt
    rw [spared e he ev is] at ends
    cases ends

/-- No event after a reference was put into a root ends it, where the root's
reference is valid [REF-2]. -/
theorem spared_after {h : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid h r = true) (last : lastBind h r = some (i, ts, base)) {k : Nat} (later : i < k)
    {e : Event} (at_ : h[k]? = some e) {ev : InvEv Place Root} (is : invEvOf (fun _ => none) e (some (r, ts, base)) = some ev)
    {z : Place} (mem : z ∈ ts) : invalidates machineRel ev z = false := by
  simp only [refValid, refValidWith, survivesWith, last, List.all_eq_true, List.mem_filter, List.mem_range] at valid
  have inside : k < h.size := (Array.getElem?_eq_some_iff.1 at_).1
  have here := valid k ⟨inside, decide_eq_true later⟩
  rw [at_] at here
  simp only [is, Bool.and_eq_true, Bool.not_eq_true'] at here
  exact Bool.eq_false_iff.2 (List.any_eq_false.1 here.2.1.1 z mem)

/-- Every event since `m` spares each target of a reference still valid at `n`
whose last binding predates those events. -/
theorem spared_since {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {z : Place} (mem : z ∈ ts) : ∀ e ∈ stepEvents m n, ∀ ev, invEvOf (fun _ => none) e (some (r, ts, base)) = some ev →
      invalidates machineRel ev z = false := by
  intro e he ev is
  obtain ⟨j, at_⟩ := List.getElem?_of_mem he
  unfold stepEvents at at_
  rw [List.getElem?_drop, Array.getElem?_toList] at at_
  exact spared_after valid last (Nat.lt_of_lt_of_le old (Nat.le_add_right _ _)) at_ is mem

/-- So no such event writes at or above a place strictly above a target. -/
theorem spared_apart {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {q z : Place} (mem : z ∈ ts) {e : Event} (he : e ∈ stepEvents m n) {x : Access} (kind : e.kind = .access x)
    (writes : x.writes = true) (covers : x.place.covers q = true) (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : False := by
  obtain ⟨ev, is, ended⟩ := covered_ends r ts base kind writes covers above lt
  rw [spared_since valid last old mem e he ev is] at ended
  cases ended

/-- A reference that a root had at the machine `m` and that is valid at a later
one keeps the head of every value above each place it refers to. -/
theorem Path.valid (path : Path m n) {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {z : Place} (mem : z ∈ ts) (live : Alive m n z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : SameHead (m.store.get? q) (n.store.get? q) :=
  path.above live (spared_since valid last old mem) above lt

theorem support_hit {base : RefSupport} {z : Place} (mem : z ∈ base.places)
    {e : Event} {x : Access} (kind : e.kind = .access x) (writes : x.writes = true)
    (over : x.place.covers z = true) :
    ∃ ev, invEvOf (fun _ => none) e = some ev ∧ base.endedBy ev = true := by
  unfold invEvOf
  rw [kind]
  dsimp only
  have hit : base.endedBy (.write x.place) = true :=
    List.any_eq_true.mpr ⟨z, mem, over⟩
  cases hk : x.kind with
  | read => simp [Access.writes, hk] at writes
  | write => exact ⟨_, rfl, hit⟩
  | consume =>
    refine ⟨_, rfl, ?_⟩
    split
    · exact hit
    · exact List.any_eq_true.mpr ⟨z, mem, over⟩

theorem spared_support {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {z : Place} (mem : z ∈ base.places) {e : Event} (he : e ∈ stepEvents m n)
    {x : Access} (kind : e.kind = .access x) (writes : x.writes = true) (over : x.place.covers z = true) :
    False := by
  obtain ⟨j, at_⟩ := List.getElem?_of_mem he
  unfold stepEvents at at_
  rw [List.getElem?_drop, Array.getElem?_toList] at at_
  have inside := (Array.getElem?_eq_some_iff.mp at_).1
  have later := Nat.lt_of_lt_of_le old (Nat.le_add_right m.trace.size j)
  simp only [refValid, refValidWith, survivesWith, last, List.all_eq_true, List.mem_filter, List.mem_range] at valid
  have here := valid _ ⟨inside, decide_eq_true later⟩
  have ends : ∃ ev, invEvOf (fun _ => none) e (some (r, ts, base)) = some ev ∧ base.endedBy ev = true := by
    unfold invEvOf
    rw [kind]
    dsimp only
    have hit : base.endedBy (.write x.place) = true :=
      List.any_eq_true.mpr ⟨z, mem, over⟩
    cases hk : x.kind with
    | read => simp [Access.writes, hk] at writes
    | write => exact ⟨_, rfl, hit⟩
    | consume =>
      refine ⟨_, rfl, ?_⟩
      split
      · exact hit
      · exact List.any_eq_true.mpr ⟨z, mem, over⟩
  obtain ⟨ev, is, hit⟩ := ends
  simp [at_, is, hit] at here

/-- A write at the base of a range or a selecting set itself ends the
reference, even when the range has no elements [REF-2]. -/
theorem Path.support (path : Path m n) {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (valid : refValid n.trace r = true) (last : lastBind n.trace r = some (i, ts, base)) (old : i < m.trace.size)
    {z : Place} (mem : z ∈ base.places) (live : Alive m n z) {q : Place} (above : q.covers z = true) :
    SameHead (m.store.get? q) (n.store.get? q) := by
  have root := (ov_covers_iff.mp above).1
  rcases path.heads q (fun act name eq => live act name (root.trans eq)) with
    same | ⟨e, he, x, kind, writes, covers⟩
  · exact same
  exact (spared_support valid last old mem he kind writes (ov_covers_trans covers above)).elim

/-- The tag of the value at a place is part of its head. -/
theorem head_tag {s t : Store} {q : Place} (h : SameHead (s.get? q) (t.get? q)) : tagAt t q = tagAt s q := by
  unfold tagAt ownedAt
  generalize s.get? q = x at h ⊢
  generalize t.get? q = y at h ⊢
  cases h <;> rfl

end StepHeads
end Kernel
