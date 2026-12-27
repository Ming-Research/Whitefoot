import Whitefoot.CallProof.Beginnings
import Whitefoot.CallProof.CallReach
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.OwnProofs.RowSteps

/-!
# What no write has covered since a store is as it was there [EFF-2]

`S` is a store an execution had, `D` holds of places, and `Z` of the roots of
interest. Where each write made since `S` at a root of `Z` lies under a place of
`D`, a place at such a root that no place of `D` covers has one node in `S` and
now (`SameNode`). Whether a write lies there can rest on what held before it, so
both are shown together: over the accesses of one row (`row_outside`) and over
the steps of an execution (`turns_outside`).
-/

namespace Kernel
namespace CallProof

variable {C P : Type}

/-- The node of a place's content, which a write changes only from over the
place. -/
def nodeSight : FrameStep.Sight where
  Seen := Option Owned
  see := fun h => (ownedOf h).map Owned.node
  over := Place.covers
  put := by
    intro s s' p q w put ne
    cases cov : p.covers q with
    | true => rfl
    | false =>
      refine absurd ?_ ne
      have same := StateProof.FollowsProof.node_put put cov
      rw [StateProof.Writes.ownedAt_eq, StateProof.Writes.ownedAt_eq] at same
      exact same
  whole := by
    intro r q hr
    simp [Place.covers, hr, List.isPrefixOf]

theorem sameNode_iff {S s : Store} {p : Place} :
    SameNode S s p ↔ nodeSight.see (S.get? p) = nodeSight.see (s.get? p) := by
  show (ownedAt S p).map Owned.node = (ownedAt s p).map Owned.node ↔ _
  rw [StateProof.Writes.ownedAt_eq, StateProof.Writes.ownedAt_eq]
  exact Iff.rfl

theorem SameNode.refl (S : Store) (p : Place) : SameNode S S p := rfl

theorem SameNode.trans {S s t : Store} {p : Place} (h : SameNode S s p) (k : SameNode s t p) : SameNode S t p :=
  Eq.trans h k

/-- At each root of `Z`, a place that no place of `D` covers has one node in
the two stores. -/
def KeptOutside (Z : Root → Prop) (D : Place → Prop) (S s : Store) : Prop :=
  ∀ q, Z q.root → ¬ UnderWritten D q → SameNode S s q

/-- Each write at a root of `Z` lies under a place of `D`. -/
def WritesUnder (Z : Root → Prop) (D : Place → Prop) (accs : List Access) : Prop :=
  ∀ a ∈ accs, a.writes = true → Z a.place.root → UnderWritten D a.place

variable {Z : Root → Prop} {D : Place → Prop} {S : Store}

/-- One put at a place under `D`, or at no root of `Z`, keeps what is outside. -/
theorem KeptOutside.put {s t : Store} {p : Place} {w : Option Held} (h : KeptOutside Z D S s)
    (put : s.put p w = some t) (under : Z p.root → UnderWritten D p) : KeptOutside Z D S t := by
  intro q hq out
  refine (h q hq out).trans ?_
  refine Classical.byContradiction fun ne => ?_
  have over : p.covers q = true := nodeSight.put put fun e => ne (sameNode_iff.mpr e.symm)
  have root : q.root = p.root := (ov_covers_iff.mp over).1
  exact out ((under (root ▸ hq)).trans over)

/-- **Over a row.** `start` runs from the store `initial`, where what is outside
is as in `S`. If each write lies under `D` wherever those before it do and what
is outside was still kept, all of them do, and what is outside is kept. -/
theorem row_outside {r : StrandReach} {point : P} {start : Row P} {initial final : Store} {events : List RowEvent}
    {ctl : Control P} (ok : execRow r start initial [] = .ok final events ctl) (base : KeptOutside Z D S initial)
    (placed : ∀ (k : Nat) (a : Access) (now : Store), (RowEvent.accesses events)[k]? = some a →
      start.storeBefore r point initial k = some now → a.writes = true → Z a.place.root → KeptOutside Z D S now →
      WritesUnder Z D ((RowEvent.accesses events).take k) → UnderWritten D a.place) :
    KeptOutside Z D S final ∧ WritesUnder Z D (RowEvent.accesses events) := by
  refine execRow_induction r start initial final events ctl ok
    (fun s acc => KeptOutside Z D S s ∧ WritesUnder Z D (RowEvent.accesses acc)) ⟨base, fun a ha => ?_⟩ ?_
  · simp [RowEvent.accesses] at ha
  · intro row s acc a added next t path move rest old
    obtain ⟨kept, under⟩ := old
    obtain ⟨more, all⟩ := own_execRow_extends r _ _ _ _ _ _ rest
    have accs : RowEvent.accesses events = RowEvent.accesses acc ++ a :: RowEvent.accesses more := by
      rw [all, RowEvent.accesses_append, RowEvent.accesses_append, move.one_access, List.append_assoc]
      rfl
    have here : (RowEvent.accesses events)[(RowEvent.accesses acc).length]? = some a := by
      rw [accs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have before : (RowEvent.accesses events).take (RowEvent.accesses acc).length = RowEvent.accesses acc := by
      rw [accs, List.take_left]
    have this : a.writes = true → Z a.place.root → UnderWritten D a.place := fun writes root =>
      placed _ a s here (path.storeBefore (point := point)) writes root kept (before.symm ▸ under)
    refine ⟨?_, fun b hb writes root => ?_⟩
    · rcases move.storeEffect with ⟨same, _⟩ | ⟨v, put, kind, _⟩
      · rw [same]
        exact kept
      · exact kept.put put (this (by simp [Access.writes, kind]))
    · rw [RowEvent.accesses_append, move.one_access] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact under b hb writes root
      · obtain rfl := List.mem_singleton.mp hb
        exact this writes root

/-- Each writing access among a step's events, at a root of `Z`, lies under a
place of `D`. -/
def StepUnder (Z : Root → Prop) (D : Place → Prop) (m m' : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m', ∀ a : Access, e.kind = .access a → a.writes = true → Z a.place.root → UnderWritten D a.place

/-- A step whose writes at the roots of `Z` lie under `D`, and that begins and
ends no activation with a binding among them, keeps what is outside. -/
theorem KeptOutside.step [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (h : KeptOutside Z D S m.store) (inv : FrameStep.Inv m) (step : stepAt c env m src = some m')
    (acts : ∀ a x, Z (.binding a x) → (a ∈ m.store.acts ↔ a ∈ m'.store.acts)) (under : StepUnder Z D m m') :
    KeptOutside Z D S m'.store := by
  intro q hq out
  refine (h q hq out).trans ?_
  refine Classical.byContradiction fun ne => ?_
  rcases (FrameStep.stepAt_rel inv step).store nodeSight q fun e => ne (sameNode_iff.mpr e.symm) with
    ⟨e, he, a, kind, writes, over⟩ | ⟨act, x, root, moved⟩
  · have over : a.place.covers q = true := over
    have root : q.root = a.place.root := (ov_covers_iff.mp over).1
    exact out ((under e he a kind writes (root ▸ hq)).trans over)
  · exact moved (acts act x (root ▸ hq))

/-- **Over an execution.** From turn `j`, whose store is `S`, to turn `n`: if
the writes of each step at the roots of `Z` lie under `D` wherever those of the
steps before it do and what is outside was still kept, all of them do, and what
is outside is kept. -/
theorem turns_outside [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p j : Nat} (run : RunTo c env ms p)
    (start : (ms j).store = S)
    (acts : ∀ i, j ≤ i → i < p → ∀ a x, Z (.binding a x) → (a ∈ (ms i).store.acts ↔ a ∈ (ms (i + 1)).store.acts))
    (placed : ∀ i, j ≤ i → i < p → (∀ i', j ≤ i' → i' ≤ i → KeptOutside Z D S (ms i').store) →
      (∀ i', j ≤ i' → i' < i → StepUnder Z D (ms i') (ms (i' + 1))) → StepUnder Z D (ms i) (ms (i + 1))) :
    ∀ n, j ≤ n → n ≤ p → KeptOutside Z D S (ms n).store ∧
      ∀ i, j ≤ i → i < n → StepUnder Z D (ms i) (ms (i + 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le upto
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · refine ⟨fun q _ _ => ?_, fun i hi hn => absurd (Nat.lt_of_le_of_lt hi hn) (Nat.lt_irrefl _)⟩
      rw [start]
      exact .refl _ _
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have le' : j ≤ n := by omega
      have old := ih n (Nat.lt_succ_self _) le' (Nat.le_of_succ_le upto)
      have under := placed n le' upto
        (fun i' h h' => (ih i' (Nat.lt_succ_of_le h') h (Nat.le_trans h' (Nat.le_of_succ_le upto))).1) old.2
      obtain ⟨src, step⟩ := run.2 n upto
      have reach : Reaches c env (Machine.start c) (ms n) := run.started (Nat.le_of_succ_le upto)
      refine ⟨old.1.step (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step (acts n le' upto) under,
        fun i hi hn => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | lt'
      · exact under
      · exact old.2 i hi lt'

end CallProof
end Kernel
