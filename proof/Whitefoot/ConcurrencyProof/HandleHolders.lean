import Whitefoot.ConcurrencyProof.HandleStores
import Whitefoot.ConcurrencyProof.ReplayRelease
import Whitefoot.OwnProofs.StrandCount

/-! # Comparing how many handles two machines hold (#1949)

`fewer` counts by holder: where each holder of a machine `a` holds a handle of
the object in a machine `b` too, and the same result, `b` holds at least as
many (`handlesHeld`), and more where a further holder has one. The places are
counted by consuming one handle in both stores at a time (`stores`), the
strands by their identities (`sums`). The rest says what the events of a step
leave of an object's count.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace HandleSteps

open FrameStep HandleCount StrandCount

/-! ## Sums over lists with identities -/

section
variable {α ι : Type} {id : α → ι} {f g : α → Nat}

/-- Every counted entry of `xs` has one of its identity in `ys` that counts as
much. -/
def Matched (id : α → ι) (f g : α → Nat) (xs ys : List α) : Prop :=
  ∀ x ∈ xs, f x ≠ 0 → ∃ y ∈ ys, id y = id x ∧ f x ≤ g y

theorem Matched.without {xs l r : List α} {y : α} (h : Matched id f g xs (l ++ y :: r))
    (other : ∀ x ∈ xs, id y ≠ id x) : Matched id f g xs (l ++ r) := by
  intro x hx nz
  obtain ⟨z, hz, same, le⟩ := h x hx nz
  refine ⟨z, ?_, same, le⟩
  rcases List.mem_append.mp hz with hz | hz
  · exact List.mem_append_left _ hz
  · rcases List.mem_cons.mp hz with e | hz
    · exact absurd (e ▸ same) (other x hx)
    · exact List.mem_append_right _ hz

theorem sums : ∀ (xs ys : List α), (xs.map id).Nodup → Matched id f g xs ys →
    (xs.map f).sum ≤ (ys.map g).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    have rest : Matched id f g xs ys := fun x' hx => h x' (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons]
    by_cases zero : f x = 0
    · rw [zero, Nat.zero_add]
      exact sums xs ys nd.2 rest
    · obtain ⟨y, hy, same, le⟩ := h x List.mem_cons_self zero
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hy
      have ih := sums xs (l ++ r) nd.2 (rest.without fun x' hx e =>
        nd.1 (List.mem_map.mpr ⟨x', hx, e.symm.trans same⟩))
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem sums_lt {w : α} : ∀ (xs ys : List α), (xs.map id).Nodup → Matched id f g xs ys → w ∈ ys →
    0 < g w → (∀ x ∈ xs, id x = id w → f x < g w) → (xs.map f).sum < (ys.map g).sum
  | [], ys, _, _, hw, pos, _ => by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hw
    simp only [List.map_nil, List.sum_nil, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  | x :: xs, ys, nd, h, hw, pos, less => by
    rw [List.map_cons, List.nodup_cons] at nd
    have rest : Matched id f g xs ys := fun x' hx => h x' (List.mem_cons_of_mem _ hx)
    have apart : ∀ x' ∈ xs, id x' ≠ id x := fun x' hx e => nd.1 (List.mem_map.mpr ⟨x', hx, e⟩)
    have less' : ∀ x' ∈ xs, id x' = id w → f x' < g w := fun x' hx => less x' (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons]
    by_cases eq : id x = id w
    · have lt := less x List.mem_cons_self eq
      obtain ⟨l, r, rfl⟩ := List.append_of_mem hw
      have ih := sums xs (l ++ r) nd.2 (rest.without fun x' hx e => apart x' hx (e.symm.trans eq.symm))
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · by_cases zero : f x = 0
      · rw [zero, Nat.zero_add]
        exact sums_lt xs ys nd.2 rest hw pos less'
      · obtain ⟨y, hy, same, le⟩ := h x List.mem_cons_self zero
        obtain ⟨l, r, rfl⟩ := List.append_of_mem hy
        have there : w ∈ l ++ r := by
          rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ hw
          · rcases List.mem_cons.mp hw with e | hw
            · exact absurd (e ▸ same.symm) eq
            · exact List.mem_append_right _ hw
        have ih := sums_lt xs (l ++ r) nd.2
          (rest.without fun x' hx e => apart x' hx (e.symm.trans same)) there pos less'
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
        omega

end

/-! ## The places of two stores -/

section
variable {t t' a b : Store} {o : ObjId} {p q : Place}

theorem in_pos (h : In t p o) : 0 < (storeHandles t).count o := by
  obtain ⟨w, mem, has⟩ := Store.handleAtRoot h (o := o) (by simp [Held.handleList, Owned.handles])
  exact List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, mem, has⟩)

/-- A store that counts a handle has a place that holds one. -/
theorem in_of_count (unique : Unique t) (h : (storeHandles t).count o ≠ 0) : ∃ p, In t p o := by
  obtain ⟨⟨r, w⟩, mem, has⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))
  have root := Store.root?_of_mem unique mem
  cases w with
  | owned v =>
    obtain ⟨d, found⟩ := HandlePlaces.owned_path v has
    have e := StorePut.get?_append t ⟨r, []⟩ d
    rw [show t.get? ⟨r, []⟩ = some (.owned v) from root] at e
    refine ⟨⟨r, d⟩, Eq.trans e ?_⟩
    cases d with
    | nil =>
      obtain rfl : v = .handle o := by simpa [Owned.at?] using found
      rfl
    | cons i d =>
      show (v.at? (i :: d)).map Held.owned = _
      rw [found]
      rfl
  | ref _ _ => exact absurd has List.not_mem_nil
  | range _ _ _ => exact absurd has List.not_mem_nil

/-- Under a place that is a handle no other place holds a value. -/
theorem in_leaf (h : In t p o) (h' : In t q o) (c : p.covers q = true) : q = p := by
  obtain ⟨root, d, path⟩ := ov_covers_iff.mp c
  have e := StorePut.get?_append t p d
  have g : t.get? p = some (.owned (.handle o)) := h
  rw [g, path, ← root] at e
  have h' : t.get? ⟨q.root, q.path⟩ = some (.owned (.handle o)) := h'
  rw [e] at h'
  cases d with
  | nil =>
    obtain ⟨r, l⟩ := p
    obtain ⟨r', l'⟩ := q
    obtain rfl : r' = r := root
    obtain rfl : l = l' := (List.append_nil l).symm.trans path
    rfl
  | cons i d => cases h'

theorem put_unique {w : Option Held} (unique : Unique t) (put : t.put q w = some t') : Unique t' := by
  obtain ⟨h, rfl, _⟩ := Occupancy.put_root put
  exact unique_set unique _ _

/-- A store that holds a handle at each place another does counts as many, and
more where it holds one at a further place. -/
theorem stores : ∀ (k : Nat) (a b : Store), (storeHandles a).count o = k → Unique a → Unique b →
    FrameStep.Bound a → FrameStep.Bound b → (∀ p, In a p o → In b p o) →
      k ≤ (storeHandles b).count o ∧ ((∃ p, In b p o ∧ ¬ In a p o) → k < (storeHandles b).count o)
  | 0, _, _, _, _, _, _, _, _ => ⟨Nat.zero_le _, fun ⟨_, h, _⟩ => in_pos h⟩
  | k + 1, a, b, count, ua, ub, ba, bb, sub => by
    obtain ⟨p, h⟩ := in_of_count (o := o) ua (by omega)
    have h' := sub p h
    obtain ⟨a', pa⟩ : ∃ s, a.put p none = some s :=
      StorePut.putDefined (x := none) (ReplayRelease.existsOfGet ba h) fun _ e => by cases e
    obtain ⟨b', pb⟩ : ∃ s, b.put p none = some s :=
      StorePut.putDefined (x := none) (ReplayRelease.existsOfGet bb h') fun _ e => by cases e
    have one : heldCount o (some (.owned (.handle o))) = 1 := by
      simp [heldCount, Held.handleList, Owned.handles]
    have ca := put_count ua pa o
    have cb := put_count ub pb o
    have ga : a.get? p = some (.owned (.handle o)) := h
    have gb : b.get? p = some (.owned (.handle o)) := h'
    rw [ga, one] at ca
    rw [gb, one] at cb
    have zero : heldCount o none = 0 := rfl
    rw [zero] at ca cb
    have none' := StateProof.get?_put_self pa
    have away : ∀ q, In a' q o → p.covers q ≠ true := fun q i c => Edit.none_under none' c i
    obtain ⟨le, lt⟩ := stores k a' b' (by omega) (put_unique ua pa) (put_unique ub pb)
      (put_bound pa ba (.inl rfl)) (put_bound pb bb (.inl rfl)) fun q i =>
        (Edit.apart pb (away q i)).mpr (sub q ((Edit.apart pa (away q i)).mp i))
    refine ⟨by omega, ?_⟩
    rintro ⟨q, i, no⟩
    have apart : p.covers q ≠ true := fun c => no (in_leaf h' i c ▸ h)
    have := lt ⟨q, (Edit.apart pb apart).mpr i, fun j => no ((Edit.apart pa apart).mp j)⟩
    omega

end

/-! ## The strands of two machines -/

section
variable {P : Type} {m a b : Machine P} {o : ObjId} {s : StrandId} {y z : Strand P}

/-- The handles counted in the result of `y`. -/
def ofResult (m : Machine P) (y : Strand P) (o : ObjId) : Nat :=
  if y.id ∈ StrandJoins.claimed m.strands then heldCount o y.result else 0

theorem result_held (look : m.strand? y.id = some y) :
    ofResult m y o ≠ 0 ↔ m.heldAt o (.result y.id) = true := by
  unfold ofResult
  simp only [Machine.heldAt, look, Option.any_some]
  by_cases c : y.id ∈ StrandJoins.claimed m.strands
  · rw [ite_eq_left c, (StrandJoins.joinsLater_iff m y.id).mpr c]
    cases y.result with
    | none => simp [heldCount]
    | some h => simp [heldCount, List.count_eq_zero]
  · have no : m.joinsLater y.id = false :=
      Bool.eq_false_iff.mpr fun h => c ((StrandJoins.joinsLater_iff m y.id).mp h)
    rw [ite_eq_right c, no]
    simp

theorem mark_held (look : m.strand? y.id = some y) :
    mark y o ≠ 0 ↔ m.heldAt o (.statement y.id) = true := by
  unfold mark
  simp only [Machine.heldAt, look, Option.any_some]
  cases (y.holding.contains o || y.mode.begun o) <;> simp

theorem mark_le : mark y o ≤ 1 := by
  unfold mark
  split <;> omega

/-- What the counts of a machine rest on. -/
structure Countable (m : Machine P) : Prop where
  unique : Unique m.store
  bound : FrameStep.Bound m.store
  ids : (m.strands.map (·.id)).Nodup

/-- Each holder of a handle to `o` in `a`, none being the status `a` ended
with, holds it in `b` too. -/
structure Kept (o : ObjId) (a b : Machine P) : Prop where
  status : a.heldAt o .status = false
  places : ∀ p, a.heldAt o (.place p) = true → b.heldAt o (.place p) = true
  results : ∀ s, a.heldAt o (.result s) = true → b.heldAt o (.result s) = true ∧
    ∀ y z, a.strand? s = some y → b.strand? s = some z → z.result = y.result
  statements : ∀ s, a.heldAt o (.statement s) = true → b.heldAt o (.statement s) = true

theorem Kept.each (h : Kept o a b) (hy : a.strand? s = some y) (hz : b.strand? s = some z) :
    ofResult a y o ≤ ofResult b z o ∧ mark y o ≤ mark z o := by
  have ey := StepWalk.found_id hy
  have ez := StepWalk.found_id hz
  have ly : a.strand? y.id = some y := by rw [ey]; exact hy
  have lz : b.strand? z.id = some z := by rw [ez]; exact hz
  constructor
  · by_cases zero : ofResult a y o = 0
    · omega
    · have held := (result_held ly).mp zero
      obtain ⟨held', same⟩ := h.results _ held
      have nz : ofResult b z o ≠ 0 := (result_held lz).mpr (by rw [ez, ← ey]; exact held')
      have same := same y z ly (by rw [ey]; exact hz)
      unfold ofResult at zero nz ⊢
      split at zero
      · split at nz
        · rename_i c c'
          rw [ite_eq_left c, ite_eq_left c', same]
          exact Nat.le_refl _
        · exact absurd rfl nz
      · exact absurd rfl zero
  · by_cases zero : mark y o = 0
    · omega
    · have held := h.statements _ ((mark_held ly).mp zero)
      have nz : mark z o ≠ 0 := (mark_held lz).mpr (by rw [ez, ← ey]; exact held)
      have := mark_le (y := y) (o := o)
      omega

theorem hands_eq (m : Machine P) (o : ObjId) :
    hands m.strands o = (m.strands.map fun y => ofResult m y o + mark y o).sum := rfl

theorem strand_of_held (h : m.heldAt o (.result s) = true ∨ m.heldAt o (.statement s) = true) :
    ∃ y, m.strand? s = some y := by
  cases look : m.strand? s with
  | some y => exact ⟨y, rfl⟩
  | none => simp [Machine.heldAt, look] at h

theorem Kept.strands (h : Kept o a b) (ca : Countable a) :
    hands a.strands o ≤ hands b.strands o ∧
      ((∃ s, (b.heldAt o (.result s) = true ∧ a.heldAt o (.result s) = false) ∨
        (b.heldAt o (.statement s) = true ∧ a.heldAt o (.statement s) = false)) →
        hands a.strands o < hands b.strands o) := by
  rw [hands_eq, hands_eq]
  have found : ∀ y ∈ a.strands, a.strand? y.id = some y := fun y hy => strand?_of_nodup ca.ids hy
  have matched : Matched (fun y : Strand P => y.id) (fun y => ofResult a y o + mark y o)
      (fun y => ofResult b y o + mark y o) a.strands b.strands := by
    intro y hy nz
    have ly := found y hy
    have held : b.heldAt o (.result y.id) = true ∨ b.heldAt o (.statement y.id) = true := by
      by_cases r : ofResult a y o = 0
      · exact .inr (h.statements _ ((mark_held ly).mp fun e => nz (by
          show ofResult a y o + mark y o = 0
          omega)))
      · exact .inl (h.results _ ((result_held ly).mp r)).1
    obtain ⟨z, hz⟩ := strand_of_held held
    have le := h.each ly hz
    exact ⟨z, List.mem_of_find?_eq_some hz, StepWalk.found_id hz, Nat.add_le_add le.1 le.2⟩
  refine ⟨sums _ _ ca.ids matched, ?_⟩
  rintro ⟨s, extra⟩
  obtain ⟨w, hw⟩ := strand_of_held (extra.imp (·.1) (·.1))
  have ew := StepWalk.found_id hw
  have lw : b.strand? w.id = some w := by rw [ew]; exact hw
  have pos : 0 < ofResult b w o + mark w o := by
    rcases extra with ⟨held, _⟩ | ⟨held, _⟩
    · have := (result_held lw).mpr (by rw [ew]; exact held)
      omega
    · have := (mark_held lw).mpr (by rw [ew]; exact held)
      omega
  refine sums_lt (w := w) _ _ ca.ids matched (List.mem_of_find?_eq_some hw) pos fun y hy e => ?_
  have ly := found y hy
  have e' : y.id = s := e.trans ew
  have le := h.each ly (by rw [e']; exact hw)
  show ofResult a y o + mark y o < ofResult b w o + mark w o
  rcases extra with ⟨held, no⟩ | ⟨held, no⟩
  · have nz := (result_held lw).mpr (by rw [ew]; exact held)
    have zero : ofResult a y o = 0 := Classical.byContradiction fun r => by
      have := (result_held ly).mp r
      rw [e', no] at this
      cases this
    omega
  · have nz := (mark_held lw).mpr (by rw [ew]; exact held)
    have zero : mark y o = 0 := Classical.byContradiction fun r => by
      have := (mark_held ly).mp r
      rw [e', no] at this
      cases this
    omega

/-- The handles in the status a context delivered. -/
def ofStatus (m : Machine P) (o : ObjId) : Nat :=
  if m.endedByHost then 0 else (m.ended.toList.flatMap Held.handleList).count o

theorem status_held : ofStatus m o ≠ 0 ↔ m.heldAt o .status = true := by
  unfold ofStatus
  simp only [Machine.heldAt]
  cases m.endedByHost with
  | true => simp
  | false =>
    cases m.ended with
    | none => simp
    | some h => simp [List.count_eq_zero]

theorem held_parts (m : Machine P) (o : ObjId) :
    handlesHeld m o = (storeHandles m.store).count o + hands m.strands o + ofStatus m o := by
  have still := held_eq ({ m with ended := none, endedByHost := false } : Machine P) rfl o
  have key : ∀ A B S T : Nat, A + B + S + T = (A + B + 0 + T) + S := by
    intros
    omega
  have split : handlesHeld m o =
      handlesHeld ({ m with ended := none, endedByHost := false } : Machine P) o + ofStatus m o :=
    key _ _ _ _
  rw [split, still]
  show (storeHandles m.store).count o + hands m.strands o + 0 + ofStatus m o = _
  rw [Nat.add_zero]

/-- `b` holds at least the handles to `o` that `a` holds, and more where it
has a further holder. -/
theorem fewer (h : Kept o a b) (ca : Countable a) (cb : Countable b) :
    handlesHeld a o ≤ handlesHeld b o ∧
      ((∃ x, b.heldAt o x = true ∧ a.heldAt o x = false) → handlesHeld a o < handlesHeld b o) := by
  rw [held_parts, held_parts]
  have none' : ofStatus a o = 0 := Classical.byContradiction fun r => by
    have := status_held.mp r
    rw [h.status] at this
    cases this
  obtain ⟨le, lt⟩ := stores _ a.store b.store rfl ca.unique cb.unique ca.bound cb.bound
    fun p i => of_decide_eq_true (h.places p (decide_eq_true i))
  obtain ⟨le', lt'⟩ := h.strands ca
  refine ⟨by omega, ?_⟩
  rintro ⟨x, held, no⟩
  cases x with
  | place p =>
    have := lt ⟨p, of_decide_eq_true held, of_decide_eq_false no⟩
    omega
  | result s =>
    have := lt' ⟨s, .inl ⟨held, no⟩⟩
    omega
  | statement s =>
    have := lt' ⟨s, .inr ⟨held, no⟩⟩
    omega
  | status =>
    have := status_held.mpr held
    omega

end

/-! ## An object's count after a step's events -/

section
variable {o : ObjId}

theorem fold_fewer : ∀ {es : List Event}, (∀ e ∈ es, e.kind ≠ .share o ∧ e.kind ≠ .atomicBegin o) →
    ∀ ob : Obj, (es.foldl (Obj.after o) ob).handles ≤ ob.handles
  | [], _, _ => Nat.le_refl _
  | e :: es, no, ob => by
    refine Nat.le_trans (fold_fewer (fun e' he => no e' (List.mem_cons_of_mem _ he)) _) ?_
    obtain ⟨s, b⟩ := no e List.mem_cons_self
    unfold Obj.after
    split
    · rename_i x k
      split
      · rename_i eq
        exact absurd (by rw [k, eq]) s
      · exact Nat.le_refl _
    · rename_i x k
      split
      · rename_i eq
        exact absurd (by rw [k, eq]) b
      · exact Nat.le_refl _
    · split
      · exact Nat.sub_le _ _
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _

theorem fold_more : ∀ {es : List Event}, (∀ e ∈ es, e.kind ≠ .handleEnd o) →
    ∀ ob : Obj, ob.handles ≤ (es.foldl (Obj.after o) ob).handles
  | [], _, _ => Nat.le_refl _
  | e :: es, no, ob => by
    refine Nat.le_trans ?_ (fold_more (fun e' he => no e' (List.mem_cons_of_mem _ he)) _)
    have h := no e List.mem_cons_self
    unfold Obj.after
    split
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · rename_i x k
      split
      · rename_i eq
        exact absurd (by rw [k, eq]) h
      · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _

/-- No event brings an object back to life. -/
theorem fold_live : ∀ {es : List Event} {ob : Obj}, (es.foldl (Obj.after o) ob).live = true → ob.live = true
  | [], _, h => h
  | e :: es, ob, h => by
    have h := fold_live (es := es) (ob := Obj.after o ob e) h
    unfold Obj.after at h
    split at h
    · split at h <;> exact h
    · split at h <;> exact h
    · split at h <;> exact h
    · split at h
      · cases h
      · exact h
    · split at h <;> exact h
    · exact h

/-- An object lives on where no event ends its life. -/
theorem fold_lives : ∀ {es : List Event} {ob : Obj}, (∀ e ∈ es, ∀ r, e.kind ≠ .endOfLife o r) →
    ob.live = true → (es.foldl (Obj.after o) ob).live = true
  | [], _, _, h => h
  | e :: es, ob, no, h => by
    refine fold_lives (es := es) (ob := Obj.after o ob e) (fun e' he => no e' (List.mem_cons_of_mem _ he)) ?_
    have last := no e List.mem_cons_self
    unfold Obj.after
    split
    · split <;> exact h
    · split <;> exact h
    · split <;> exact h
    · rename_i x r k
      split
      · rename_i eq
        exact absurd (by rw [k, eq]) (last r)
      · exact h
    · split <;> exact h
    · exact h

end

end HandleSteps
end Kernel
