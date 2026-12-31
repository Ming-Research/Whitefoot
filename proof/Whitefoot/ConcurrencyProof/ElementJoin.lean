module

public import Whitefoot.ConcurrencyProof.SerialReturn
public import Whitefoot.ConcurrencyProof.LateSteps

/-!
# What a join does to the elements of an array

`reduceCells` combines only the parts for which some member's copy stores an
entry (`joinedParts`). So it makes no access to any other element and leaves it
as it was (`untouched`), and each element it combines ends with the value the
members' contributions give in member order (`combined_op`,
`combined_contributions`, `combined_mark`, `combined_marks`). A site needs the
places of the parts apart from each other and from the members' copies.
-/

@[expose] public section


namespace Kernel.ElementJoin

open SerialJoins ReplaySides

variable {P : Type} {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId}
  {cells : List Cell} {x : CellPart}

/-! ## The places a join accesses -/

/-- An access of a join is at a member's copy, or at a part the join combines. -/
def Joins (s : Store) (r : StrandReach) (acts : List ActId) (cells : List Cell) (k : EvKind) : Prop :=
  ∀ a, k = .access a → (∃ z ∈ acts, ∃ j, a.place.root = (copyPlace z j).root) ∨
    ∃ x ∈ joinedParts s acts 0 cells, a.place = x.cell.redirectBy r.redirect

private theorem copyRead {s : Store} {z : ActId} (hz : z ∈ acts) (x : CellPart) :
    Joins s r acts cells (.access { kind := .read, place := x.copy z }) := by
  intro a e
  cases e
  exact .inl ⟨z, hz, x.index, rfl⟩

private theorem partAdds {s : Store} {u v : Machine P} (mem : x ∈ joinedParts s acts 0 cells)
    (h : reduceCell u y r acts x = .ok v) : Adds (Joins s r acts cells) u v := by
  have reads : ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := x.copy a }),
      Joins s r acts cells k := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
    exact copyRead hz x
  have still : ∀ k, Still k → Joins s r acts cells k := fun _ q a e => absurd e (q.access a)
  have target : ∀ kind, Joins s r acts cells (.access { kind := kind, place := x.cell.redirectBy r.redirect }) := by
    intro kind a e
    cases e
    exact .inr ⟨x, mem, rfl⟩
  unfold reduceCell at h
  dsimp only at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    refine Adds.write ((Adds.refl u).emit ?_) h still fun _ => target _
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact target _
    · exact reads k hk
  · split at h
    · exact Adds.write ((Adds.refl u).emit reads) h still fun _ => target _
    · cases h
      exact (Adds.refl u).emit reads

/-- Every access of a join is recorded at a member's copy or at a part some
member's copy stores an entry for. -/
theorem joinAdds (ok : reduceCells m y r acts 0 cells = .ok n) : Adds (Joins m.store r acts cells) m n := by
  unfold reduceCells at ok
  refine reduceParts_keeps (R := Adds (Joins m.store r acts cells) m) ok
    ((Adds.refl m).emit fun k hk => ?_) fun _ _ x mem before one => before.trans (partAdds mem one)
  obtain ⟨z, hz, j, rfl⟩ := familyReads_mem hk
  intro a e
  cases e
  exact .inl ⟨z, hz, j, rfl⟩

/-- An element no member's copy stores an entry for is none a join combines. -/
theorem unstored {k : Nat} (sub : x.sub = [k, 0])
    (none_ : ∀ a ∈ acts, k ∉ m.store.storedKeys (copyPlace a x.index)) :
    x ∉ joinedParts m.store acts 0 cells := by
  intro mem
  rcases CopyEntries.joined_stored mem with one | ⟨k', sub', a, ha, stored⟩
  · rw [sub] at one
    cases one
  · rw [sub] at sub'
    obtain rfl := (List.cons.inj sub').1
    exact none_ a ha stored

/-- A join neither reads nor writes an element no member contributed to, and
leaves it as it was. -/
theorem untouched (ok : reduceCells m y r acts 0 cells = .ok n) {q : Place}
    (parts : ∀ z ∈ joinedParts m.store acts 0 cells, (z.cell.redirectBy r.redirect).overlaps q = false)
    (copies : ∀ a ∈ acts, ∀ j, q.root ≠ (copyPlace a j).root) :
    StorePut.Agrees m.store n.store q ∧
      Adds (fun k => ∀ a, k = .access a → a.place.overlaps q = false) m n := by
  refine ⟨cells_apart ok parts, (joinAdds ok).mono fun k joins a e => ?_⟩
  rcases joins a e with ⟨z, hz, j, root⟩ | ⟨z, hz, place⟩
  · exact ov_overlaps_of_root fun same => copies z hz j (same.symm.trans root)
  · rw [place]
    exact parts z hz

/-! ## The value each element ends with -/

private theorem alone (apart : PartsApart r (joinedParts m.store acts 0 cells))
    (off : CopiesApart r acts (joinedParts m.store acts 0 cells))
    (ok : reduceCells m y r acts 0 cells = .ok n) (hx : x ∈ joinedParts m.store acts 0 cells) :
    ∃ u v : Machine P, u.store = m.store ∧ reduceCell u y r acts x = .ok v ∧
      v.store.get? (x.cell.redirectBy r.redirect) = n.store.get? (x.cell.redirectBy r.redirect) := by
  unfold reduceCells at ok
  obtain ⟨v, one, value⟩ := each_part (joinedParts_nodup _ _ _ _) apart off ok x hx
  exact ⟨_, v, FrameStep.emit_store _ _ _, one, value⟩

/-- An operation's part ends with the copies' values combined in member order
from the value it held. -/
theorem combined_op {e : Owned} {op : Owned → Owned → Owned}
    (apart : PartsApart r (joinedParts m.store acts 0 cells))
    (off : CopiesApart r acts (joinedParts m.store acts 0 cells))
    (ok : reduceCells m y r acts 0 cells = .ok n) (hx : x ∈ joinedParts m.store acts 0 cells)
    (fam : x.family = .op e op) :
    ∃ u, m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u) ∧
      (copyValues m.store acts x).length = acts.length ∧
      n.store.get? (x.cell.redirectBy r.redirect) = some (.owned ((copyValues m.store acts x).foldl op u)) := by
  obtain ⟨u, v, same, one, value⟩ := alone apart off ok hx
  rw [← same, ← value]
  exact reduced_op fam one

private theorem values_of {s : Store} {f : ActId → Owned} : ∀ {acts : List ActId},
    (∀ a ∈ acts, s.get? (x.copy a) = some (.owned (f a))) → copyValues s acts x = acts.map f
  | [], _ => rfl
  | a :: acts, h => by
    have rest := values_of (acts := acts) fun b hb => h b (List.mem_cons_of_mem _ hb)
    unfold copyValues at rest ⊢
    rw [List.filterMap_cons, h a List.mem_cons_self, rest]
    rfl

/-- Where each copy holds its member's contributions combined from the
identity, as a member leaves it, and a member that gave the element nothing
leaves the identity, the part ends with every contribution combined in member
order from the value it held. -/
theorem combined_contributions {e u : Owned} {op : Owned → Owned → Owned} {T : Owned → Prop}
    (apart : PartsApart r (joinedParts m.store acts 0 cells))
    (off : CopiesApart r acts (joinedParts m.store acts 0 cells))
    (ok : reduceCells m y r acts 0 cells = .ok n) (hx : x ∈ joinedParts m.store acts 0 cells)
    (fam : x.family = .op e op) (law : x.family.Lawful T) (gave : ActId → List Owned)
    (typed : ∀ a ∈ acts, ∀ v ∈ gave a, T v)
    (copies : ∀ a ∈ acts, m.store.get? (x.copy a) = some (.owned ((gave a).foldl op e)))
    (held : m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u)) (old : T u) :
    n.store.get? (x.cell.redirectBy r.redirect) = some (.owned ((acts.map gave).flatten.foldl op u)) := by
  obtain ⟨u', held', _, value⟩ := combined_op apart off ok hx fam
  obtain rfl : u = u' := Held.owned.inj (Option.some.inj (held.symm.trans held'))
  rw [fam] at law
  rw [value, values_of copies]
  have all := accumulationRecombines ⟨op, e⟩ T law u (acts.map gave) old fun cs hcs v hv => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcs
    exact typed a ha v hv
  rw [List.map_map] at all
  exact congrArg (fun v => some (Held.owned v)) all.symm

/-- A mark's part ends with the mark where some copy holds a value, and as it
was otherwise. -/
theorem combined_mark {v : Owned} (apart : PartsApart r (joinedParts m.store acts 0 cells))
    (off : CopiesApart r acts (joinedParts m.store acts 0 cells))
    (ok : reduceCells m y r acts 0 cells = .ok n) (hx : x ∈ joinedParts m.store acts 0 cells)
    (fam : x.family = .mark v) :
    n.store.get? (x.cell.redirectBy r.redirect) =
      if (acts.any fun a => (m.store.get? (x.copy a)).isSome) = true then some (.owned v)
      else m.store.get? (x.cell.redirectBy r.redirect) := by
  obtain ⟨u, w, same, one, value⟩ := alone apart off ok hx
  rw [← same, ← value]
  rw [reduce_mark fam] at one
  split at one
  · rename_i some_
    rw [ite_eq_left some_]
    exact write_held one
  · rename_i none_
    cases one
    rw [ite_eq_right none_, FrameStep.emit_store]

/-- Where each copy holds a value exactly when its member marked the element,
the part ends with the members' writes in member order over what it held. -/
theorem combined_marks {v u : Owned} (apart : PartsApart r (joinedParts m.store acts 0 cells))
    (off : CopiesApart r acts (joinedParts m.store acts 0 cells))
    (ok : reduceCells m y r acts 0 cells = .ok n) (hx : x ∈ joinedParts m.store acts 0 cells)
    (fam : x.family = .mark v) (gave : ActId → List Owned) (marks : ∀ a ∈ acts, ∀ w ∈ gave a, w = v)
    (copies : ∀ a ∈ acts, (m.store.get? (x.copy a)).isSome = !(gave a).isEmpty)
    (held : m.store.get? (x.cell.redirectBy r.redirect) = some (.owned u)) :
    n.store.get? (x.cell.redirectBy r.redirect) =
      some (.owned ((acts.map gave).flatten.foldl (fun _ w => w) u)) := by
  have all := markRecombines v u (acts.map gave) fun cs hcs w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcs
    exact marks a ha w hw
  have any : (acts.any fun a => (m.store.get? (x.copy a)).isSome) =
      (acts.map gave).any fun cs => !cs.isEmpty := by
    rw [List.any_map]
    exact any_like _ fun a ha => copies a ha
  rw [combined_mark apart off ok hx fam, all, any, held]
  split <;> rfl

end Kernel.ElementJoin
