module

public import Whitefoot.Interface.PushedEvents
public import Whitefoot.ValidityDigest

/-!
# A digest answers as its trace does

`ValidityDigest.answers` proves the two answers `ReadsTrace` compares, for
every trace, by one invariant of the entries (`Keeps`): each entry is its
root's last binding with its validity, and a root has one while its reference
is valid or a range was bound to it last.
-/

@[expose] public section


namespace Kernel
namespace ValidityDigest

open OtherSteps

theorem mem_insert {x y : LastBinding} : ∀ {d : ValidityDigest}, y ∈ insert x d ↔ y = x ∨ y ∈ d
  | [] => by simp [insert]
  | z :: d => by
    unfold insert
    split
    · simp
    · rw [List.mem_cons, mem_insert, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)

/-- The entries of a digest are the last bindings of a trace. -/
structure Keeps (d : ValidityDigest) (t : History) : Prop where
  sound : ∀ x ∈ d, (∃ i, lastBind t x.root = some (i, x.targets, x.support)) ∧ x.valid = refValid t x.root
  complete : ∀ r i ts b, lastBind t r = some (i, ts, b) → (refValid t r = true ∨ b.base.isSome = true) →
    ∃ x ∈ d, x.root = r

theorem keeps_empty : Keeps [] #[] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun r i ts b h => by simp [lastBind] at h⟩

theorem Keeps.bound {d : ValidityDigest} {t : History} (k : Keeps d t) {e : Event} {r : Root} {ts : List Place}
    {b : RefSupport} (kind : e.kind = .refBind r ts b) :
    Keeps (insert ⟨r, ts, b, true⟩ (d.filter (·.root != r))) (t.push e) := by
  have other : ∀ q, r ≠ q → lastBind (t.push e) q = lastBind t q := by
    intro q ne
    rw [Creation.last_push, kind]
    simp [ne]
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine ⟨⟨t.size, ?_⟩, (refValid_push_bind t e kind).symm⟩
      rw [Creation.last_push, kind]
      simp
    · obtain ⟨mem, ne⟩ := List.mem_filter.mp hx
      have ne : r ≠ x.root := fun h => by simp [h] at ne
      obtain ⟨last, valid⟩ := k.sound x mem
      rw [other _ ne, DescribeProof.valid_after_bind kind ne]
      exact ⟨last, valid⟩
  · intro q i us c last kept
    by_cases same : r = q
    · exact ⟨_, mem_insert.mpr (.inl rfl), same⟩
    · rw [other q same] at last
      rw [DescribeProof.valid_after_bind kind same] at kept
      obtain ⟨x, mem, root⟩ := k.complete q i us c last kept
      refine ⟨x, mem_insert.mpr (.inr (List.mem_filter.mpr ⟨mem, ?_⟩)), root⟩
      simp [root, Ne.symm same]

theorem Keeps.quiet {d : ValidityDigest} {t : History} (k : Keeps d t) {e : Event} (quiet : Unbinding e)
    (none_ : invEvOf (fun _ => none) e = none) (going : ∀ o, e.kind ≠ .atomicEnd o) : Keeps d (t.push e) := by
  have last : ∀ r, lastBind (t.push e) r = lastBind t r := fun r => last_unbinding quiet
  have valid : ∀ r, refValid (t.push e) r = refValid t r := by
    intro r
    rw [Bool.eq_iff_iff]
    constructor
    · exact DescribeProof.valid_before (last r)
    · intro valid
      obtain ⟨i, ts, base, bound⟩ := ConsumeKeeps.lastBind_of_valid valid
      refine Creation.valid_push bound valid e (last r) (fun ev h => ?_) (Creation.completes_none going)
      rw [none_] at h
      cases h
  constructor
  · intro x mem
    rw [last, valid]
    exact k.sound x mem
  · intro r i ts b bound kept
    rw [last] at bound
    rw [valid] at kept
    exact k.complete r i ts b bound kept

private theorem leave_eq (gone : LastBinding → Bool) (x : LastBinding) :
    leave gone x = if gone x then if x.support.base.isSome then some { x with valid := false } else none else some x :=
  rfl

private theorem valid_after {t : History} {e : Event} {ev : InvEv Place Root} (quiet : Unbinding e)
    (kind : invEvOf (fun _ => none) e = some ev) {x : LastBinding} {i : Nat}
    (bound : lastBind t x.root = some (i, x.targets, x.support)) :
    refValid (t.push e) x.root = (refValid t x.root && !ends ev x) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro valid
    obtain ⟨old, spares, _⟩ := valid_of_push bound quiet valid
    obtain ⟨h1, h2, h3⟩ := spares ev kind
    refine ⟨old, ?_⟩
    unfold ends
    rw [h1, h2, Bool.false_or, Bool.false_or]
    exact h3
  · rintro ⟨valid, spared⟩
    refine Creation.valid_push bound valid e (last_unbinding quiet) (fun ev' h => ?_)
      (Creation.completes_none fun o h => by simp [invEvOf, h] at kind)
    rw [kind] at h
    cases h
    unfold ends at spared
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at spared
    exact ⟨spared.1.1, spared.1.2, spared.2⟩

private theorem valid_completed {t : History} {e : Event} {o : ObjId} (kind : e.kind = .atomicEnd o)
    (quiet : Unbinding e) {x : LastBinding} {i : Nat}
    (bound : lastBind t x.root = some (i, x.targets, x.support)) :
    refValid (t.push e) x.root = (refValid t x.root && !completesState x.root x.targets x.support e) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro valid
    obtain ⟨old, _, calm⟩ := valid_of_push bound quiet valid
    exact ⟨old, calm⟩
  · rintro ⟨valid, calm⟩
    exact Creation.valid_push bound valid e (last_unbinding quiet)
      (fun ev h => by simp [invEvOf, kind] at h) calm

/-- The digest after an event that binds nothing, `gone` saying which
references it ends. -/
theorem Keeps.ended {d : ValidityDigest} {t : History} (k : Keeps d t) {e : Event} (quiet : Unbinding e)
    (gone : LastBinding → Bool)
    (after : ∀ (x : LastBinding) (i : Nat), lastBind t x.root = some (i, x.targets, x.support) →
      refValid (t.push e) x.root = (refValid t x.root && !gone x)) :
    Keeps (d.filterMap (leave gone)) (t.push e) := by
  have last : ∀ r, lastBind (t.push e) r = lastBind t r := fun r => last_unbinding quiet
  constructor
  · intro y hy
    obtain ⟨x, mem, eq⟩ := List.mem_filterMap.mp hy
    obtain ⟨⟨i, bound⟩, valid⟩ := k.sound x mem
    have now := after x i bound
    rw [leave_eq] at eq
    cases he : gone x with
    | true =>
      rw [he] at eq now
      cases hb : x.support.base.isSome with
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq] at eq
        subst eq
        refine ⟨⟨i, (last _).trans bound⟩, ?_⟩
        show false = refValid (t.push e) x.root
        rw [now, Bool.not_true, Bool.and_false]
      | false => simp [hb] at eq
    | false =>
      rw [he] at eq now
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at eq
      subst eq
      refine ⟨⟨i, (last _).trans bound⟩, ?_⟩
      rw [now, valid, Bool.not_false, Bool.and_true]
  · intro r i ts b bound kept
    rw [last] at bound
    have before : refValid t r = true ∨ b.base.isSome = true :=
      kept.imp (DescribeProof.valid_before (last r)) id
    obtain ⟨x, mem, root⟩ := k.complete r i ts b bound before
    subst root
    obtain ⟨⟨j, own⟩, _⟩ := k.sound x mem
    rw [own] at bound
    cases bound
    have now := after x _ own
    cases he : gone x with
    | false => exact ⟨x, List.mem_filterMap.mpr ⟨x, mem, by rw [leave_eq, he]; rfl⟩, rfl⟩
    | true =>
      rw [he, Bool.not_true, Bool.and_false] at now
      have hb : x.support.base.isSome = true := by
        rcases kept with h | h
        · rw [now] at h
          cases h
        · exact h
      exact ⟨{ x with valid := false }, List.mem_filterMap.mpr ⟨x, mem, by simp [leave_eq, he, hb]⟩, rfl⟩

theorem Keeps.step {d : ValidityDigest} {t : History} (k : Keeps d t) (e : Event) :
    Keeps (d.step e) (t.push e) := by
  unfold ValidityDigest.step
  split
  · rename_i r ts b kind
    exact k.bound kind
  · rename_i o kind
    have quiet : Unbinding e := fun r ts b h => by
      rw [kind] at h
      cases h
    exact k.ended quiet _ fun x i bound => valid_completed kind quiet bound
  · rename_i other going
    have quiet : Unbinding e := fun r ts b h => other r ts b h
    split
    · rename_i h
      exact k.quiet quiet h fun o h => going o h
    · rename_i ev h
      exact k.ended quiet _ fun x i bound => valid_after quiet h bound

theorem keeps_ofTrace (t : Array Event) : Keeps (ofTrace t) t := by
  obtain ⟨l⟩ := t
  have all : ∀ (l : List Event) (d : ValidityDigest) (t : History), Keeps d t →
      Keeps (l.foldl ValidityDigest.step d) (t ++ l.toArray) := by
    intro l
    induction l with
    | nil =>
      intro d t k
      simpa using k
    | cons e l ih =>
      intro d t k
      rw [ConsumeKeeps.append_cons_toArray]
      exact ih _ _ (k.step e)
  simpa [ofTrace] using all l [] #[] keeps_empty

/-- A digest gives the two answers `ReadsTrace` compares as its trace does. -/
theorem answers (t : Array Event) (r : Root) :
    (ofTrace t).valid r = refValid t r ∧
      (ofTrace t).range r = (do
        let (_, es, ⟨some b, ks⟩) ← lastBind t r | none
        return (b, es, ks)) := by
  have k := keeps_ofTrace t
  constructor
  · rw [Bool.eq_iff_iff]
    unfold valid
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, mem, h⟩
      rw [Bool.and_eq_true, beq_iff_eq] at h
      rw [← h.1, ← (k.sound x mem).2]
      exact h.2
    · intro valid
      obtain ⟨i, ts, b, last⟩ := ConsumeKeeps.lastBind_of_valid valid
      obtain ⟨x, mem, root⟩ := k.complete r i ts b last (.inl valid)
      refine ⟨x, mem, ?_⟩
      rw [(k.sound x mem).2, root, valid]
      simp
  · unfold range
    cases found : (ofTrace t).find? (·.root == r) with
    | some x =>
      have root : x.root = r := by simpa using List.find?_some found
      obtain ⟨⟨i, last⟩, _⟩ := k.sound x (List.mem_of_find?_eq_some found)
      rw [root] at last
      rw [last]
      obtain ⟨root', ts, ⟨base, ks⟩, v⟩ := x
      cases base <;> rfl
    | none =>
      cases last : lastBind t r with
      | none => rfl
      | some z =>
        obtain ⟨i, ts, ⟨base, ks⟩⟩ := z
        cases base with
        | none => rfl
        | some b =>
          obtain ⟨x, mem, root⟩ := k.complete r i ts _ last (.inr rfl)
          have := List.find?_eq_none.mp found x mem
          simp [root] at this

end ValidityDigest
end Kernel
