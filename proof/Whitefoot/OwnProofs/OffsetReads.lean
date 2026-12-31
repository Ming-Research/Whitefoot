module

public import Whitefoot.OwnProofs.EventPlaces
public import Whitefoot.KeyTapes
public import Whitefoot.ViewsProof.Positions

/-! # The reads of computed offsets in later arguments -/

@[expose] public section

namespace Kernel
variable {T : Type}

namespace EventCut
variable [DecidableEq T] {c : Ctx T} {a : AState T} {p : RPlace T} {f : Nat}
  {args : List (Arg T)} {ws : List (RPlace T)}

theorem target_inputs_apart (J : EventJudged c a (.update p f args ws))
    (take : targetConsumed c p = true) {x : Arg T} (hx : x ∈ args)
    {q : RPlace T} (hq : FirstEvent.argPlace x = some q) (kw : ReadWidths) :
    ∀ s ∈ resolveInputs kw c a q, ∀ l ∈ resolve a p, ∀ r ∈ s.locs,
      overlapsLoc c.tc c.proves l r = false := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (laterArgumentChecks take J.later).2).1 x hx
  intro s hs l hl r hr
  obtain ⟨t, ht, _, locs, _⟩ := resolveInputs_listed kw c a q s hs
  have checks : (resolveInputs oneRead c a q).all (fun b =>
      (resolve a p).all fun u => b.locs.all fun v => !overlapsLoc c.tc c.proves u v) = true := by
    cases x with
    | ref w =>
      simp [FirstEvent.argPlace] at hq
      subst w
      exact one
    | own v =>
      cases v <;> simp [FirstEvent.argPlace, FirstEvent.leafPlace] at hq
      subst q
      exact one
  simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checks t ht) l hl)
    r (locs.symm ▸ hr)

end EventCut
/-- A descriptor in the concatenated trace is either an explicit
offset value or a position read of the operand supplying it. -/
theorem ViewsProof.inputs_position_at {T : Type} {kw : ReadWidths} {c : Ctx T}
    {st : AState T} {ps : List (RPlace T)} {a : SAccess T} {k w : Nat} {q : RPlace T}
    (atIndex : (ps.flatMap (resolveInputs kw c st))[k]? = some a)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ p ∈ ps, ∃ r, (r = p ∨ r ∈ computedInputs c.body c.body.inlineOffsets p) ∧
      (a ∈ valueRead kw c st r ∨
        ∃ base, (base = r ∨ ∃ i, (i,base) ∈ c.body.directKeys) ∧
          ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc) := by
  obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  refine ⟨p,hp,?_⟩
  rcases resolveInputs_cases mem with h | ⟨r,hr,h | h⟩
  · exact ⟨p,.inl rfl,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inl h⟩

end Kernel
