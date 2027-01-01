module

public import Whitefoot.DescribeProof.AlikeContents
public import Whitefoot.StateProof.Header.Differs

/-!
# An overlay of a content that differs at listed places (part L8, #2128)

The content on entering a loop, with what the store holds at the listed places
laid over it, is alike with the store where the content at the end of the
iteration is and differs from the entering one only at those places
(`alike_taken`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.AlikeProof

private theorem same_sequence {hp : Bool} {t : Nat} {ys : Parts} {x : Owned}
    (same : (Owned.agg hp t ys).node = x.node) :
    ∃ xs, x = .agg hp t xs ∧ ys.length = xs.length := by
  cases x with
  | agg h k xs =>
    simp only [Owned.node, Owned.agg.injEq] at same
    obtain ⟨rfl, rfl, eq⟩ := same
    exact ⟨xs, rfl, by simpa only [ofList_length, List.length_replicate] using congrArg Parts.length eq⟩
  | _ => simp [Owned.node] at same

private theorem mixed_child {o x z u v w : Owned} {i : Nat} (mix : Mix o x z)
    (ho : o.at? [i] = some u) (hx : x.at? [i] = some v) (hz : z.at? [i] = some w) :
    Mix u v w := by
  have step := mix.step i
  rw [ho, hx, hz] at step
  rcases step with e | e | ⟨_, _, _, e1, e2, e3, m⟩
  · cases e
    exact .left _ _
  · cases e
    exact .right _ _
  · cases e1
    cases e2
    cases e3
    exact m

/-- Along a path where the iteration agrees with storage at every step,
the overlay agrees too. At a listed part it takes the whole part. Above
that part both versions have the entering shape, allowing for growth. -/
private theorem taken_node (q : Path) {N R : PlaceSet} {o y z x : Owned}
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : TakesAt N z x)
    (roomy : Roomy R z x) (mix : Mix o x z)
    (same : ∀ p, p <+: q → (y.at? p).map Owned.node = (x.at? p).map Owned.node) :
    (z.at? q).map Owned.node = (x.at? q).map Owned.node := by
  by_cases apart : N []
  · have whole : z = x := by simpa [Owned.at?] using takes [] apart (.nil z) (.nil x)
    rw [whole]
  by_cases keyed : ∃ ys, y = .keyed ys
  · obtain ⟨ys, rfl⟩ := keyed
    rcases ends.to_keyed with here | ⟨os, rfl, layout, one, kids⟩
    · exact absurd here apart
    have shape : ∃ rs, z = .keyed rs := by
      cases laid with
      | named here => exact absurd here apart
      | same => exact ⟨_, rfl⟩
      | keyed => exact ⟨_, rfl⟩
    obtain ⟨rs, rfl⟩ := shape
    rcases laid.to_keyed with here | ⟨old, eq, layout', one', kids'⟩
    · exact absurd here apart
    cases eq
    cases q with
    | nil =>
      have sameLayout := layout'.symm.trans layout
      simpa only [Owned.at?, Option.map_some, Owned.node, sameLayout] using same [] List.nil_prefix
    | cons i q =>
      have slot : ∀ p, p <+: q →
          ((ys.get i).bind fun u => u.at? p).map Owned.node =
          ((x.at? [i]).bind fun u => u.at? p).map Owned.node := by
        intro p pre
        have h := same (i :: p) (List.cons_prefix_cons.2 ⟨rfl, pre⟩)
        rw [at_cons, at_keyed, at_cons] at h
        exact h
      rw [at_cons, at_keyed, at_cons]
      by_cases listed : N [(none, i)]
      · have h := takes [i] (by rw [tagsTo_keyed]; exact listed) (.key rs i) (.one x i)
        rw [at_keyed] at h
        rw [h]
      have first := one i listed
      have second := one' i listed
      cases ho : os.get i with
      | none =>
        rw [second.1 ho, ← first.1 ho]
        exact slot q (List.prefix_refl _)
      | some u =>
        obtain ⟨v, hy⟩ := Option.ne_none_iff_exists'.1 (show ys.get i ≠ none from
          fun h => by rw [first.2 h] at ho; cases ho)
        obtain ⟨w, hz⟩ := Option.ne_none_iff_exists'.1 (show rs.get i ≠ none from
          fun h => by rw [second.2 h] at ho; cases ho)
        rw [hz]
        cases hx : x.at? [i] with
        | none =>
          have h := slot [] List.nil_prefix
          simp [hy, hx, Owned.at?] at h
        | some child =>
          have left := (at_keyed rs i).trans hz
          have mixed := mixed_child mix ((at_keyed os i).trans ho) hx left
          refine taken_node q (kids i u v ho hy) (kids' i u w ho hz) ?_ ?_ mixed ?_
          · intro p name reach above
            have h := takes (i :: p) (by rw [tagsTo_keyed, hz]; exact name)
              (reach.step (.key rs i) left) (above.cons hx)
            rw [at_cons, left, at_cons, hx] at h
            exact h
          · intro p hp hp' t ps qs name reach ha hb
            refine roomy (i :: p) hp hp' t ps qs (by rw [tagsTo_keyed, hz]; exact name)
              (reach.step (.key rs i) left) ?_ ?_
            · rw [at_cons, left]; exact ha
            · rw [at_cons, hx]; exact hb
          · intro p pre
            simpa only [hy, hx, Option.bind_some] using slot p pre
  by_cases seq : ∃ hp t ys, y = .agg hp t ys
  case neg =>
    have back : o = y := by
      cases ends with
      | named here => exact absurd here apart
      | same => rfl
      | parts => exact absurd ⟨_, _, _, rfl⟩ seq
      | keyed => exact absurd ⟨_, rfl⟩ keyed
    subst y
    have eq := (laid.plain (fun hp t ps e => seq ⟨hp, t, ps, e⟩) (fun s e => keyed ⟨s, e⟩)).resolve_left apart
    rw [← eq]
    exact same q (List.prefix_refl _)
  obtain ⟨hp, t, ys, rfl⟩ := seq
  have head : (Owned.agg hp t ys).node = x.node := by
    simpa [Owned.at?] using same [] List.nil_prefix
  obtain ⟨xs, rfl, len⟩ := same_sequence head
  rcases ends.to_agg with h | ⟨os, rfl, room, one, kids⟩
  · exact absurd h apart
  rcases laid.from_agg with h | ⟨rs, rfl, _, one', kids'⟩
  · exact absurd h apart
  have even : rs.length = xs.length := by
    have grow : R [] → xs.length ≤ rs.length := fun r =>
      roomy [] hp hp t rs xs r (.nil _) (by simp [Owned.at?]) (by simp [Owned.at?])
    rcases mix.header with ⟨_, e⟩ | ⟨_, e⟩
    · simp only [Owned.partCount] at e
      rcases room with h | ⟨r, h⟩
      · omega
      · have := grow r
        omega
    · exact e.symm
  cases q with
  | nil => simp [Owned.at?, Owned.node, even]
  | cons i q =>
    have slot : ∀ p, p <+: q →
        (((ys.get? i).join.bind fun u => u.at? p).map Owned.node) =
          (((xs.get? i).join.bind fun u => u.at? p).map Owned.node) := by
      intro p pre
      have at_ := same (i :: p) (List.cons_prefix_cons.2 ⟨rfl, pre⟩)
      rw [at_cons, at_part, at_cons, at_part] at at_
      exact at_
    rw [at_cons, at_part, at_cons, at_part]
    by_cases beside : N [(some t, i)]
    · have eq : (rs.get? i).join = (xs.get? i).join := by
        by_cases below : i < rs.length
        · have h := takes [i] (by rw [tagsTo_agg]; exact beside) (.one below) (.one _ i)
          rw [at_part, at_part] at h
          exact h
        · have none_ : ∀ ps : Parts, ps.length ≤ i → ps.get? i = none := by
            intro ps h
            cases hg : ps.get? i with
            | none => rfl
            | some o =>
              have := get?_lt ps i o hg
              omega
          rw [none_ rs (by omega), none_ xs (by omega)]
      rw [eq]
    have first := one i beside
    have second := one' i beside
    cases ho : (os.get? i).join with
    | none =>
      rw [second.1 ho, ← first.1 ho]
      exact slot q (List.prefix_refl _)
    | some u =>
      obtain ⟨v, hy⟩ : ∃ v, (ys.get? i).join = some v := Option.ne_none_iff_exists'.1 (fun h => by rw [first.2 h] at ho; cases ho)
      obtain ⟨w, hz⟩ : ∃ w, (rs.get? i).join = some w := Option.ne_none_iff_exists'.1 (fun h => by rw [second.2 h] at ho; cases ho)
      rw [hz]
      cases hx : (xs.get? i).join with
      | none =>
        have h := slot [] List.nil_prefix
        simp [hy, hx, Owned.at?] at h
      | some x' =>
        have mixed := mixed_child mix ((at_part _ _ os i).trans ho)
          ((at_part _ _ xs i).trans hx) ((at_part _ _ rs i).trans hz)
        refine taken_node q (kids i u v ho hy) (kids' i u w ho hz) (takes.child hz ((at_part _ _ xs i).trans hx))
          (roomy.child hz ((at_part _ _ xs i).trans hx)) mixed fun p pre => ?_
        simpa only [hy, hx, Option.bind_some] using slot p pre
termination_by structural q

/-- A header taking the listed places from the store follows it everywhere
the input does. -/
theorem alike_taken {N R : PlaceSet} {free : Path → Bool} {o y z x : Owned}
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : TakesAt N z x)
    (roomy : Roomy R z x) (mix : Mix o x z) (alike : ownedAlike free y x = true) :
    ownedAlike free z x = true := by
  refine ownedAlike_iff.2 fun q => ?_
  by_cases skip : ∃ p, p <+: q ∧ free p = true
  · exact .inl skip
  refine .inr (taken_node q ends laid takes roomy mix fun p pre => ?_)
  rcases ownedAlike_iff.1 alike p with ⟨r, le, f⟩ | eq
  · exact absurd ⟨r, le.trans pre, f⟩ skip
  · exact eq

end FormsProof

end Kernel
