module

public import Whitefoot.DescribeStatements.Common
public import Whitefoot.StateProof.Header.OverlaySteps

/-! # Sparse parents on the way to a cut [STATE-5]

The node of each strict parent and the value at the cut suffice for
the header comparison, including all suffixes inside that value.
This also applies to auxiliary cuts outside the observed regions.
-/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces

variable {o y x z : Owned} {cut p : Path} {N R : PlaceSet}

/-- The children stored explicitly at a sparse parent may differ. -/
theorem compatible_of_cut
    (parents : ∀ q : Path, q <+: cut → q ≠ cut → (y.at? q).map Owned.node = (x.at? q).map Owned.node)
    (value : y.at? cut = x.at? cut) (along : p <+: cut ∨ cut <+: p) :
    CompatibleKeys y x p := by
  intro q i pre s at_
  have le := (List.prefix_append q [i]).trans pre
  by_cases below : cut <+: q
  · obtain ⟨tail, rfl⟩ := below
    rw [rel_at?_append, value, ← rel_at?_append] at at_
    exact ⟨s, at_, rfl⟩
  have above : q <+: cut := along.elim (fun h => le.trans h)
    (fun h => (List.prefix_or_prefix_of_prefix le h).resolve_right below)
  have same := parents q above (fun eq => below (eq ▸ List.prefix_refl _))
  rw [at_] at same
  cases hx : x.at? q with
  | none => rw [hx] at same; cases same
  | some v =>
    rw [hx] at same
    cases v with
    | keyed t =>
      refine ⟨t, rfl, ?_⟩
      exact Sparse.nil.inj (Owned.keyed.inj (Option.some.inj same))
    | _ => cases same

/-- A caller uses this at the path being copied or grown. The reach
and presence witnesses belong to that operation, not to every cut. -/
theorem matched_of_cut (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    (parents : ∀ q : Path, q <+: cut → q ≠ cut → (y.at? q).map Owned.node = (x.at? q).map Owned.node)
    (value : y.at? cut = x.at? cut) (along : p <+: cut ∨ cut <+: p)
    (reach : ReachesWithKeys z p) (above : HasAbove x p) : HeaderPlaces.Matched z x p :=
  matched_of_compatible closed ends laid takes reach above (compatible_of_cut parents value along)

private theorem reach_of_value {v : Owned} (at_ : x.at? p = some v) : ReachesWithKeys x p := by
  cases p with
  | nil => exact .nil _
  | cons i tail => exact setAt_reaches (Owned.setAt_of_at? tail x i v at_)

/-- Occupancy on one side suffices. A node keeps the aggregate bound
or identifies a table, even when the last slot is vacant on the other side. -/
theorem reach_of_parent_nodes {v : Owned}
    (parents : ∀ q : Path, q <+: p → q ≠ p → (z.at? q).map Owned.node = (x.at? q).map Owned.node)
    (at_ : x.at? p = some v) : ReachesWithKeys z p := by
  intro q i pre
  have shorter : q ≠ p := by
    intro eq
    have len := pre.length_le
    rw [eq, List.length_append, List.length_singleton] at len
    omega
  have same := parents q ((List.prefix_append q [i]).trans pre) shorter
  rcases reach_of_value at_ q i pre with ⟨hp, t, ps, hx, lt⟩ | ⟨s, hx⟩
  · rw [hx] at same
    cases hz : z.at? q with
    | none => rw [hz] at same; cases same
    | some a =>
      rw [hz] at same
      cases a with
      | agg k u qs =>
        have len := congrArg Owned.partCount (Option.some.inj same)
        simp only [Owned.node, Owned.partCount, ofList_length, List.length_replicate] at len
        exact .inl ⟨k, u, qs, rfl, by omega⟩
      | _ => cases same
  · rw [hx] at same
    cases hz : z.at? q with
    | none => rw [hz] at same; cases same
    | some a =>
      rw [hz] at same
      cases a with
      | keyed t => exact .inr ⟨t, rfl⟩
      | _ => cases same

/-- Once the shorter nodes agree, a named prefix is copied even if
neither operand was assumed to reach the whole cut. -/
theorem take_at_prefix (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    (parents : ∀ q : Path, q <+: cut → q ≠ cut → (y.at? q).map Owned.node = (x.at? q).map Owned.node)
    (value : y.at? cut = x.at? cut) (along : p <+: cut)
    (prior : ∀ q : Path, q <+: p → q ≠ p → (z.at? q).map Owned.node = (x.at? q).map Owned.node)
    (named : N (tagsTo (some z) p)) : z.at? p = x.at? p := by
  have copy (reach : ReachesWithKeys z p) (above : HasAbove x p) :=
    takes p named (matched_of_cut closed ends laid takes parents value (.inl along) reach above) above
  cases hx : x.at? p with
  | some v => exact (copy (reach_of_parent_nodes prior hx) (.of_value hx)).trans hx
  | none =>
    cases hz : z.at? p with
    | none => rfl
    | some v =>
      have above : HasAbove x p := by
        by_cases empty : p = []
        · rw [empty]; exact .nil _
        have ne : p.dropLast ≠ p := by
          have pos := List.length_pos_iff.mpr empty
          intro eq
          have len := congrArg List.length eq
          rw [List.length_dropLast] at len
          omega
        have eq := congrArg Option.isSome (prior _ (List.dropLast_prefix p) ne)
        simp only [Option.isSome_map] at eq
        exact eq.symm.trans (HasAbove.of_value hz)
      exact hz.symm.trans ((copy (reach_of_value hz) above).trans hx)

private theorem reach_below_value {a : Owned} (here : z.at? cut = some a)
    (below : ReachesWithKeys a p) : ReachesWithKeys z (cut ++ p) := by
  induction cut generalizing z with
  | nil =>
    rw [Writes.at_nil] at here
    cases here
    exact below
  | cons i q ih =>
    rw [at_cons] at here
    obtain ⟨u, got, tail⟩ := Option.bind_eq_some_iff.mp here
    exact (ih tail).step (reach_of_value got) got

private theorem local_mix {a b c : Owned} (mix : Mix o x z)
    (ho : o.at? p = some a) (hx : x.at? p = some b) (hz : z.at? p = some c) : Mix a b c := by
  have m := mix.at p
  rw [ho, hx, hz] at m
  rcases m with eq | eq | ⟨_, _, _, u, v, w, sub⟩
  · cases eq
    exact .left _ _
  · cases eq
    exact .right _ _
  · cases u
    cases v
    cases w
    exact sub

/-- Away from a named prefix, neither difference changes the sparse
default. A growing sequence must also have room for the actual input. -/
private theorem local_node (out : ¬ N []) (ends : DiffersAt N R o y) (laid : DiffersAt N R o z)
    (mix : Mix o x z) (same : y.node = x.node)
    (grow : ∀ hp t ps qs, R [] → z = .agg hp t ps → x = .agg hp t qs → qs.length ≤ ps.length) :
    z.node = x.node := by
  rcases one_or_sequences out ends laid with eq | ⟨hp, t, os, ys, zs, rfl, rfl, rfl⟩ |
      ⟨os, ys, zs, rfl, rfl, rfl⟩
  · exact eq ▸ same
  · have input : ∃ xs, x = .agg hp t xs ∧ ys.length = xs.length := by
      cases x with
      | agg k u xs =>
        simp only [Owned.node, Owned.agg.injEq] at same
        obtain ⟨rfl, rfl, eq⟩ := same
        exact ⟨xs, rfl, by simpa only [ofList_length, List.length_replicate] using congrArg Parts.length eq⟩
      | _ => cases same
    obtain ⟨xs, rfl, len⟩ := input
    obtain ⟨_, eq, growth, _⟩ := ends.from_agg.resolve_left out
    cases eq
    have even : zs.length = xs.length := by
      rcases mix.header with ⟨_, h⟩ | ⟨_, h⟩
      · simp only [Owned.partCount] at h
        rcases growth with fixed | ⟨r, le⟩
        · omega
        have := grow hp t zs xs r rfl rfl
        omega
      · exact h.symm
    simp only [Owned.node, even]
  · obtain ⟨_, a, left, _⟩ := ends.to_keyed.resolve_left out
    obtain ⟨_, b, right, _⟩ := laid.to_keyed.resolve_left out
    cases a
    cases b
    rw [← same]
    simp only [Owned.node, right.symm.trans left]

/-- Restrict the two differences to a cut. Equal children can contain
tables even when the step selecting the child is an ordinary index. -/
private theorem unlisted_cut (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    (room : MatchedRoomy R z x) (mix : Mix o x z) (value : y.at? cut = x.at? cut)
    (named : ¬ N (tagsTo (some z) cut)) (compatible : ∀ p, CompatibleKeys y x (cut ++ p)) :
    z.at? cut = x.at? cut := by
  have tags := (laid.listed_or_tags closed cut).resolve_left fun both => named both.2
  have out : ¬ placesBelow N (tagsTo (some o) cut) [] := by simpa [placesBelow, tags] using named
  have localChange := (ends.at_ closed cut).resolve_left out
  rw [value] at localChange
  rcases localChange with ⟨ho, hx⟩ | ⟨a, b, ho, hx, d⟩
  · rcases (laid.at_ closed cut).resolve_left out with ⟨_, hz⟩ | ⟨_, _, h, _⟩
    · exact hz.trans hx.symm
    · rw [ho] at h; cases h
  rcases (laid.at_ closed cut).resolve_left out with ⟨h, _⟩ | ⟨_, c, h, hz, l⟩
  · rw [ho] at h; cases h
  cases Option.some.inj (ho.symm.trans h)
  rw [hz, hx]
  refine congrArg some ((local_mix mix ho hx hz).settled d l ?_ ?_)
  · intro p name reach above
    have present : HasAbove x (cut ++ p) := by
      by_cases empty : p = []
      · rw [empty, List.append_nil]
        exact .of_value hx
      unfold HasAbove
      rw [List.dropLast_append_of_ne_nil empty, rel_at?_append, hx, Option.bind_some]
      exact above
    have atPath := matched_of_compatible closed ends laid takes
      (reach_below_value hz reach) present (compatible p)
    have got := takes (cut ++ p) (by rw [tagsTo_append, Option.bind_some, hz, ← tags]; exact name) atPath present
    rwa [rel_at?_append, rel_at?_append x, hz, hx, Option.bind_some, Option.bind_some] at got
  · intro p hp hp' t ps qs name reach left right
    have full : x.at? (cut ++ p) = some (.agg hp' t qs) := by
      rw [rel_at?_append, hx]; exact right
    refine room (cut ++ p) hp hp' t ps qs (by rw [tagsTo_append, Option.bind_some, hz, ← tags]; exact name)
      (matched_of_compatible closed ends laid takes
        (reach_below_value hz reach) (.of_value full) (compatible p)) ?_ full
    rw [rel_at?_append, hz]; exact left

/-- A range cut selects a captured ordinal. The root need not have
the same storage kind or tag in the version and the store. -/
theorem ordinal_overlay (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    (room : MatchedRoomy R z x) (mix : Mix o x z) {i : Nat}
    (reach : StateProof.Reaches z [i]) (value : y.at? [i] = x.at? [i]) : z.at? [i] = x.at? [i] := by
  by_cases named : N (tagsTo (some z) [i])
  · exact takes _ named (matched_of_reaches reach) (.one _ _)
  have out : ¬ N [] := fun h => named (closed [] _ h)
  have plain : ∀ m, y ≠ .keyed m := by
    intro m eq
    obtain ⟨hp, t, ps, hz, _⟩ := reach [] i (List.prefix_refl _)
    rw [Writes.at_nil] at hz
    rcases one_or_sequences out ends laid with same | ⟨_, _, _, _, _, _, hy, _⟩ | ⟨_, _, _, _, _, hk⟩
    · rw [← same, eq] at hz; cases hz
    · rw [eq] at hy; cases hy
    · rw [hk] at hz; cases hz
  refine unlisted_cut closed ends laid takes room mix value named ?_
  intro p q j pre m hm
  cases q with
  | nil => exact absurd (by simpa [Owned.at?] using hm) (plain m)
  | cons k q =>
    obtain rfl := (List.cons_prefix_cons.mp pre).1
    rw [at_cons, value] at hm
    exact ⟨m, by rw [at_cons]; exact hm, rfl⟩

/-- On the back edge the cut and its parent nodes still agree.
The path may stop at an absent child in both contents. -/
theorem cut_overlay (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : MatchedTakes N z x)
    (room : MatchedRoomy R z x) (mix : Mix o x z)
    (parents : ∀ q : Path, q <+: cut → q ≠ cut → (y.at? q).map Owned.node = (x.at? q).map Owned.node)
    (value : y.at? cut = x.at? cut) :
    z.at? cut = x.at? cut ∧
      ∀ q : Path, q <+: cut → q ≠ cut → (z.at? q).map Owned.node = (x.at? q).map Owned.node := by
  have nodes : ∀ n : Nat, ∀ p : Path, p.length < n → p <+: cut → p ≠ cut →
      (z.at? p).map Owned.node = (x.at? p).map Owned.node := by
    intro n
    induction n with
    | zero => intro p lt; omega
    | succ n ih =>
      intro p lt pre ne
      by_cases named : N (tagsTo (some z) p)
      · refine congrArg (Option.map Owned.node) (take_at_prefix closed ends laid takes parents value pre ?_ named)
        intro q le diff
        have shorter := Nat.lt_of_le_of_ne le.length_le (fun eq => diff (le.eq_of_length eq))
        exact ih q (by omega) (le.trans pre) (fun eq =>
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le shorter pre.length_le)) (congrArg List.length eq))
      have tags := (laid.listed_or_tags closed p).resolve_left fun both => named both.2
      have out : ¬ placesBelow N (tagsTo (some o) p) [] := by simpa [placesBelow, tags] using named
      have same := parents p pre ne
      rcases (ends.at_ closed p).resolve_left out with ⟨ho, hy⟩ | ⟨a, b, ho, hy, d⟩
      · rcases (laid.at_ closed p).resolve_left out with ⟨_, hz⟩ | ⟨_, _, h, _⟩
        · rwa [hz, ← hy]
        · rw [ho] at h; cases h
      rcases (laid.at_ closed p).resolve_left out with ⟨h, _⟩ | ⟨_, c, h, hz, l⟩
      · rw [ho] at h; cases h
      cases Option.some.inj (ho.symm.trans h)
      cases hx : x.at? p with
      | none => rw [hy, hx] at same; cases same
      | some u =>
        rw [hy, hx] at same
        rw [hz]
        refine congrArg some (local_node out d l (local_mix mix ho hx hz) (Option.some.inj same) ?_)
        intro hp t ps qs r hc hu
        refine room p hp hp t ps qs (by simpa [placesBelow, tags] using r)
          (matched_of_cut closed ends laid takes parents value (.inl pre) (reach_of_value hz) (.of_value hx))
          (hz.trans (congrArg some hc)) (hx.trans (congrArg some hu))
  have prior := fun (q : Path) pre ne => nodes (q.length + 1) q (Nat.lt_succ_self _) pre ne
  refine ⟨?_, prior⟩
  by_cases named : N (tagsTo (some z) cut)
  · exact take_at_prefix closed ends laid takes parents value (List.prefix_refl _) prior named
  exact unlisted_cut closed ends laid takes room mix value named
    (fun p => compatible_of_cut parents value (.inr (List.prefix_append cut p)))

end Kernel.ReferentVersions
