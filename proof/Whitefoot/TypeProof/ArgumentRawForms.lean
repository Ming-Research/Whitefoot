import Whitefoot.TypeProof.ArgumentConstForms

/-! # TYPE-8 for raw callback arguments

Use the ordinal to choose the same judgment as writtenType8Faults.
A callback outside the const interval uses its own site. In the
interval the token walk covers each run even under another nominal. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (DeclView Site TyW WTok)
variable {sc : NameScope} {pt : Point} {s : Site} {w : TyW}
    {j k a : Nat} {q : Modules.Path} {rest tail : TyW} {qualifier items : List TyW}

/-- Prefix elaboration at a name already known to elaborate to a run. -/
def RunReplay : Prop :=
  ∀ (sc : NameScope) (site : Site) (q : Modules.Path) (k : Nat) (ts : TyW) b t,
    elabTy sc none site (.name q k :: ts) = .ok (.run b t) → ∀ suffix : TyW,
    elabArgs sc none site false 1 (.name q k :: (ts ++ suffix)) = .ok ([.ty (.run b t)], suffix)

theorem RunPath.position (path : RunPath sc pt w) :
    ∃ (pre : TyW) q k ts after b t, w = pre ++ (.name q k :: ts) ++ after ∧
      ∀ site, elabTy sc pt site (.name q k :: ts) = .ok (.run b t) := by
  induction path with
  | here ok => exact ⟨[], _, _, _, [], _, _, by simp, ok⟩
  | @child q ws item _ mem _ ih =>
    obtain ⟨before, later, rfl⟩ := List.append_of_mem mem
    obtain ⟨pre, p, k, ts, after, b, t, eq, ok⟩ := ih
    refine ⟨.name q (before ++ item :: later).length :: (before.flatten ++ pre), p, k, ts,
      after ++ later.flatten, b, t, ?_, ok⟩
    simp only [List.flatten_append, List.flatten_cons, eq, List.cons_append, List.append_assoc]

namespace ConstForms

private theorem split (d : DeclView) :
    ∃ extra, tokens (rawItems d) = before d ++ (interval d ++ extra) := by
  simp only [tokens, rawItems, nonInitializerItems, Modules.DeclView.writtenTypes, before,
    interval, formals, List.flatMap_append, List.flatMap_map, Function.comp_def, List.append_assoc]
  exact ⟨_, rfl⟩

private theorem origin {d : DeclView}
    (get : (rawTokens d)[j]? = some (pt, s, q, k, a, rest))
    (lo : offset d ≤ j) (hi : j < offset d + (interval d).length) :
    pt = none ∧ ∃ g ∈ formals d, ∃ pre : TyW, g.ty = pre ++ .fnArg q k a :: rest := by
  have off : offset d = (before d).length := by
    unfold offset
    split
    · rename_i empty
      have zero : (interval d).length = 0 := by
        simp [interval, List.isEmpty_iff.mp empty]
      omega
    · rfl
  rw [off] at lo hi
  obtain ⟨parent, atRow, _⟩ := raw_original get
  obtain ⟨extra, eq⟩ := split d
  rw [eq, List.getElem?_append_right lo,
    List.getElem?_append_left (show j - (before d).length < (interval d).length by omega)] at atRow
  obtain ⟨g, mem, hit⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atRow)
  obtain ⟨i, pos⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨rfl, rfl⟩ := rawIn_source pos
  obtain ⟨pre, cut, _⟩ := in_row pos
  exact ⟨rfl, g, mem, pre, cut⟩

theorem no_run (replay : RunReplay) (clean : Clean sc)
    {g : Modules.Generic} (mem : g ∈ formals sc.d) {pre after : TyW}
    (eq : g.ty = pre ++ w ++ after) (ne : pre ≠ []) (path : RunPath sc none w) : False := by
  obtain ⟨left, p, n, ts, right, b, t, inside, ok⟩ := path.position
  have pos : (0 + (pre ++ left).length == 0) = false := by
    apply Bool.eq_false_iff.mpr
    rw [beq_iff_eq, List.length_append]
    have : pre.length ≠ 0 := fun h => ne (List.length_eq_zero_iff.mp h)
    omega
  obtain ⟨site, absent⟩ := names clean g mem (pre ++ left) p n (ts ++ (right ++ after))
    (by simp only [eq, inside, List.append_assoc, List.cons_append])
  have hit := replay sc site p n ts b t (ok site) (right ++ after)
  simp only [constType8At, hit, pos, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at absent
  cases b <;> simp [type8Fault, rowOf, Rows.runSlice, Rows.runPaged] at absent

private theorem in_args (cut : fnArgumentItems k a rest = some (qualifier, items, tail))
    (mem : w ∈ items) : ∃ pre after : TyW, rest = pre ++ w ++ after := by
  unfold fnArgumentItems at cut
  obtain ⟨⟨ws, suffix⟩, read, eq⟩ := Option.bind_eq_some_iff.mp cut
  change some (ws.take a, ws.drop a, suffix) = _ at eq
  cases eq
  have part := Selection.partition_items read
  have incl : w ∈ ws := by
    rw [← List.take_append_drop a ws]
    exact List.mem_append_right _ mem
  obtain ⟨left, right, rfl⟩ := List.append_of_mem incl
  refine ⟨left.flatten, right.flatten ++ suffix, ?_⟩
  simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using part.symm

theorem placed (replay : RunReplay) (clean : Clean sc)
    (get : (rawTokens sc.d)[j]? = some (pt, s, q, k, a, rest))
    (lo : offset sc.d ≤ j) (hi : j < offset sc.d + (interval sc.d).length)
    (cut : fnArgumentItems k a rest = some (qualifier, items, tail)) :
    PlacedItems sc pt s items := by
  obtain ⟨rfl, g, mem, pre, eq⟩ := origin get lo hi
  intro p n ts arg _ _ _ path
  obtain ⟨left, right, part⟩ := in_args cut arg
  apply False.elim
  refine no_run replay clean mem (pre := pre ++ (.fnArg q k a :: left)) (after := right) ?_ ?_ path
  · simp only [eq, part, List.append_assoc, List.cons_append]
  · simp

end ConstForms

open ConstForms (offset interval)

private def outside (sc : NameScope) (rows : List (Point × Site × Modules.Path × Nat × Nat × TyW)) :=
  rows.flatMap fun (pt, site, _, k, a, rest) =>
    ((((fnArgumentItems k a rest).map fun (_, items, _) => items).getD []).map
      fun w => (pt, w, site)).flatMap fun (pt, w, site) =>
        match elabTy sc pt site w with
        | .ok t =>
          (type8Faults (Inventory.ofProgram sc.pr sc.l3 sc.p) (some "type argument") site t).map
            fun r => (Modules.Stage.semantic, r)
        | .error _ => []

private theorem outside_placed {rows}
    (ok : outside sc rows = []) (mem : (pt, s, q, k, a, rest) ∈ rows)
    (cut : fnArgumentItems k a rest = some (qualifier, items, tail)) :
    PlacedItems sc pt s items := by
  intro p n ts arg _ t read _
  have all := List.flatMap_eq_nil_iff.mp ok _ mem
  simp only [cut, Option.map_some, Option.getD_some] at all
  have here := List.flatMap_eq_nil_iff.mp all (pt, .name p n :: ts, s)
    (List.mem_map.mpr ⟨_, arg, rfl⟩)
  simp only [read, List.map_eq_nil_iff] at here
  exact TypingState.placed_of_type8 here

theorem Clean.raw_placements (clean : Clean sc) (replay : RunReplay) : RawPlacements sc := by
  intro pt s qs q qualifier items raw
  obtain ⟨i, k, a, rest, tail, get, _, cut⟩ := raw
  have h := clean.forms
  simp only [writtenType8Faults, List.append_eq_nil_iff] at h
  by_cases first : i < offset sc.d
  · have pass : outside sc ((rawTokens sc.d).take (offset sc.d)) = [] := h.1.1.1.1.1.2
    refine outside_placed pass ?_ cut
    exact List.mem_of_getElem? (i := i) (by simpa [List.getElem?_take, first] using get)
  by_cases middle : i < offset sc.d + (interval sc.d).length
  · exact ConstForms.placed replay clean get (Nat.le_of_not_lt first) middle cut
  let inv := Inventory.ofProgram sc.pr sc.l3 sc.p
  have pass : outside sc ((rawTokens sc.d).drop (offset sc.d + (ConstForms.checked sc inv).raw.size)) = [] :=
    h.1.1.1.2
  rw [ConstForms.size] at pass
  refine outside_placed pass ?_ cut
  apply List.mem_of_getElem? (i := i - (offset sc.d + (interval sc.d).length))
  rw [List.getElem?_drop, show offset sc.d + (interval sc.d).length +
    (i - (offset sc.d + (interval sc.d).length)) = i by omega, get]

end Kernel.L3.ArgumentExpansion
