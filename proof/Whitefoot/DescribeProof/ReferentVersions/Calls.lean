module

public import Whitefoot.DescribeProof.MeasureCalls
public import Whitefoot.DescribeProof.ReferentVersions.CallNodes
public import Whitefoot.DescribeProof.ReferentVersions.ChangedPaths
public import Whitefoot.DescribeProof.ReferentVersions.CutTransfers
public import Whitefoot.DescribeProof.ClauseReads.Shape

/-!
# Parameter versions at the end of the call's region writes (#2199)

Use the physical frame at the same captured place as the caller's row.
The incoming version can differ from the store outside that row. A
projected root takes an element at its original index. The storage of a
table result is a separate step after these writes.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof
open DescribeProof.ReturnVersions (store_node mixed_node)

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
  {root : String} {row : List RowEntry} {alive : String → Prop} {d : FormalReads} {ty : σ.Ty} {h : Held}
  {old new : Option Held}

theorem CutPath.place {e : RowEntry} {cut : Path} {z : Place} (path : CutPath e h cut z) :
    placeOf h cut = some z := by
  cases h with
  | owned => exact False.elim path
  | ref =>
    obtain ⟨_, rfl⟩ := path
    rfl
  | range =>
    obtain ⟨_, i, rfl, slot⟩ := path
    simp [placeOf, slot]

theorem AgreesAt.returned_frame {e : RowEntry} (before : AgreesAt a.store e h (ownedOf old))
    (capture : Captured st v a b root h)
    (kept : ∀ cut z, CutPath e h cut z → ∀ tail,
      (∀ q, PathAt st info v a.store root q → ¬ q <+: (cut ++ tail) ∧ ¬ (cut ++ tail) <+: q) →
      ownedAt a.store (z.below tail) = ownedAt b.store (z.below tail))
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old) : AgreesAt b.store e h (ownedOf new) := by
  intro cut z path
  have frame := kept cut z path
  rcases writes with ⟨none_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, x, m, rfl, input, rfl, mixed, layout⟩
  · rw [before cut z path]
    simpa [Place.below] using frame [] (fun q mem => absurd mem (none_ q))
  · rw [capture.after]
    exact agrees_entry _ _ _ _ _ path
  · have actual := agrees_entry b.store e h cut z path
    rw [← capture.after, input] at actual
    exact AgreesAt.call_cut (old := w) (input := x) before path actual mixed layout frame

theorem AgreesAt.returned {e : RowEntry} (before : AgreesAt a.store e h (ownedOf old))
    (returned : CallReturned σ st info v a b params result)
    (capture : Captured st v a b root h)
    (apart : ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info v a.store root p → p.overlaps z = false)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old) : AgreesAt b.store e h (ownedOf new) := by
  exact before.returned_frame capture
    (fun cut z path => call_cut_frame returned capture path.place (apart cut z path)) writes

/-- Extend the comparison past a previously completed call. For each
ancestor the mixed version either takes it from the updated store or
retains its previous node. A write through another root cannot cover
that ancestor without also covering the cut. -/
theorem ComparedAt.returned {e : RowEntry} {σ : StateSetting} {st : State σ} {info : CallInfo σ} {val : SValuation}
    {start stop : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {root : String} {old new : Option Held}
    (before : ComparedAt start.store e h (ownedOf old))
    (returned : CallReturned σ st info val start stop params result)
    (capture : Captured st val start stop root h)
    (apart : ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info val start.store root p → p.overlaps z = false)
    (writes : Became (PathAt st info val start.store root) (PathAt st info val start.store root)
      (rootContent st stop root) new old) : ComparedAt stop.store e h (ownedOf new) := by
  refine ⟨before.values.returned returned capture apart writes, ?_⟩
  intro r z path y pre ne
  have kept (off : ∀ q, PathAt st info val start.store root q → ¬ q <+: y) :
      nodeAt (ownedOf old) y = nodeAt (captureContents stop.store h) y := by
    rw [before.nodes r z path y pre ne]
    have prior := returned_of (u := val) rfl rfl rfl returned
    symm
    refine node_of_place fun place at_ => store_node prior.changed ?_
    have found : placeOf h y = some place := by cases h <;> cases y <;> exact at_
    intro dest written
    apply Bool.eq_false_iff.mpr
    intro covers
    rcases written_split root written with ⟨item, mem, q, paths, eq⟩ | other
    · exact off q ⟨item, mem, paths⟩ (placeOf_order capture.apart (capture.path item.1 dest q eq) found covers)
    have hit := ov_covers_trans covers (placeOf_mono found path.place pre)
    exact Bool.false_ne_true ((apart r z path dest other).symm.trans (Bool.or_eq_true_iff.mpr (.inl hit)))
  rcases writes with ⟨none_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, x, m, rfl, input, rfl, mixed, layout⟩
  · exact kept fun q mem => absurd mem (none_ q)
  · rw [capture.after]
  change nodeAt (some m) y = _
  by_cases under : ∃ q, PathAt st info val start.store root q ∧ q <+: y
  · obtain ⟨q, mem, prefixOfY⟩ := under
    obtain ⟨outer, written, first, takes⟩ := taken_at layout mem
    rw [← capture.after, input]
    exact congrArg (Option.map Owned.node) (mixed.under outer y written takes (first.trans prefixOfY))
  have off : ∀ q, PathAt st info val start.store root q → ¬ q <+: y :=
    fun q mem pre => under ⟨q, mem, pre⟩
  exact (mixed_node mixed layout y off).trans (kept off)

/-- A static cut contains each physical write. For a window, use its
outer field path and supply the type of the actual window there. -/
structure CallCuts (σ : StateSetting) (row : List RowEntry) (d : FormalReads) (ty : σ.Ty)
    (h : Held) (Q : Path → Prop) (w : Owned) (s : Store) (cuts : List Path) : Prop where
  apart : cuts.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p)
  covers : ∀ p, Q p → ∃ q ∈ cuts, q <+: p
  named : ∀ q ∈ cuts, ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
    ∃ z, CutPath e h q z
  plain : d.mode.isSome = false → ∀ q ∈ cuts, ∃ y, (captureContents s h).bind (·.at? q) = some y ∧
    FitsPart σ ty w q y ∧ (q ≠ [] → (w.setAt q none).isSome = true) ∧
    ∀ p, p <+: q → p ≠ q → (writeShapeAt (some w) p).join.isSome = true
  range : d.mode.isSome = true → ∃ base es ks, h = .range base es ks

variable {w x m : Owned} {Q : Path → Prop} {cuts : List Path} {s : Store}

private theorem cuts_not_above {u q : Path}
    (sep : cuts.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p))
    (hu : u ∈ cuts) (hq : q ∈ cuts) (ne : u ≠ q) : ¬ u <+: q := by
  induction cuts with
  | nil => cases hu
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.1 sep
    rcases List.mem_cons.1 hu with rfl | inTail
    · exact (head q ((List.mem_cons.1 hq).resolve_left (Ne.symm ne))).1
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (head u inTail).2
    exact ih tail inTail hq

theorem CallCuts.rebuild (plan : CallCuts σ row d ty h Q w s cuts) (laws : StateLaws σ)
    (before : ReadBase σ ty (some w) d.mode.isSome)
    (above : ∀ p, (∀ q, Q q → ¬ q <+: p) → writeShapeAt (some m) p = writeShapeAt (some w) p)
    (outside : ∀ p, (∀ q, Q q → ¬ q <+: p ∧ ¬ p <+: q) → m.at? p = w.at? p)
    (there : ReferentThere σ s ty h)
    (after : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h (some m)) :
    ReadBase σ ty (some m) d.mode.isSome := by
  have agrees : ∀ q ∈ cuts, m.at? q = (captureContents s h).bind (·.at? q) := by
    intro q mem
    obtain ⟨e, he, cat, param, z, path⟩ := plan.named q mem
    exact (after e he cat param q z path).trans (agrees_entry s e h q z path).symm
  have beside : ∀ p, (∀ q ∈ cuts, ¬ q <+: p ∧ ¬ p <+: q) → w.at? p = m.at? p := by
    intro p off
    refine (outside p ?_).symm
    intro r written
    obtain ⟨q, mem, le⟩ := plan.covers r written
    exact ⟨fun h => (off q mem).1 (le.trans h), fun h =>
      (List.prefix_or_prefix_of_prefix le h).elim (off q mem).1 (off q mem).2⟩
  cases mode : d.mode.isSome with
  | false =>
    rw [mode] at before
    intro y eq
    cases eq
    refine replacements_typed laws (before w rfl) cuts plan.apart ?_ ?_ beside
    · intro q mem
      obtain ⟨_, _, _, part, shape⟩ := plan.plain mode q mem
      refine ⟨fun p le ne => ⟨?_, shape p le ne⟩, part⟩
      refine (above p ?_).symm
      intro r written below
      obtain ⟨u, hu, first⟩ := plan.covers r written
      have up := first.trans below
      by_cases same : u = q
      · subst u
        exact ne (prefix_antisymm le up)
      exact cuts_not_above plan.apart hu mem same (up.trans le)
    · intro q mem
      obtain ⟨y, found, fits, _⟩ := plan.plain mode q mem
      exact ⟨y, (agrees q mem).trans found, fits⟩
  | true =>
    rw [mode] at before
    obtain ⟨base, es, ks, rfl⟩ := plan.range mode
    obtain ⟨_, _, _, _, el, elem, each⟩ := there
    obtain ⟨_, _, same, eq, typed⟩ := before
    cases eq
    rw [elem] at same
    cases same
    refine ⟨_, m, elem, rfl, ?_⟩
    intro i y found
    by_cases mem : [i] ∈ cuts
    · have atSlot : m.at? [i] = (projectRange s es).at? [i] := agrees _ mem
      rw [found, projectRange_get] at atSlot
      obtain ⟨p, slot, held⟩ := Option.bind_eq_some_iff.1 atSlot.symm
      obtain ⟨_, value, fit⟩ := each p (List.mem_of_getElem? slot)
      cases held.symm.trans value
      exact typed_of_typedHeld fit
    · refine typed i y ((beside [i] ?_).trans found)
      intro q hq
      obtain ⟨e, _, _, _, z, path⟩ := plan.named q hq
      obtain ⟨_, j, rfl, _⟩ := path
      exact ⟨fun le => mem ((List.cons_prefix_cons.mp le).1 ▸ hq),
        fun le => mem ((List.cons_prefix_cons.mp le).1.symm ▸ hq)⟩

theorem CallCuts.base (plan : CallCuts σ row d ty h Q w s cuts) (laws : StateLaws σ)
    (before : ReadBase σ ty (some w) d.mode.isSome) (mix : Mixed Q w x m)
    (there : ReferentThere σ s ty h)
    (after : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h (some m)) :
    ReadBase σ ty (some m) d.mode.isSome :=
  plan.rebuild laws before mix.parents mix.beside there after

/-- The complete region fold, before the table-specific stored nodes.
A root with unchanged content uses only its previous type and the frame. -/
theorem ValueAt.called (laws : StateLaws σ)
    (before : ValueAt σ row alive a.store root d ty h (ownedOf old))
    (returned : CallReturned σ st info v a b params result)
    (capture : Captured st v a b root h)
    (apart : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ∀ cut z, CutPath e h cut z → ∀ p, OtherAt st info v a.store root p → p.overlaps z = false)
    (writes : Became (PathAt st info v a.store root) (PathAt st info v a.store root)
      (rootContent st b root) new old)
    (changed : Tracked row alive root d → new ≠ old → ReferentThere σ b.store ty h ∧
      ∀ w, ownedOf old = some w → ∀ x, captureContents b.store h = some x → ∃ cuts,
        CallCuts σ row d ty h (DifferingWrite (PathAt st info v a.store root) w x) w b.store cuts)
    (range : d.mode.isSome = true → ∃ base es ks, h = .range base es ks) :
    ValueAt σ row alive b.store root d ty h (ownedOf new) := by
  by_cases tracked : Tracked row alive root d
  case neg =>
    refine .untracked tracked fun mode => ?_
    rcases writes with ⟨_, rfl⟩ | ⟨empty, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩
    · exact before.counted mode
    · obtain ⟨_, _, _, rfl⟩ := range mode
      rw [capture.after] at empty
      cases empty
    · rfl
  have agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ComparedAt b.store e h (ownedOf new) := fun e mem cat param =>
    (before.compared e mem cat param).returned returned capture (apart e mem cat param) writes
  by_cases eq : new = old
  · subst new
    exact ⟨before.base, before.present, before.counted, before.filled, agree⟩
  obtain ⟨there, plans⟩ := changed tracked eq
  have full : FilledSlots h (ownedOf (rootContent st b root)) := by
    rw [capture.after]
    exact filled_there there
  have slots := fun tracked => (before.filled tracked).called full writes
  rcases writes with ⟨_, same⟩ | ⟨empty, _⟩ | ⟨u, p, z, rfl, input, rfl, mix, due⟩
  · exact absurd same eq
  · obtain ⟨_, present, _⟩ := there
    rw [capture.after, present] at empty
    cases empty
  · -- Agreement and occupancy above use every declared write. Only the
    -- replacement proof can discard unchanged parts of the returned input.
    obtain ⟨_, plan⟩ := plans u rfl p (capture.after.symm.trans input)
    exact ⟨fun _ => plan.base laws (before.base tracked) (mixed_differences mix due) there
      (fun e mem cat param => (agree e mem cat param).values), fun _ => rfl, fun _ => rfl, slots, agree⟩

end Kernel.ReferentVersions
