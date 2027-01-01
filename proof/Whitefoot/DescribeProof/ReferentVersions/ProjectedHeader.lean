module

public import Whitefoot.DescribeProof.ReferentVersions.Headers

/-!
# A loop over a projected run (#2199)

The whole-run write entry compares each captured place at its original
index. This is enough for all the elements of a mixed version. A path
outside that capture has no actual element to take from the store.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop} {root : String} {d : FormalReads}
  {ty : σ.Ty} {h : Held} {s t : Store} {o x m : Owned}

structure ProjectedHeader (row : List RowEntry) (d : FormalReads) (h : Held) (o : Owned) : Prop where
  projected : d.mode.isSome = true
  count : ∃ b es ks, h = .range b es ks ∧ o.partCount = es.length
  written : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []

private theorem reaches_slot {i : Nat} (lt : i < m.partCount) : StateProof.Reaches m [i] := by
  cases m with
  | agg => exact .one lt
  | _ => simp [Owned.partCount] at lt

theorem projected_reaches (size : ∃ b es ks, h = .range b es ks ∧ o.partCount = es.length)
    (actual : captureContents t h = some x) (mix : Mix o x m)
    {e : RowEntry} {cut : Path} {z : Place} (path : CutPath e h cut z) :
    StateProof.Reaches m cut ∧ StateProof.Reaches x cut := by
  obtain ⟨b, es, ks, rfl, count⟩ := size
  obtain ⟨_, i, rfl, slot⟩ := path
  change some (projectRange t es) = some x at actual
  cases actual
  have input := projectRange_count t es
  have final : m.partCount = es.length := by
    rcases mix.header with left | right
    · exact left.2.symm.trans count
    exact right.2.symm.trans input
  have lt := (List.getElem?_eq_some_iff.mp slot).1
  exact ⟨reaches_slot (final.symm ▸ lt), reaches_slot (input.symm ▸ lt)⟩

theorem ProjectedHeader.reaches (run : ProjectedHeader row d h o)
    (actual : captureContents t h = some x) (mix : Mix o x m)
    {e : RowEntry} {cut : Path} {z : Place} (path : CutPath e h cut z) :
    StateProof.Reaches m cut ∧ StateProof.Reaches x cut :=
  projected_reaches run.count actual mix path

theorem ProjectedHeader.assembled (run : ProjectedHeader row d h o)
    (before : ValueAt σ row alive s root d ty h (some o))
    (actual : captureContents t h = some x) (there : ReferentThere σ t ty h)
    (mix : Mix o x m)
    (agree : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter →
      ComparedAt t e h (some m)) : ValueAt σ row alive t root d ty h (some m) := by
  have full := filled_there there
  rw [actual] at full
  refine ⟨fun tracked => ?_, fun _ => rfl, fun _ => rfl, fun tracked => (before.filled tracked).mixed full mix, agree⟩
  obtain ⟨b, es, ks, rfl, _⟩ := run.count
  change some (projectRange t es) = some x at actual
  cases actual
  have base := before.base tracked
  rw [run.projected] at base ⊢
  obtain ⟨el, _, elem, eq, typed⟩ := base
  cases eq
  obtain ⟨_, _, _, _, el', same, each⟩ := there
  cases elem.symm.trans same
  obtain ⟨e, mem, cat, param, whole⟩ := run.written
  refine ⟨_, m, elem, rfl, ?_⟩
  intro i y found
  cases slot : es[i]? with
  | some p =>
    have match_ : m.at? [i] = ownedAt t p := (agree e mem cat param).values [i] p ⟨whole, i, rfl, slot⟩
    obtain ⟨_, held, fit⟩ := each p (List.mem_of_getElem? slot)
    cases found.symm.trans (match_.trans held)
    exact typed_of_typedHeld fit
  | none =>
    have absent : (projectRange t es).at? [i] = none := by rw [projectRange_get, slot]; rfl
    rcases mix.at [i] with left | right | ⟨_, _, _, _, input, _⟩
    · exact typed i y (left.symm.trans found)
    · cases found.symm.trans (right.trans absent)
    · cases absent.symm.trans input

end Kernel.ReferentVersions
