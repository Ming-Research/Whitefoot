module

public import Whitefoot.DescribeProof.ReferentVersions.CaptureBase
public import Whitefoot.StateProof.Writes.Observations

/-! # Occupancy from observations of a parameter [STATE-6]

A read can establish presence independently of the parameter's writes.
A missing descendant gives no evidence about the enclosing map.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {d : FormalReads} {ty : σ.Ty} {c : Held} {q : Path}

/-- A value observation of an enclosing part or an occupied descendant. -/
def ObservedAlong (S : State σ) (v : SValuation) (a : ArrivalAt σ) (d : FormalReads)
    (ty : σ.Ty) (c : Held) (q : Path) : Prop :=
  let idx := frozenIndex S a.entry (evalAll σ v S) d
  ∃ o ∈ d.regions σ idx false, (∀ m, ObservationStep.measure m ∉ o) ∧
    ∃ part ∈ observePath σ (fun x => idx (.name x)) o [] ty (captureContents a.store c) d.mode.isSome,
      part.support = false ∧ (part.path <+: q ∨ q <+: part.path ∧ part.value.isSome = true)

/-- A whole observation of a projected parameter enumerates the original
capture. Its ordinal comes from the landed place, even for a nested map. -/
theorem ObservedAlong.whole {root : String} {projection : Option String} {p : Place}
    (region : [] ∈ d.regions σ (frozenIndex S a.entry (evalAll σ v S) d) false)
    (formal : S.formal? root = some d) (proj : S.projectionOf root = projection)
    (read : contentIn (evalAll σ v S) d.capture = some c)
    (lands : LandsFrom projection (v.place root) (projection.bind (contentIn (evalAll σ v S))) p q)
    (elem : d.mode.isSome = true → ∃ el, σ.element ty = some el) :
    ObservedAlong S v a d ty c q := by
  refine ⟨[], region, fun _ => List.not_mem_nil, ?_⟩
  cases mode : d.mode.isSome with
  | false =>
    rw [observe_nil]
    exact ⟨_, List.mem_cons_self, rfl, .inl ⟨q, rfl⟩⟩
  | true =>
    obtain ⟨el, he⟩ := elem mode
    rw [projection_of_formal formal, mode, ite_eq_left rfl] at proj
    rw [← proj] at lands
    obtain ⟨b, es, ks, i, z, tail, parent, slot, rfl, _⟩ := lands
    rw [Option.bind_some, read] at parent
    have inside : i < es.length := (List.getElem?_eq_some_iff.1 slot).1
    rw [Option.some.inj parent, captureContents, observe_elements _ [] ty el _ he]
    have mem : i ∈ List.range (projectRange a.store es).partCount :=
      List.mem_range.mpr (by rw [projectRange_count]; exact inside)
    exact ⟨_, List.mem_map_of_mem mem, rfl, .inl ⟨tail, rfl⟩⟩

private theorem terminal_value (laws : StateLaws σ) {w : Option Owned} {projected : Bool}
    {idx : String → Option Int} {o : ObservationPath} {part : ObservedPart}
    (base : ReadBase σ ty w projected) (plain : ∀ m, ObservationStep.measure m ∉ o)
    (mem : part ∈ observePath σ idx o [] ty w projected) (terminal : part.support = false) :
    part.value = w.bind (·.at? part.path) := by
  cases projected with
  | false =>
    obtain ⟨r, path, _, val, _⟩ := Writes.observe_terminal idx o [] ty w plain part mem terminal
    rw [path, List.nil_append]
    exact val
  | true =>
    obtain ⟨el, x, elem, rfl, _⟩ := base
    obtain ⟨i, r, path, _, val⟩ := Writes.range_terminal laws idx elem x o plain part mem terminal
    rw [path, Option.bind_some, at_cons]
    exact val

theorem ObservedAlong.present {root ev : String} (seen : ObservedAlong S v a d ty c q)
    (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    (ver : S.rootVer root = some ev) (formal : S.formal? root = some d)
    (read : contentIn (evalAll σ v S) d.capture = some c) (typed : S.tyOf ev = some ty)
    (there : ReferentThere σ a.store ty c)
    (base : ReadBase σ ty (contentValue (evalAll σ v S) ev) d.mode.isSome)
    (actual : ((captureContents a.store c).bind (·.at? q)).isSome = true) :
    ((contentValue (evalAll σ v S) ev).bind (·.at? q)).isSome = true := by
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  dsimp only at agree
  have current := versionOf_of_agreement laws agree
  unfold VersionOf at current
  rw [formal] at current
  obtain ⟨h, u, cap, type, held, rest⟩ := current
  obtain rfl : h = c := Option.some.inj (cap.symm.trans read)
  obtain rfl : u = ty := Option.some.inj (type.symm.trans typed)
  simp only [Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨o, region, plain, part, mem, terminal, along⟩ := seen
  have eq := (region_agrees region rest.1 rest.2.1).1
  have store := terminal_value laws (ReferentVersions.there_typed (a := a) (d := d) held there) plain mem terminal
  rw [eq] at mem
  have version := terminal_value laws base plain mem terminal
  rcases along with ⟨tail, rfl⟩ | ⟨⟨tail, path⟩, full⟩
  · rw [HeaderPlaces.bind_at_append, ← version, store, ← HeaderPlaces.bind_at_append]
    exact actual
  · rw [version, ← path, HeaderPlaces.bind_at_append] at full
    cases found : (contentValue (evalAll σ v S) ev).bind (·.at? q) with
    | none => rw [found] at full; cases full
    | some => rfl

end Kernel.DescribeProof.SavedPlaces
