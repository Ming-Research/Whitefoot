import Whitefoot.DescribeProof.MeasureCuts
import Whitefoot.DescribeProof.LedAlike
import Whitefoot.DescribeProof.ReferencesSelect.WalksKept

/-! # Relating a physical replacement to a typed part of the saved version -/

namespace Kernel.StateProof

open ReferentVersions DescribeProof.ReferencesSelect

variable {σ : StateSetting} {ty el target : σ.Ty} {s t : Store} {row : List RowEntry}
  {r : String} {d : FormalReads} {e : RowEntry} {old new y : Owned} {z : Place}
  {keys : List Place} {cut tail : Path} {idx : String → Option Int} {path : SPath}

private theorem fits_path (way : TypeLeads σ (tagsIn old) ty tail target)
    (present : (old.at? tail).isSome = true) (typed : σ.typed y target = true) :
    FitsPart σ ty old tail y := by
  have part := typed
  cases tail with
  | nil =>
    rcases leads_first way with ⟨_, rfl⟩ | ⟨p, q, _, eq, step, _⟩
    · exact part
    exact absurd (List.append_eq_nil_iff.mp eq.symm).1 (typeStep_ne_nil step)
  | cons => exact ⟨target, way, present, part⟩

private theorem fits_some (fit : FitsPart σ ty old tail y) : FitsEdit σ ty (some old) tail y := by
  cases tail with
  | nil => exact fit
  | cons =>
    intro x eq
    cases eq
    exact fit

/-- Follow the version to the enclosing cut. Below it use the actual
write's path, including the active tags of the physical subvalue. -/
theorem single_edit_at (value : ValueAt σ row s r d ty (.ref z keys) (some old))
    (single : d.mode.isSome = false)
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (atCut : cut = e.path.below) (walk : walkPath σ idx old ty path = some (cut, el))
    (way : TypeLeads σ (tagsAt s (z.below cut)) el tail target)
    (present : (ownedAt s ((z.below cut).below tail)).isSome = true)
    (typed : typedHeld σ (.owned y) target = true) :
    EditFits σ d ty (some old) (cut ++ tail) y := by
  have same := (value.agrees e member writes param).suffix
    (show CutPath e (.ref z keys) cut (z.below cut) from ⟨atCut, rfl⟩)
  have tags : (fun q => tagsIn old (cut ++ q)) = tagsAt s (z.below cut) := by
    funext q
    exact congrArg (fun x : Option Owned => x.bind Owned.tag?) (same q)
  rw [← tags] at way
  rw [← same tail] at present
  have route := leads_append (leads_of_walk _ _ _ _ _ walk) way
  exact ⟨fun _ => fits_some (fits_path route present (Bool.and_eq_true_iff.mp typed).2), by simp [single]⟩

/-- A subrange's ordinal has already been translated to the original
capture index. Only the selected element supplies the base of the walk. -/
theorem range_edit_at {base : RunBase} {es : List Place} {i : Nat}
    (value : ValueAt σ row s r d ty (.range base es keys) (some old))
    (range : d.mode.isSome = true)
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (whole : e.path.steps = []) (slot : es[i]? = some z) (element : σ.element ty = some el)
    (way : TypeLeads σ (tagsAt s z) el tail target)
    (present : (ownedAt s (z.below tail)).isSome = true)
    (typed : typedHeld σ (.owned y) target = true) :
    EditFits σ d ty (some old) (i :: tail) y := by
  refine ⟨by simp [range], fun _ => ⟨i, tail, rfl, ?_⟩⟩
  intro other eq
  obtain rfl := Option.some.inj (element.symm.trans eq)
  rw [Option.bind_some, value.range_cut member writes param whole slot]
  change (ownedAt s ⟨z.root, z.path ++ tail⟩).isSome = true at present
  rw [ownedAt_suffix] at present
  cases atZ : ownedAt s z with
  | none => rw [atZ] at present; cases present
  | some x =>
    rw [atZ, Option.bind_some] at present
    rw [tagsAt_owned atZ] at way
    exact fits_some (fits_path way present (Bool.and_eq_true_iff.mp typed).2)

private theorem walk_reaches (laws : StateLaws σ) (base : σ.typed old ty = true)
    (walk : walkPath σ idx old ty path = some (cut, el)) :
    old.unmapped cut = true ∧ Reaches old cut ∧ ∃ x, old.at? cut = some x ∧ σ.typed x el = true := by
  have clear : old.unmapped cut = true := by
    by_cases empty : path = []
    · subst path
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
      rw [← walk.1]
      rfl
    exact partAt_unmapped (LedAlike.walk_inside laws base empty walk)
  obtain ⟨x, held⟩ := Option.isSome_iff_exists.mp (walk_present laws _ _ _ _ _ base walk)
  exact ⟨clear, reaches_cut clear held, x, held, laws.parts _ _ _ _ _ _ _ base walk held⟩

/-- The same static path reaches the cut before and after the call or
loop. The returned value may have a different internal layout. -/
theorem returned_cut_at (laws : StateLaws σ)
    (value : ValueAt σ row s r d ty (.ref z keys) (some old))
    (single : d.mode.isSome = false)
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (atCut : cut = e.path.below) (there : ReferentThere σ t ty (.ref z keys))
    (actual : captureContents t (.ref z keys) = some new)
    (first : walkPath σ idx old ty path = some (cut, el))
    (last : walkPath σ idx new ty path = some (cut, el)) :
    TypedCut σ row d ty (.ref z keys) old t cut ∧ Reaches old cut ∧ Reaches new cut := by
  have base := value.base
  rw [single] at base
  obtain ⟨x, held, typed⟩ := there
  have same := Option.some.inj (held.symm.trans actual)
  subst new
  have full : typedHeld σ (.owned x) ty = true := typed
  obtain ⟨clear, left, u, prev, _⟩ := walk_reaches laws (base old rfl) first
  obtain ⟨_, right, y, next, part⟩ := walk_reaches laws (Bool.and_eq_true_iff.mp full).2 last
  refine ⟨⟨⟨e, member, writes, param, z.below cut, atCut, rfl⟩, fun _ => ⟨clear, y, ?_, ?_⟩⟩, left, right⟩
  · rw [held, Option.bind_some, next]
  · exact fits_path (leads_of_walk _ _ _ _ _ first) (Option.isSome_iff_exists.mpr ⟨u, prev⟩) part

end Kernel.StateProof
