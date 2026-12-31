module

public import Whitefoot.DescribeProof.LedAlike
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.DescribeProof.ReferentVersions.Headers
public import Whitefoot.DescribeProof.ReferentVersions.Outer
public import Whitefoot.DescribeProof.MeasureCalls
public import Whitefoot.DescribeProof.MeasureRanges
public import Whitefoot.DescribeProof.MeasureTransfers
public import Whitefoot.DescribeProof.ReferentVersions.Stored
public import Whitefoot.DescribeProof.ReferentVersions.Separation

/-! # Typed cuts and the completed versions around them -/

@[expose] public section


namespace Kernel.StateProof

section Returned

open ReferentVersions DescribeProof.ReferencesSelect

variable {σ : StateSetting} {ty el target : σ.Ty} {s t : Store} {row : List RowEntry} {alive : String → Prop}
  {r : String} {d : FormalReads} {e : RowEntry} {old new y : Owned} {z : Place}
  {keys : List Place} {cut tail : Path} {idx : String → Option Int} {path : SPath}

theorem fits_path (way : TypeLeads σ (tagsIn old) ty tail target)
    (present : (old.at? tail).isSome = true) (typed : σ.typed y target = true) :
    FitsPart σ ty old tail y := by
  have part := typed
  cases tail with
  | nil =>
    rcases leads_first way with ⟨_, rfl⟩ | ⟨p, q, _, eq, step, _⟩
    · exact part
    exact absurd (List.append_eq_nil_iff.mp eq.symm).1 (typeStep_ne_nil step)
  | cons => exact ⟨target, way, present, part⟩

theorem walk_reaches (laws : StateLaws σ) (base : σ.typed old ty = true)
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
    (value : ValueAt σ row alive s r d ty (.ref z keys) (some old))
    (single : d.mode.isSome = false)
    (member : e ∈ row) (writes : e.cat = .writes) (param : e.path.param = d.parameter)
    (atCut : cut = e.path.below) (there : ReferentThere σ t ty (.ref z keys))
    (actual : captureContents t (.ref z keys) = some new)
    (first : walkPath σ idx old ty path = some (cut, el))
    (last : walkPath σ idx new ty path = some (cut, el)) :
    TypedCut σ row d ty (.ref z keys) old t cut ∧ Reaches old cut ∧ Reaches new cut := by
  have base := value.base (tracked_row member writes param fun range => by simp [single] at range)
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

end Returned

open ReferentVersions

/-- An ordinary root uses the store. A parameter needs to be tracked
only if this is the root whose version is being read. -/
def MeasureBases {σ : StateSetting} (row : List RowEntry) (alive : String → Prop)
    (st : State σ) (v : SValuation) : Prop :=
  ∀ r, (∀ d, st.formal? r = some d → Tracked row alive r d) → VersionTyped st v r

end Kernel.StateProof
