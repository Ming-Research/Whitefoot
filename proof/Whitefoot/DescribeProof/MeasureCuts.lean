import Whitefoot.DescribeProof.LedAlike
import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
import Whitefoot.DescribeProof.ReferentVersions.Headers
import Whitefoot.DescribeProof.ReferentVersions.Outer
import Whitefoot.DescribeProof.MeasureCalls
import Whitefoot.DescribeProof.MeasureRanges
import Whitefoot.DescribeProof.MeasureTransfers
import Whitefoot.DescribeProof.ReferentVersions.Stored
import Whitefoot.DescribeProof.ReferentVersions.Separation

/-! # Typed cuts and the completed versions around them -/

namespace Kernel.StateProof

section Returned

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

end Returned

open Kernel.StateProof.CallWrites ReferentVersions Growing Writes

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v u : SValuation} {a b : ArrivalAt σ}
  {r : String} {d : FormalReads} {ty : σ.Ty} {h : Held}

theorem completed_bases {later : List (Act σ)} (prior : ReferentVersionsAt st v a later) (cover : CoversUnder σ st a v) :
    PointValues.SingleBases st v ∧ VersionsTyped st v := by
  exact ⟨single_bases_of_read_base prior.bases, prior.versionsTyped cover⟩

variable {row : List RowEntry} {params : List (RootEntry σ.toRelSetting)}
  {result : RootEntry σ.toRelSetting}

/-- The table node uses the same valuation as the region writes. -/
theorem stored_version_at {op name before : String} {k : Nat} {target : TableTarget}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (args : ReturnArgs σ st info v params) (returned : CallReturned σ st info v a b params result)
    (table : σ.rowOp info.callee = some op)
    (windows : ∀ t ∈ (tableCall st info op).targets, ∀ p q,
      t.place v (evalAll σ v st) = some (p, q) →
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) = ownedAt a.store p)
    (member : (k, target) ∈ (tableCall st info op).windows)
    (supply : u = v.supply (newInputs st (callWritten σ st info) (rootContent st b)))
    (node : (callValued σ st info).node? name =
      some ⟨name, .ver (.stored before (tableCall st info op) k target), ty⟩)
    (value : ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callValued σ st info)) before))
    (under : ∀ p q, target.place v (evalAll σ v st) = some (p, q) → BelowCut row d h p q) :
    ValueAt σ row b.store r d ty h (contentValue (evalAll σ u (callValued σ st info)) name) := by
  have same := value.stored laws wf formed args returned table windows member supply node under
  rw [contentValue_eq, same, ← contentValue_eq]
  exact value

end Kernel.StateProof
