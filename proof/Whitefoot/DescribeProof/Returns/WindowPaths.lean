import Whitefoot.DescribeProof.Returns.WindowLevels
import Whitefoot.StateProof.Header.WindowPlaces

/-! # Paths below each window delivered by a table row -/

namespace Kernel.DescribeProof.Returns

open StateProof.NamedPlaces

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root : String} {p : Place} {old actual out : Owned}

/-- The output comparison holds on every suffix, so filtering for
surviving references does not require a hypothesis on the history. -/
private theorem leads_of_paths {x y z : Option Owned} (paths : ∀ s, LeadsOn x y z s) :
    leadsBelow σ st v a root p x y z = true := by
  unfold leadsBelow
  apply List.all_eq_true.mpr
  rintro ⟨r, ver⟩ _
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro e _
  let s := e.path.drop p.path.length
  simp only [Bool.or_eq_true, ← or_assoc]
  by_cases both : (aggregatesAbove x s && aggregatesAbove y s) = true
  · right
    obtain ⟨first, last⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨above, tags⟩ := paths s (aggregates_stand.mp first) (aggregates_stand.mp last)
    refine Bool.and_eq_true_iff.mpr ⟨aggregates_stand.mpr above, List.all_eq_true.mpr ?_⟩
    intro i hi
    have lt : i < s.length := List.mem_range.mp hi
    have cut : s = s.take i ++ s[i] :: s.drop (i + 1) :=
      (List.take_append_drop i s).symm.trans (congrArg (s.take i ++ ·) (List.drop_eq_getElem_cons lt))
    exact Bool.or_eq_true_iff.mpr ((tags _ _ _ cut).imp (fun eq => beq_iff_eq.mpr eq)
      (fun eq => beq_iff_eq.mpr eq))
  · left
    right
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr both

theorem identical_leads {x : Option Owned} :
    leadsBelow σ st v a root p x (some actual) (some actual) = true :=
  leads_of_paths fun _ _ after => ⟨after, fun _ _ _ _ => .inr rfl⟩

private theorem LevelFrom.tag {pre tail : Path} {k : Nat} (level : LevelFrom out old pre k tail) :
    (out.at? pre).bind Owned.tag? = (old.at? pre).bind Owned.tag? := by
  obtain ⟨_, _, _, _, _, left, right, _⟩ := level
  rw [left, right]
  rfl

theorem PartialOutputs.leads (outputs : PartialOutputs old actual out) :
    leadsBelow σ st v a root p (some old) (some actual) (some out) = true := by
  apply leads_of_paths
  intro s before after
  refine ⟨outputs.above (path := s) before after, ?_⟩
  intro pre k tail cut
  exact (outputs.level before after cut).imp LevelFrom.tag LevelFrom.tag

end Kernel.DescribeProof.Returns
