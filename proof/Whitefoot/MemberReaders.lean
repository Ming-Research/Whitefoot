module

public import Whitefoot.Interface.Constructs
public import Whitefoot.OverlapCase
public import Whitefoot.RowsAlong
public import Whitefoot.SecondCase

/-!
# The readers of the rows name an activation as the owner of its bindings

`RowsAlong.ReaderFollows`, which the step of a member's row asks of what the
later parts give the rows, for the release part L4 derives (`releaseParam`)
and for the parameters of the concrete programs.
-/

@[expose] public section


namespace Kernel
namespace RowsAlong

variable {f : Root → Root} {a a' : ActId}

/-- A list of bindings with their walks is, in another activation, the list
under its places' other names. -/
private theorem bindings_follow {α : Type} (names : ∀ n, f (.binding a n) = .binding a' n) (name : α → String)
    (walk : α → Owned → List ObjId) (l : List α) :
    l.map (fun e => (Place.binding a' (name e), walk e)) =
      releasesRenamed f (l.map fun e => (Place.binding a (name e), walk e)) := by
  simp only [releasesRenamed, List.map_map]
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp, Place.binding, Place.renamed, names]

/-- The releases part L4 derives on an edge [STOR-3]. -/
theorem releaseParam_follows {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty)
    (edge : SourcePt → List String → Body Ty × AState Ty × List (List String))
    (names : ∀ n, f (.binding a n) = .binding a' n) (pt : SourcePt) (gone : List String) :
    releaseParam tc edge pt a' gone = releasesRenamed f (releaseParam tc edge pt a gone) :=
  bindings_follow (α := String × Ty) names (fun e => e.1) (fun e => releaseWalk tc e.2)
    (edgeReleases (edge pt gone).1 (edge pt gone).2.1 (edge pt gone).2.2)

theorem releasesOf_follows (live : List ((String × String) × String)) (names : ∀ n, f (.binding a n) = .binding a' n)
    (pt : SourcePt) (gone : List String) : releasesOf live pt a' gone = releasesRenamed f (releasesOf live pt a gone) := by
  unfold releasesOf releasesRenamed
  rw [List.map_filterMap]
  refine congrArg (fun F => List.filterMap F gone) (funext fun b => ?_)
  cases live.find? (·.1 == (pt.fn, b)) with
  | none => rfl
  | some e => simp only [Option.map_some, Place.binding, Place.renamed, names]

theorem firstCase_follows : ReaderFollows firstCaseParams where
  release names pt gone := releasesOf_follows firstCaseLive names pt gone
  remaining _ _ _ := rfl
  displaced _ _ _ _ := rfl
  parts _ _ := rfl

theorem secondCase_follows : ReaderFollows secondCaseParams where
  release names pt gone := bindings_follow names id (fun _ => secondCaseWalk) (gone.filter fun b => secondCaseLive.contains (pt.fn, b))
  remaining _ _ _ := rfl
  displaced _ _ _ _ := rfl
  parts _ _ := rfl

theorem overlapCase_follows : ReaderFollows overlapCaseParams where
  release _ _ _ := rfl
  remaining _ _ _ := rfl
  displaced _ _ _ _ := rfl
  parts _ _ := rfl

end RowsAlong
end Kernel
