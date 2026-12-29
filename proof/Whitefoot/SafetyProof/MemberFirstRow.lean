import Whitefoot.SafetyProof.SourceBirth
import Whitefoot.ConcurrencyProof.ReplayKeep
import Whitefoot.OwnProofs.RowSteps

namespace Kernel.MemberEntry
open CallProof

/-- Check the actual redirected roots, including consumes and claims. -/
theorem untouchedRoot {P : Type} {r : StrandReach} {start row : Row P}
    {initial s : Store} {events : List RowEvent}
    (path : RowPrefix r start initial row s events) {root : Root}
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) :
    s.root? root = initial.root? root := by
  induction path with
  | entry => rfl
  | @step row s acc a added next t _ move ih =>
    rw [RowEvent.accesses_append, move.one_access] at kept
    refine Eq.trans ?_ (ih fun b mem => kept b (List.mem_append_left _ mem))
    have off := kept a (List.mem_append_right _ (List.mem_singleton_self _))
    cases move with
    | read => rfl
    | consume ha _ _ put =>
      subst a
      exact ReplayKeep.put_root_other put (off rfl).symm
    | write ha _ put =>
      subst a
      exact ReplayKeep.put_root_other put (off rfl).symm
    | @claim _ _ _ _ _ _ value _ ha _ _ _ put =>
      subst a
      cases value with
      | none => cases Option.some.inj put; rfl
      | some v => exact ReplayKeep.put_root_other put (off rfl).symm

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- The child runs the indexed source point in its own activation. -/
theorem firstFrame (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y, 0) := by
  have found := (batch.batch.children k.index _ (List.getElem?_eq_getElem L.index)).2
  have idEq := L.id
  subst y
  rw [Option.some.inj (lookup.symm.trans found)] at top
  have frame := Option.some.inj top
  rw [← frame]
  exact ⟨rfl, rfl⟩

theorem firstBinding (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : MemberEntry.SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
    (x : String) (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true →
      a.place.root ≠ .binding (y, 0) x) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y, 0) ∧
    s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x) := by
  obtain ⟨point, act⟩ := firstFrame L batch lookup top
  refine ⟨point, act, (untouchedRoot path kept).trans ?_⟩
  have idEq := L.id
  subst y
  exact batch.batch.bindings k.index _ (List.getElem?_eq_getElem L.index) x

#print axioms firstBinding

end Kernel.MemberEntry
