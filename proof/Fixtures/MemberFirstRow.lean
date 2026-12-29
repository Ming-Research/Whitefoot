import Whitefoot.SafetyProof.MemberFirstRow

namespace Probe.MemberFirstRow
open Kernel Kernel.CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- At any cut, even after writes to other roots, the unmodified binding
comes from the indexed entry followed by that batch's copies. -/
example (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : MemberEntry.SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
    (x : String) (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true →
      a.place.root ≠ .binding (y, 0) x) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y, 0) ∧
    s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x) := by
  exact MemberEntry.firstBinding L batch lookup top path x kept

end Probe.MemberFirstRow

namespace Probe.MemberFirstRow
open Kernel

/-- A length read after replacing the whole window uses the new
descriptor, including at a cut after other disjoint writes. -/
example {r : StrandReach} {start row next rest : Row SourcePt} {initial s t u : Store}
    {pre added events : List RowEvent} {a : Access} {w : Owned}
    (before : RowPrefix r start initial row s pre)
    (edit : RowAdvance r row s a added next t)
    (put : s.put a.place (some (.owned w)) = some t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps ⟨a.place.root, a.place.path ++ [0]⟩ = false) :
    u.get? ⟨a.place.root, a.place.path ++ [0]⟩ = (w.at? [0]).map Held.owned :=
  MemberEntry.afterPut before edit put later lt [0] apart

end Probe.MemberFirstRow
