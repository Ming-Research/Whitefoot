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

/-- A whole mark starts vacant. Even an intervening write to its root
does not remove the member activation or require a read of that root. -/
example (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : MemberEntry.SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {dest : Place} {v : Owned} {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write dest (.owned v) next) s events)
    {i : Nat} {cell : Place} (mark : cs[i]? = some ⟨cell, .mark v, none⟩)
    (hit : child.reached dest = copyPlace (y,0) i) :
    (ms (j+1)).store.get? (child.reached dest) = none ∧
    ({ kind := .write, place := child.reached dest } : Access).defined s child.reach.writeHolding = true ∧
    s.takesAt (child.reached dest) v = true :=
  MemberEntry.firstMark L batch lookup top path mark hit

end Probe.MemberFirstRow

namespace Probe.MemberFirstRow
open Kernel

/-- A length read after replacing the whole window uses the new
descriptor, including at a cut after other disjoint writes. -/
example {r : StrandReach} {start next rest : Row SourcePt} {p : Place} {initial s t u : Store}
    {pre added events : List RowEvent} {a : Access} {w : Owned}
    (before : RowPrefix r start initial (.write p (.owned w) next) s pre)
    (edit : RowAdvance r (.write p (.owned w) next) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps ⟨a.place.root, a.place.path ++ [0]⟩ = false) :
    u.get? ⟨a.place.root, a.place.path ++ [0]⟩ = (w.at? [0]).map Held.owned :=
  MemberEntry.afterWrite before edit later lt [0] apart

end Probe.MemberFirstRow

namespace Probe.MemberFirstRow
open Kernel

variable {r : StrandReach} {start next rest : Row SourcePt} {p : Place} {initial s t u : Store}
  {pre added events : List RowEvent} {a : Access} {k : Held → Row SourcePt}

/-- A marked consumption records the old value even though the slot is empty. -/
example (before : RowPrefix r start initial (.consume p k true) s pre)
    (edit : RowAdvance r (.consume p k true) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false) :
    ∃ old, s.get? a.place = some old ∧ next = k old ∧ added = [.access a (some old)] ∧
      u.get? a.place = none :=
  MemberEntry.afterConsume before edit later lt apart

/-- A failed comparison still supplies the old argument and records a claim. -/
example (before : RowPrefix r start initial (.claim p (fun _ => none) k) s pre)
    (edit : RowAdvance r (.claim p (fun _ => none) k) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false) :
    ∃ old, s.get? a.place = some old ∧ next = k old ∧ added = [.access a none] ∧
      u.get? a.place = some old :=
  MemberEntry.afterClaim before edit later lt apart

example (v : Held) (before : RowPrefix r start initial (.claim p (fun _ => some v) k) s pre)
    (edit : RowAdvance r (.claim p (fun _ => some v) k) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false) :
    ∃ old, s.get? a.place = some old ∧ next = k old ∧ added = [.access a (some v)] ∧
      u.get? a.place = some v :=
  MemberEntry.afterClaim before edit later lt apart

end Probe.MemberFirstRow
