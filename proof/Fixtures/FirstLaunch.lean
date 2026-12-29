import Whitefoot.SafetyProof.FirstControl

namespace Probe.FirstLaunch
open Kernel Kernel.CallProof Kernel.MemberEntry

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- This is the last installed value, even if two arguments share a name. -/
theorem readInstalled (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    {place : Place} {s : Store} {events : List RowEvent} {next : Held → Row SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read place next) s events)
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (same : s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x))
    {v : Held} (got : (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root?
      (.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v :=
  installedRead L batch path x whereAt same got

/-- A later cut can instead obtain its value from the last overlapping write. -/
theorem readChanged {s : Store} {place : Place} {next : Held → Row SourcePt}
    (x : String) (whereAt : child.reached place = Place.binding (y, 0) x)
    (active : (y, 0) ∈ s.acts) {v : Held}
    (got : s.get? (Place.binding (y, 0) x) = some v) :
    ReadyAt child.reach s (.read place next) ∧ s.get? (child.reached place) = some v :=
  bindingRead x whereAt active got

/-- Use the source checks and the chosen launch, without any facts
about executions of later member rows. -/
theorem noWaitingHost {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId} {ty : SourceTyping}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (formed : SitesFormed code.code) (members : ViewsHaveTheirMembers code.code J views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args waits dest ps q' t events}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.host fn args waits dest ps q')) t events) :
    waits = false :=
  edge.noWait checks tells formed members lookup frames path

theorem firstControl {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId}
    (edge : Edge code env J views m u b s y k)
    (formed : SitesFormed code.code)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {ctl : Control SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t events) :
    ctl.isTail = false ∧ ∀ next, ctl ≠ .atomicEnd next :=
  edge.firstControl formed lookup frames path

variable {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
  {m u b : Machine SourcePt} {s : StrandId}

theorem readDescendant (edge : Edge code env J views m u b s y k)
    {place : Place} {next : Held → Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.read place next) t events)
    {a : Access} {d : Path} {v h : Held}
    (dest : child.reached place = ⟨a.place.root, a.place.path ++ d⟩)
    (value : t.get? ⟨a.place.root, a.place.path ++ d⟩ = StorePut.descend (some v) d)
    (full : StorePut.descend (some v) d = some h)
    (allowed : ({kind := .read, place := child.reached place} : Access).admitted child.reach.holding = true) :
    ReadyAt child.reach t (.read place next) ∧ t.get? (child.reached place) = some h :=
  edge.readAt path (by rw [dest, value, full]) allowed

theorem shareCount (edge : Edge code env J views m u b s y k)
    {place : Place} {o : ObjId} (held : b.store.get? place = some (.owned (.handle o)))
    (t : Store) (events : List RowEvent) :
    ∃ ob, (b.afterRow y t events).obj? o = some ob ∧ ob.handles ≠ 0 :=
  edge.shareCount held t events

/-- The write of a whole mark needs no prior content in the copy. -/
theorem markWrite {dest : Place} {v : Owned} {next : Row SourcePt} {t : Store}
    (defined : ({kind := .write, place := child.reached dest} : Access).defined t child.writes = true)
    (fits : t.takesAt (child.reached dest) v = true) :
    ReadyAt child.reach t (.write dest (.owned v) next) :=
  ReadyAt.write defined fits

theorem consumeAt (edge : Edge code env J views m u b s y k)
    {place : Place} {next : Held → Row SourcePt} {mark : Bool} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.consume place next mark) t events)
    {h : Held} (value : t.get? (child.reached place) = some h)
    (allowed : ({kind := .consume, place := child.reached place, updateTarget := mark} : Access).admitted
      child.writes = true) :
    ReadyAt child.reach t (.consume place next mark) :=
  edge.consumeAt path value allowed

end Probe.FirstLaunch

#print axioms Kernel.MemberEntry.Edge.firstAt
#print axioms Kernel.MemberEntry.installedRead
#print axioms Kernel.MemberEntry.Edge.noWait
