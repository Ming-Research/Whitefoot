import Fixtures.ElementCells
import Fixtures.MemberProbe.Programs
import Whitefoot.CellStatements
import Whitefoot.StatementCover

/-! # Actual joins and damaged stores that distinguish the two reduction failures -/
namespace Probe.JoinCopies
open Kernel Probe Probe.ElementCells Probe.Concurrency

def trial := histogram (arr [5,6]) [(0,1),(1,2)]
def fault (u : Machine Pt) (root : Root) : Option String :=
  match stepStrand trial takeAll { u with store := u.store.setRoot root none } [] with
  | .stop (.stuck why) => some why
  | _ => none

#guard (after trial [[],[],[0]]).any fun u =>
  waitingAtJoin u [[0],[1]] == some [1] && waitingAtJoin u [[0],[9]] == none && (u.strand? [9]).isNone

#guard (after trial [[],[],[0],[1]]).any fun u =>
  let root := (copyPlace ([0],0) 0).root
  waitingAtJoin u [[0],[1]] == none &&
  u.store.get? ⟨root,[1,0]⟩ == some (.owned (u8 0)) &&
  fault u root == some "a member's copy holds no value" &&
  fault u (v ([],0) "h").root == some "a reduced cell that holds no value" &&
  (stepBy trial takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [6,8]))

def inner := nested (fun h => [family h]) (fun h => [family h]) fun k => [k]
#guard (after inner [[],[],[0],[0,0],[0]]).any fun u =>
  u.store.get? ⟨(copyPlace ([0],0) 0).root,[0,0]⟩ == some (.owned (u8 1)) &&
  u.store.get? ⟨(copyPlace ([1],0) 0).root,[0,0]⟩ != some (.owned (u8 1)) &&
  u.store.get? (v ([],0) "h") == some (.owned (arr [5,6,7]))

def mark := marks [some (u8 5),some (u8 6)] (u8 7) [0,1]

/-- Observe the return and the following sibling step separately. The
sibling writes key 1, which the completed child left untouched. -/
def acrossSibling (c : Script) (written sibling : Owned) (untouched : Option Held) : Bool :=
  (after c [[],[],[0]]).any fun m =>
    let p := (copyPlace ([0],0) 0).root
    let q := (copyPlace ([1],0) 0).root
    waitingAtJoin m [[0],[1]] == some [1] &&
    (m.strand? [0]).any (·.completed) &&
    m.store.get? ⟨p,[0,0]⟩ == some (.owned written) &&
    m.store.get? ⟨p,[1,0]⟩ == untouched &&
    m.store.get? ⟨q,[1,0]⟩ == untouched &&
    (stepBy c takeAll m [1]).any fun n =>
      waitingAtJoin n [[0],[1]] == none &&
      (n.strand? [0]).any (·.completed) &&
      n.store.get? ⟨q,[1,0]⟩ == some (.owned sibling) &&
      n.store.get? ⟨p,[0,0]⟩ == m.store.get? ⟨p,[0,0]⟩ &&
      n.store.get? ⟨p,[1,0]⟩ == m.store.get? ⟨p,[1,0]⟩

#guard acrossSibling trial (u8 1) (u8 2) (some (.owned (u8 0)))
#guard acrossSibling mark (u8 7) (u8 7) none
#guard !acrossSibling mark (u8 7) (u8 7) (some (.owned (u8 0)))

#guard (after mark [[],[],[0],[1]]).any fun u =>
  (u.store.get? ⟨(copyPlace ([0],0) 0).root,[1,0]⟩).isNone &&
  (stepBy mark takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [7,7]))


def editsTrial : Option (Store × Place × Place) := do
  let u ← after trial [[],[],[0],[1]]
  let r := (copyPlace ([0],0) 0).root
  return (u.store, ⟨r,[0,0]⟩, ⟨r,[1,0]⟩)

def allOwned : Bool := Id.run do
  let some (s, p, q) := editsTrial | return false
  let some t := s.put p (some (.owned (u8 3))) | return false
  let some u := t.put p (some (.owned (u8 4))) | return false
  return u.get? p == some (.owned (u8 4)) && u.get? q == some (.owned (u8 0))

#guard allOwned
#guard editsTrial.any fun (s,p,_) => (s.put p none).any fun t => (t.get? p).isNone
#guard editsTrial.any fun (s,p,_) =>
  let root := copyPlace ([0],0) 0
  (s.put root (some (.ref p))).any fun t => t.get? root == some (.ref p) && (ownedOf (t.get? root)).isNone
#guard editsTrial.any fun (s,p,_) => ((s.dropActivation ([0],0)).get? p).isNone && (s.get? p).isSome

def both := siteCodeOf (MemberProbe.codeOf DerivedSites.nested)
def outerOnly : SiteCode := { both with sites := both.sites.filter (·.first == [1]) }
def innerHeader : SourcePt := { fn := "main", pos := [1,0,0], phase := 2 }

#guard outerOnly.sites != both.sites && outerOnly.sites.length == 1
#guard (outerOnly.launching? innerHeader).isNone && (both.launching? innerHeader).isSome

def scope (c : SiteCode) : Option Nat := do
  let s ← c.sites.find? (·.first == [1])
  let f ← c.base.source.fn? s.fn
  let m ← s.solo.head?
  return (c.tells (s.ctx c.base.params c.base.source f m) innerHeader).length

#guard (scope both).any fun n => (scope outerOnly).any fun k => k < n

end Probe.JoinCopies

namespace Probe.JoinCopies
open Kernel MemberProbe

/-- Count the writes to one physical copy and check the actor and
the original target before the parent starts its reduction. -/
def copyWrites (m : Machine SourcePt) (target : Place) (z : StrandId) (count : Nat) : Bool :=
  let q := copyPlace (z,0) 0
  let writes := m.trace.toList.filter fun e => match e.kind with
    | .access a => a.writes && a.place.root == q.root
    | _ => false
  m.standsFor q == target && writes.length == count && writes.all fun e =>
    e.strand == z && match e.kind with
      | .access a => a.place == q && a.kind == .write
      | _ => false

/-- Stop at a real, nonempty outer reduction before applying the join.
The two children each accumulate 0 + 1 + 2 into their own copy. -/
def atReduction (c : SiteCode) (count : Nat) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | n + 1, m => Id.run do
    let some parent := m.strand? [] | return false
    if let .joining ids cs _ := parent.mode then
      if waitingAtJoin m ids == none && !cs.isEmpty then
        let target := Place.binding ([],0) (binderName "s" [0])
        let some after := stepBy c taking.unordered m [] | return false
        return ids.length == 2 && cs.length == 1 &&
          m.store.get? target == some (MemberProbe.u64V 10) &&
          (ids.all fun z => (m.strand? z).any (·.completed) &&
            copyWrites m target z count &&
            m.store.get? (copyPlace (z,0) 0) == some (MemberProbe.u64V 3) &&
            m.members.any fun (y,k) => z == y && k.taken && k.origin == []) &&
          launchedAs c m taking ([1],1,.loop) &&
          (launchedAs c m taking ([1,0,0],1,.loop) == (c.launching? innerHeader).isSome) &&
          after.store.get? target == some (MemberProbe.u64V 16)
    let some next := (nextMachines c taking.unordered m).head? | return false
    return atReduction c count n next

#guard outerOnly.sites.all fun s => sitePermitted outerOnly.base.params outerOnly.base.source s
#guard atReduction outerOnly 3 fuel (Machine.start outerOnly)
#guard atReduction both 1 fuel (Machine.start both)

end Probe.JoinCopies
