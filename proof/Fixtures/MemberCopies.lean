import Fixtures.MemberProbe
import Whitefoot.CallProof.MemberFrozen
import Whitefoot.PremiseFormsProof

/-! # A call beside a mark in each iteration [PAR-1, PAR-4] -/

namespace MemberProbe.CopyCases

open Kernel DerivedSites

def mixed : Program :=
  { name := "an element passed to a call beside a nested mark"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {", array "a" 2,
      "  let s = 0_u64;"] ++ times 2 ["    put(s: &a[i], v: i);", "    set s = 7_u64;"] ++
      ["  return s;", "}"])
    watch := [("a", [0], cells [0, 1]), ("s", [1], u64V 7)]
    among := [([2], 1, .loop), ([2, 0, 0], 2, .run)] }

/-- Identify the statement from the actual member's launch and index.
An iteration containing a call is not itself a call member. -/
def callAt (c : SiteCode) (pt : SourcePt) (index : Nat) : Option Bool := do
  let site ← c.siteAt pt
  if site.form != .run then return false
  let f ← c.base.source.fn? site.fn
  let pos ← site.positions[index]?
  let info ← posInfo f pos
  return c.wholeCall site.fn info.stmt

def isCall (c : SiteCode) (m : Machine SourcePt) (k : MemberKey) : Option Bool := do
  let (_, pt) ← m.launches.find? (fun entry => entry.1 == (k.origin, k.site))
  callAt c pt k.index

theorem callAt_source {c : SiteCode} {g : Frame SourcePt} {xs i hi flag}
    (source : SourceMember c g xs i hi flag) : callAt c g.point i = some flag := by
  cases source with
  | iteration site here loop => simp [callAt, here, loop]
  | statement site here form f fn k pi info =>
    simp [callAt, here, form, fn, List.getElem?_eq_getElem k, info]

open Kernel.CallProof

/-- A positive check at this index selects the call step without
requiring any other member or earlier site to be a call. -/
theorem apply_call {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
    {view : LaunchReading SourcePt Q T} {ms p t n s x a}
    (step : CallStepAt prog c env r view ms p t n s x a)
    {j st g xs cells next y k} (L : MemberLaunch c env ms p j st g xs cells next y k)
    (checked : callAt c.code g.point k.index = some true)
    (early : j < t) (free : ¬ Race (ms j).trace) (below : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (reading : Reading prog c r env ms p t n s x a) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
  obtain ⟨flag, form⟩ := sourceMemberAt L.site L.index
  have yes := Option.some.inj ((callAt_source form).symm.trans checked)
  subst flag
  exact (step _ _ _ _ _ _ _ _ L early free below form fresh outer).2 reading

def writes (m : Machine SourcePt) (who : StrandId) (root : Root) : Bool :=
  m.trace.toList.any fun e => e.strand == who && match e.kind with
    | .access a => a.kind == .write && a.place.root == root
    | _ => false

/-- With both sites taken, the assignment writes its own copy and
the inner join writes its starter's copy. The call writes the array.
Only the outer join sends the mark to the original binding. -/
def checkLayers (c : SiteCode) (m : Machine SourcePt) : Bool :=
  let mark := Root.binding ([], 0) (binderName "s" [1])
  let arr := Root.binding ([], 0) (binderName "a" [0])
  -- The two declarations also launch from the root strand.
  let iterations := m.members.filter fun (_, k) =>
    k.origin.isEmpty && m.launches.any fun (key, pt) =>
      key == (k.origin, k.site) && (c.siteAt pt).any fun site =>
        site.form == .loop && site.first == [2]
  iterations.length == 2 && writes m [] mark && iterations.all fun (y, k) =>
    let children := m.members.filter fun (_, l) => l.origin == y
    let copy := (copyPlace (y, 0) 0).root
    isCall c m k == some false && k.taken && writes m y copy && !writes m y mark &&
      children.length == 2 && children.any (fun (_, l) => l.index == 0) &&
      children.any (fun (_, l) => l.index == 1) && children.all fun (z, l) =>
        let call := l.index == 0
        let target := if call then arr else (copyPlace (z, 0) 0).root
        l.taken && isCall c m l == some call && writes m z target &&
          !writes m z copy && !writes m z mark && ownRootB z target == !call &&
          ownRootB y target == !call

#eval show IO Unit from do
  let errors := wrong mixed
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c := mixed.code
  let start := Machine.start c
  for pick in picks do
    let some (_, _, m) := along c taking.unordered pick (fun _ => true) [] fuel true [] start
      | throw <| IO.userError "nested call ran out of steps"
    unless checkLayers c m do
      let events := m.trace.toList.filterMap fun e => match e.kind with
        | .access a => if a.writes then some (e.strand, a.place.root) else none
        | _ => none
      throw <| IO.userError s!"unexpected nested writes {reprStr events}"

/-- The assignment runs first in the last-strand schedule. It writes
a different binding from the one passed to put. -/
def afterLoop : Program :=
  { name := "a call after a taken loop beside an earlier assignment"
    source := programOf (putFn ++ ["fn main() -> result: u64 pure {",
      "  let s = 10_u64;", "  let dst = 0_u64;", "  let y = 0_u64;"] ++
      times 4 ["    set s = s +wrap i;"] ++
      ["  put(s: &dst, v: s);", "  set y = s;", "  return dst;", "}"])
    watch := [("s", [0], u64V 16), ("dst", [1], u64V 16), ("y", [2], u64V 16)]
    among := [([3], 1, .loop), ([4], 2, .run)] }

def earlierAssignment (c : SiteCode) (m : Machine SourcePt) : Bool := Id.run do
  let some (key, pt) := m.launches.find? (fun (_, pt) => pt.pos == [4]) | return false
  let group := m.members.filter fun (_, k) => (k.origin, k.site) == key
  let some (caller, ck) := group.find? (fun (_, k) => k.index == 0) | return false
  let some (writer, wk) := group.find? (fun (_, k) => k.index == 1) | return false
  let sites : SitesOf SitePlace := { view := viewsAt c c.launchView m, place := sitePlace? }
  let hits := m.trace.toList.filterMap fun e => match e.kind with
    | .access a => if a.kind == .write && (e.strand == caller || e.strand == writer) &&
        (a.place.root == .binding ([], 0) (binderName "dst" [1]) ||
         a.place.root == .binding ([], 0) (binderName "y" [2])) then some (e.strand, a) else none
    | _ => none
  let [(z, first), (w, second)] := hits | return false
  return ck.taken && wk.taken && z == writer && w == caller &&
    callAt c pt ck.index == some true && callAt c pt wk.index == some false &&
    (c.launchView pt).permits c.judges && accessCoveredB sites m writer wk first &&
    accessCoveredB sites m caller ck second

#eval show IO Unit from do
  let errors := wrong afterLoop
  unless errors.isEmpty do throw <| IO.userError (reprStr errors)
  let c := afterLoop.code
  let some (_, _, m) := along c taking.unordered (fun _ k => k - 1) (fun _ => true)
      [] fuel true [] (Machine.start c) | throw <| IO.userError "loop then call ran out of steps"
  unless earlierAssignment c m do
    let sites : SitesOf SitePlace := { view := viewsAt c c.launchView m, place := sitePlace? }
    let calls := m.members.map fun (_, k) => isCall c m k
    let events := m.trace.toList.filterMap fun e => match e.kind with
      | .access a => if a.kind == .write then some (e.strand, a.place.root,
          m.members.any fun (z, k) => z == e.strand && accessCoveredB sites m z k a) else none
      | _ => none
    let permissions := m.launches.map fun (_, pt) => (pt.pos, (c.launchView pt).permits c.judges)
    throw <| IO.userError s!"expected assignment then call {reprStr (calls, permissions, events)}"

end MemberProbe.CopyCases
