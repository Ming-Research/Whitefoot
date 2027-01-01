module

public import Whitefoot.ReadBodies.Body
public import Whitefoot.SourceSites

/-!
# The nodes that launch overlap sites (PAR-1 to PAR-3, WAIT-2)

A code with sites (`SiteCode`) launches the members of a run where the source
reaches its first statement, and those of a counted loop after its header. The
launch is a node of its own, with no events and one edge, to the node its first
member starts at: every edge that led there leads to the launch. The step that
reads the reference variables a run's members name, before their launch, has a
node as well. Its events read the bindings in preparation order. The node of each
member judges uses through the references.

A member leaves the scopes its site stands in to the strand that launched it
(`MemberAt.control`). So where the last statement of a run ends such a scope,
the end of it is moved from the statement's nodes to a node after them.

`SiteCode.nodeOf` gives the node of every point the code's rows are at.
`SiteCode.inMember` and `SiteCode.memberEnd` give the function of a point that
members execute at and of one where a member ends, which is at no node. No edge
of a body leads from a launch past its members: that one is chapter 9's.
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- The numbers, among a statement's points, of the two nodes before a run it
is the first of: the read of outer reference variables, and the launch. Only a
return has points of these phases, and no return is a member. -/
def runReadPoint : Nat := 16
def runLaunchPoint : Nat := 17

/-- Change where the edges go. -/
def redirect (to : BodyPt → BodyPt) (ds : Drafts Ty) : Drafts Ty :=
  ds.map fun (p, xs) => (p, xs.map fun d => { d with next := d.next.map fun
    | .point q ph passed => .point (to (q, ph)).1 (to (q, ph)).2 passed
    | .part i => .part i })

/-- Put the launch of a run before its first statement. -/
def launchRun (f : SourceFn) (s : SourceSite) (ds : Drafts Ty) : Drafts Ty :=
  let first : BodyPt := (s.first, 0)
  let reads := !(usedRefs f s.positions).isEmpty
  let start : BodyPt := (s.first, if reads then runReadPoint else runLaunchPoint)
  let launch : Drafts Ty := [((s.first, runLaunchPoint), [{ next := [.point s.first 0] }])]
  let prepare : Draft Ty := {
    evs := (usedRefs f s.positions).map Ev.prepareRef
    next := [.point s.first runLaunchPoint] }
  let new := if reads then (start, [prepare]) :: launch else launch
  (redirect (fun p => if p == first then start else p) ds).flatMap fun x => if x.1 == first then new ++ [x] else [x]

/-- Move the end of the scopes a run stands in from the nodes of its last
statement to one after them. A call that the starter's own activation reads
ends nothing itself (`stmtContinuation`). -/
def leaveRun (prm : RowParams) (src : Source) (f : SourceFn) (s : SourceSite) (ds : Drafts Ty) : Drafts Ty :=
  match s.positions.getLast?.bind fun p => (posInfo f p).map (p, ·) with
  | none => ds
  | some (p, pi) =>
    if callStatement prm src pi.stmt then ds else
    let outer := fun (xs : List String) => xs.any pi.here.contains
    let ended := fun (d : Draft Ty) => if d.next.all fun
        | .point q _ _ => p.isPrefixOf q
        | .part _ => true
      then [] else d.evs.flatMap fun
        | .scopeExit scopes => scopes.filter outer
        | _ => []
    let inside := fun (x : BodyPt × List (Draft Ty)) => p.isPrefixOf x.1.1
    match (ds.filter inside).flatMap (·.2) |>.find? fun d => !(ended d).isEmpty with
    | none => ds
    | some d =>
      let leave : BodyPt × List (Draft Ty) := ((p, runLeavePhase), [{ evs := [.scopeExit (ended d)], next := d.next }])
      let ds := ds.map fun x => if !inside x then x else
        (x.1, x.2.map fun d => if (ended d).isEmpty then d else
          { d with
            next := [.point p runLeavePhase]
            evs := d.evs.map fun
              | .scopeExit scopes => .scopeExit (scopes.filter (!outer ·))
              | e => e })
      let last := ((ds.zipIdx.filter fun x => inside x.1).getLast?.map (·.2 + 1)).getD ds.length
      ds.take last ++ leave :: ds.drop last

/-- An edge that goes on where another point's edge goes, and passes what both
pass. -/
def Next.through (passed : List Passed) : Next → Next
  | .point q ph more => .point q ph (passed ++ more)
  | .part i => .part i

/-- Where the header's edge into its loop goes, and the points without the one
that enters a block that runs no statement. A member with nothing to execute
ends where it starts, so that point of the loop's own rows is no member's. -/
def intoLoop (entry : BodyPt) (ds : Drafts Ty) : Next → Next × Drafts Ty
  | .part i => (.part i, ds)
  | .point q ph passed =>
    match ds.lookup entry with
    | some [d] => match d.next with
      | [e] => if (q, ph) == entry && d.evs.isEmpty then (e.through passed, ds.filter fun x => x.1 != entry)
          else (.point q ph passed, ds)
      | _ => (.point q ph passed, ds)
    | _ => (.point q ph passed, ds)

/-- Whether an edge goes to a point. -/
def Next.goesTo (p : BodyPt) : Next → Bool
  | .point q ph _ => (q, ph) == p
  | .part _ => false

/-- Put the launch of a counted loop between its header and its body, or its
update where the body runs no statement. The update binds the loop's binder to
a value computed from the upper endpoint, without reading the old one, and
returns to the header. Its node leaves the value open: after all iterations the
starter's row copies the endpoint itself (`loopEndRow`), and a run of the
iterations in order passes the next iteration's value there. -/
def launchLoop (s : SourceSite) (ds : Drafts Ty) : Except (BodyPt × Unread) (Drafts Ty) :=
  let header : BodyPt := (s.first, 2)
  let exit : BodyPt := (s.first, leavePhase 1)
  match ds.lookup header with
  | none => .ok ds
  | some hs =>
    match (hs.flatMap (·.next)).filter fun e => !e.goesTo exit with
    | [e] =>
      let (e, ds) := intoLoop (s.first, leavePhase 0) ds e
      let start : Next := .point s.first loopLaunchPhase
      let led := fun (d : Draft Ty) => { d with next := d.next.map fun e => if e.goesTo exit then e else start }
      let launch : BodyPt × List (Draft Ty) := ((s.first, loopLaunchPhase), [{ next := [e] }])
      let update := fun (d : Draft Ty) => { d with evs := d.evs.map fun
        | .assign ⟨.binding binder, []⟩ (.op t _) =>
          .init binder (.op t [.use (wholeOf (hiddenName "upper" s.first)) .bare])
        | ev => ev }
      .ok (ds.flatMap fun x =>
        if x.1 == header then [(header, x.2.map led), launch]
        else if x.1 == (s.first, 3) then [(x.1, x.2.map update)]
        else [x])
    | _ => .error (header, .form "a counted loop whose header does not choose between its body and its exit")

/-- Put the launches of the sites of a function among its nodes. A site whose
statement no execution reaches has none. -/
def placeLaunches (prm : RowParams) (src : Source) (sites : List SourceSite) : Placing Ty := fun f ds =>
  (sites.filter (·.fn == f.name)).foldlM (init := ds) fun ds s =>
    match s.form with
    | .run => if ds.any (·.1 == (s.first, 0)) then .ok (launchRun f s (leaveRun prm src f s ds)) else .ok ds
    | _ => launchLoop s ds

/-- Whether the statement at a point is a member that is a call read in the
starter's activation: its return ends the member, which has no result to
release (`memberReturn`). -/
def callMember (sites : List SourceSite) (pt : SourcePt) : Bool :=
  sites.any fun s => s.fn == pt.fn && s.form == .run && s.outer.isEmpty && s.positions.contains pt.pos

/-- Read every function with the launches of a code's sites. -/
def readLaunched (inp : Inputs Ty) (sites : List SourceSite) : Except (List UnreadPoint) (ReadBodies Ty) :=
  let prm := { inp.prm with discarded := fun pt g => if callMember sites pt then none else inp.prm.discarded pt g }
  readBodies { inp with prm } (placeLaunches prm inp.src sites)

end Kernel.ReadBodies

namespace Kernel.SiteCode

open ReadBodies

variable {Ty : Type} (c : SiteCode)

/-- The function whose member ends at a point: at the return of a member that
is a call, and past the region of any other. -/
def memberEnd (pt : SourcePt) : Option String :=
  match pt.caller with
  | some (.call _) => if c.inRun pt.fn pt.pos && pt.returnsMember then some pt.fn else none
  | some (.member w) => if c.hasMember w && pt.phase == memberReturnPhase then some w.fn else none
  | _ => none

/-- Where the node of a point stands in its body, if it has one: the launch of
a site or the read before it, or the point itself. -/
def bodyPoint (pt : SourcePt) : Option BodyPt :=
  if (c.memberEnd pt).isSome then none else
    match c.siteAt pt with
    | none =>
      -- The starter resumes at the launch phase without the captured range.
      if pt.phase == loopLaunchPhase && c.isLoop pt.fn pt.pos then some (pt.pos, 3)
      else some (pt.pos, pt.phase)
    | some s => match s.form with
      | .run => (c.base.source.fn? pt.fn).map fun f => (pt.pos, if s.ready f pt then runLaunchPoint else runReadPoint)
      | _ => some (pt.pos, loopLaunchPhase)

/-- The phase represented by each ownership node. A placed loop has
the upper-bound assignment of resumption in place of the serial update. -/
def sourceAtNode (r : ReadBodies Ty) (fn j : Nat) : Option SourcePt := do
  let (name, some part) ← r.parts[fn]? | none
  guard (j < part.body.nodes.length)
  let ((pos, phase), _) ← part.points.reverse.find? (fun p => p.2 ≤ j)
  let phase := if (phase == runReadPoint || phase == runLaunchPoint) && c.inRun name pos then 0
    else if phase == loopLaunchPhase then 2
    else if phase == 3 && c.isLoop name pos then loopLaunchPhase
    else phase
  return { fn := name, pos, phase }

/-- The function and the node of a point, among the bodies read with the
launches of the code's sites. -/
def nodeOf (r : ReadBodies Ty) (pt : SourcePt) : Option (Nat × Nat) := do
  let n ← (c.bodyPoint pt).bind (r.nodeAt pt.fn)
  let back ← c.sourceAtNode r n.1 n.2
  guard (SPt.of back == SPt.of pt)
  return n

/-- The function a point is of when members execute at it: a member's own
points and the launches inside it, and never its end. -/
def inMember (r : ReadBodies Ty) (pt : SourcePt) : Option String :=
  let inside := match pt.caller with
    | some (.call _) => c.inRun pt.fn pt.pos
    | some (.member w) | some (.launch _ _ (some w)) => c.hasMember w
    | _ => false
  if inside && (c.nodeOf r pt).isSome then some pt.fn else none

/-- Where control is after the member a point is of, as the body has it: at
the next statement of its run, where the starter goes on after the last, or at
the update of its loop. A run that ends the body of a launched loop goes on at
that loop's update too. -/
def afterMember (pt : SourcePt) : Option SourcePt := do
  let region ← match pt.caller with
    | some (.call _) => some pt.pos
    | some (.member w) => some w.region
    | _ => none
  if region.getLast? == some 0 && c.isLoop pt.fn region.dropLast then
    return { fn := pt.fn, pos := region.dropLast, phase := loopLaunchPhase }
  let s ← c.sites.find? fun s => s.fn == pt.fn && s.form == .run && s.positions.contains region
  if s.positions.getLast? != some region then
    return { fn := pt.fn, pos := region.dropLast ++ [region.getLast?.getD 0 + 1], caller := pt.caller }
  let f ← c.base.source.fn? pt.fn
  let next := (stmtContinuation posInfo f region (← followingWith f.body region)).1
  let called := (posInfo f region).any fun pi => callStatement c.base.params c.base.source pi.stmt
  let phase := if next == (region, 1) && !called then runLeavePhase
    else if next.2 == 3 && c.isLoop pt.fn next.1 then loopLaunchPhase else next.2
  return { fn := pt.fn, pos := next.1, phase }

/-- The node after the statement of the member a point is of. The next member of
a run is at its own node, where no other site starts. -/
def afterNode (r : ReadBodies Ty) (pt : SourcePt) : Option (Nat × Nat) :=
  (c.afterMember pt).bind fun q => if q.caller.isSome then r.nodeAt q.fn (q.pos, q.phase) else c.nodeOf r q

/-- The node after the statement of a member that ends at a point, and none at
any other point. -/
def memberEndNode (r : ReadBodies Ty) (pt : SourcePt) : Option (Nat × Nat) :=
  (c.memberEnd pt).bind fun _ => c.afterNode r pt

end Kernel.SiteCode
