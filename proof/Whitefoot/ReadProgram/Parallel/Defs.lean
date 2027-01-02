module

public import Whitefoot.ReadProgram.ParallelTransfers
public import Whitefoot.ReadProgram.Apart
public import Whitefoot.ReadProgram.ParallelAccess
public import Whitefoot.SafetyProof.MemberTable

/-! The reading of chapter 12 on the expanded program: `readParallel` chooses
the sites, reads the bodies and keeps what it could not read. `Parallel.lean`
proves what a complete reading gives. -/

@[expose] public section


namespace Kernel.ReadProgram

def programSites (b : Built) (o : Outer) : List SourceSite :=
  let prm := rowInputs b o (selectedOf b)
  if prm.boundaries.isSome then sitesOf prm b.source else []

theorem Points.readerSame (ps : Points) (R : Reader) (src : SourceProgram) :
    ∀ p i j, ps.code.nodeOf ps.bodies p = some (i,j) →
      ((ps.sourcePoint i j).bind fun pt => R.stateAt src (SPt.of pt)) = R.stateAt src (SPt.of p) :=
  fun _ _ _ node => ps.stateAt (statesOf (R.symbolic src) (R.derives src)) node

structure Parallel where
  built : Built
  outer : Outer
  calls : CallReading
  loops : Certificates
  unread : List ReadRecords.Unread

namespace Parallel

variable (r : Parallel)
def code := r.calls.points.code
def input := chapterInput r.built r.outer r.code.base.params
def params := stateParams r.built r.outer r.code.base.params r.input
def symbolic := srcCode r.code.base.params r.params r.built.source
def views := r.code.launchView
def certified := r.loops.entries.map Prod.snd
def judges := judgesOf r.code.base.params r.code.base.source (MemberEntry.table r.code)
  (r.loops.entries.map Prod.fst ++ r.code.sites.flatMap (·.loops r.code.base.source))

/-- Reachable points and terminal points use the same numbering as the calls. -/
def inMember := r.code.inMember r.calls.points.bodies
def memberEnd := r.code.memberEnd

/-- Enter the same path on the chapter code. This projection retains the
program's signatures, inventory, selected rows and measurement paths. -/
def independent (s : SourceSite) (m : SoloMember) :=
  (s.outer ++ [m]).foldl (fun c member => member.code s.fn c) r.symbolic

def accesses (s : SourceSite) (k : Nat) : Option (List (MemberAccess (Loc Ty))) := do
  let f ← r.code.base.source.fn? s.fn
  let m ← s.solo[MemberEntry.slot s k]?
  memberAccesses r.calls (MemberEntry.context r.code s f m)

theorem accessesAt {s : SourceSite} {k : Nat} {pt : SourcePt} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    r.accesses s k = memberAccesses r.calls (MemberEntry.context r.code s f m) := by
  simp [accesses, h.fn, h.path]

theorem obligations : r.judges.obligations = r.code.judges.obligations := rfl

theorem row (st : State r.input.chapterSetting) (name : String) (args : List String) :
    r.params.rowReading st name args =
      (readOccurrence MT.ownedTy? st name args).map fun occ =>
        .occurrence r.input.inv [] (withIntervals st args occ) := rfl

theorem measure (ty : MT) (a : Owned) (m : String) :
    r.input.chapterSetting.measurePath ty a m = r.input.measurePath ty m := rfl

theorem noNode {pt : SourcePt} {name : String} (ended : r.memberEnd pt = some name) :
    r.code.nodeOf r.calls.points.bodies pt = none ∧ r.inMember pt = none := by
  have none : r.code.bodyPoint pt = none := by
    change r.code.memberEnd pt = _ at ended
    simp [SiteCode.bodyPoint, ended]
  simp [inMember, SiteCode.inMember, SiteCode.nodeOf, none]

end Parallel

/-- The program's parameters are those of the assembled source, each type
taking its name there. -/
def equalParams (a z : List (String × MT × Bool)) := decide (a.map (fun p => (p.1, encodedMT p.2.1, p.2.2)) = z)
def equalContext (a z : List (String × MT)) := decide (a.map (fun p => (p.1, encodedMT p.2)) = z)

def entriesMatch (b : Built) (o : Outer) (prm : RowParams) (f : SourceFn) : Bool :=
  let sp := stateParams b o prm (chapterInput b o prm)
  match sp.entry f, (siteStateParams b.source prm).entry f with
  | some a, some z =>
    equalParams a.params z.params && a.fn == z.fn &&
      equalContext a.ctx.params z.ctx.params
  | _, _ => false

def memberAccounted (b : Built) (o : Outer) (calls : CallReading) :
    SourceSite → SourceFn → SoloMember → Bool :=
  let c := calls.points.code
  let prm := c.base.params
  let input := chapterInput b o prm
  let code := srcCode prm (stateParams b o prm input) b.source
  fun s f m =>
  let path := s.outer ++ [m]
  let alone := path.foldl (fun acc member => member.code s.fn acc) code
  let site := soloCode prm c.base.source f path
  (accountsFor calls (MemberEntry.context c s f m) && entriesMatch b o prm f) &&
    decide (memberTransfers encodedMT s.fn m alone = memberTransfers id s.fn m site)

def siteAccounted (b : Built) (o : Outer) (calls : CallReading) : SourceSite → Bool :=
  let check := memberAccounted b o calls
  fun s =>
  (calls.points.code.base.source.fn? s.fn).any fun f =>
    s.solo.all (check s f)

/-- Preserve a missing occurrence as a reader failure, without changing
the view or adding a second copy of an argument access to the judgment. -/
def unreadMembers (b : Built) (o : Outer) (calls : CallReading) : List ReadRecords.Unread :=
  let check := siteAccounted b o calls
  calls.points.code.sites.filterMap fun s =>
    if check s then none else
      some { site := ((b.callable? s.fn).map (·.site)).getD (programSite b.parts.raw)
             form := .node s!"parallel accesses or transfers at {s.first}" }

/-- `memberAccounted` over the source's code, given. -/
def memberAccountedIn (b : Built) (o : Outer) (calls : CallReading) (input : ChapterInput)
    (code : SrcCode input.chapterSetting) (s : SourceSite) (f : SourceFn) (m : SoloMember) : Bool :=
  let c := calls.points.code
  let prm := c.base.params
  let path := s.outer ++ [m]
  let alone := path.foldl (fun acc member => member.code s.fn acc) code
  let site := soloCode prm c.base.source f path
  (accountsFor calls (MemberEntry.context c s f m) && entriesMatch b o prm f) &&
    decide (memberTransfers encodedMT s.fn m alone = memberTransfers id s.fn m site)

/-- `unreadMembers` for compiled code, which reads the source's code once and
not again for each member. -/
def unreadMembersOnce (b : Built) (o : Outer) (calls : CallReading) : List ReadRecords.Unread :=
  let prm := calls.points.code.base.params
  let input := chapterInput b o prm
  let code := srcCode prm (stateParams b o prm input) b.source
  calls.points.code.sites.filterMap fun s =>
    if (calls.points.code.base.source.fn? s.fn).any (fun f => s.solo.all (memberAccountedIn b o calls input code s f)) then
      none
    else
      some { site := ((b.callable? s.fn).map (·.site)).getD (programSite b.parts.raw)
             form := .node s!"parallel accesses or transfers at {s.first}" }

@[csimp] theorem unreadMembers_eq_once : @unreadMembers = @unreadMembersOnce := rfl

/-- Body and signature failures, and calls without a declaration, keep their record diagnostics.
The unread list must be empty before taking a verdict. -/
def readParallel (g : Given) (p : SourceProgram) : Except (List ReadBodies.UnreadForm) Parallel := do
  let b := builtOf g p
  let o := outerOf b
  let sites := programSites b o
  let calls ← readCallsChecked b o sites
  let prm := calls.points.code.base.params
  let loops := certificates g p prm
  let changed := calls.points.code.sites != sitesOf prm calls.points.code.base.source
  let missing := (certifiedOf b.source).filterMap fun l =>
    if entriesMatch b o prm l.f then none else
      some ({ site := ((b.callable? l.f.name).map (·.site)).getD (programSite b.parts.raw)
              form := .node "parallel entry signature" } : ReadRecords.Unread)
  let extra := b.unlinked o ++ if changed || prm.boundaries.isNone then
      [({ site := programSite b.parts.raw, form := .node "parallel site numbering" } : ReadRecords.Unread)]
    else missing
  return ⟨b, o, calls, loops, unreadSource g p ++ b.unread o (selectedOf b) ++ loops.unread ++ (extra ++ unreadMembers b o calls)⟩

/-- No certificate verdict is available for an incomplete reading.
A successful result contains the actual PAR-3 answer for each loop. -/
def Parallel.answers (r : Parallel) : Option (List (Option PermissionRejection)) :=
  if r.unread.isEmpty then some (r.certified.map r.judges.certificate) else none

end Kernel.ReadProgram
