module

public import Whitefoot.ReadProgram.ParallelTransfers
public import Whitefoot.ReadProgram.Apart
public import Whitefoot.ReadProgram.ParallelAccess
public import Whitefoot.SafetyProof.MemberActions
public import Whitefoot.SafetyProof.MemberTable

/-! Chapter 12 on the expanded program. The sites are chosen before the
ownership nodes are numbered. The bodies then supply the release parameters
of the very code whose launches and nodes are read here. -/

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

theorem derivedCode {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = []) :
    r.code = siteCodeOf r.code.base := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g p) (outerOf (builtOf g p))
      (programSites (builtOf g p) (outerOf (builtOf g p))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    change calls.points.code = siteCodeOf calls.points.code.base
    have same : calls.points.code.sites = sitesOf calls.points.code.base.params calls.points.code.base.source := by
      apply Classical.byContradiction
      intro bad
      simp [bad] at complete
    exact congrArg (SiteCode.mk calls.points.code.base) same

end Kernel.ReadProgram

namespace Kernel.MemberEntry

theorem Indexed.recognized {c : SiteCode} {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn}
    {m : SoloMember} (h : Indexed c pt s k f m) {w : MemberAt}
    (fn : w.fn = s.fn) (region : w.region = m.region) : c.hasMember w = true := by
  have mem : s ∈ c.sites := List.mem_of_find?_eq_some h.here
  have path := List.mem_of_getElem? h.path
  cases form : s.form with
  | run =>
    simp only [SourceSite.solo, form, List.mem_map] at path
    obtain ⟨p,hp,rfl⟩ := path
    apply Bool.or_eq_true_iff.mpr
    exact .inl (List.any_eq_true.mpr ⟨s,mem,by simp [form,fn,region,SoloMember.region,hp]⟩)
  | loop | certified =>
    simp only [SourceSite.solo, form, List.mem_singleton] at path
    subst m
    have loop : c.isLoop s.fn s.first = true := List.any_eq_true.mpr ⟨s,mem,by simp [form]⟩
    simp [SiteCode.hasMember, fn, region, SoloMember.region, loop]

theorem memberPoint {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (member : c.hasMember w = true) (caller : pt.caller = some (.member w))
    (bodies : ReadBodies.ReadBodies Ty) :
    (c.memberEnd pt = some w.fn ↔ pt.phase = memberReturnPhase) ∧
    (c.inMember bodies pt = some pt.fn ↔ (c.nodeOf bodies pt).isSome = true) := by
  cases node : c.nodeOf bodies pt <;> simp [SiteCode.memberEnd, SiteCode.inMember, caller, member, node]

theorem callPoint {c : SiteCode} {pt : SourcePt} {act : ActId}
    (member : c.inRun pt.fn pt.pos = true) (caller : pt.caller = some (.call act))
    (bodies : ReadBodies.ReadBodies Ty) :
    (c.memberEnd pt = some pt.fn ↔ pt.returnsMember = true) ∧
    (c.inMember bodies pt = some pt.fn ↔ (c.nodeOf bodies pt).isSome = true) := by
  cases node : c.nodeOf bodies pt <;> simp [SiteCode.memberEnd, SiteCode.inMember, caller, member, node]

theorem nestedPoint {c : SiteCode} {pt : SourcePt} {w : MemberAt} {bounds refs}
    (member : c.hasMember w = true) (caller : pt.caller = some (.launch bounds refs (some w)))
    (bodies : ReadBodies.ReadBodies Ty) :
    c.memberEnd pt = none ∧
    (c.inMember bodies pt = some pt.fn ↔ (c.nodeOf bodies pt).isSome = true) := by
  cases node : c.nodeOf bodies pt <;> simp [SiteCode.memberEnd, SiteCode.inMember, caller, member, node]

end Kernel.MemberEntry

namespace Kernel.ReadProgram

private theorem pointsAt {b : Built} {o : Outer} {sites : List SourceSite} {ps : Points}
    (read : readPointsChecked b o sites = .ok ps) :
    ps.code.base.source = b.source ∧ ps.code.sites = sites ∧
      ps.code.base.params.boundaries = BoundaryGraph.read b o := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp _
    generalize h : Except.mapError _ _ = result at read
    cases result <;> cases read
    exact ⟨rfl, rfl, rfl⟩
  · cases read

theorem callsAtGraph {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) :
    calls.points.code.base.source = b.source ∧ calls.points.code.sites = sites ∧
      calls.points.code.base.params.boundaries = BoundaryGraph.read b o := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact pointsAt ps

theorem callsAtSites {b : Built} {o : Outer} {sites : List SourceSite} {calls : CallReading}
    (read : readCallsChecked b o sites = .ok calls) :
    calls.points.code.base.source = b.source ∧ calls.points.code.sites = sites := by
  obtain ⟨src,sites,_⟩ := callsAtGraph read
  exact ⟨src,sites⟩

theorem parallelGraph {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = []) :
    ∃ graph, BoundaryGraph.read r.built r.outer = some graph ∧
      r.code.base.params.boundaries = some graph ∧
      r.judges.nodes = graph.edges.map Prod.fst ∧
      (∀ n, r.judges.next n = (graph.edges.lookup n).getD []) ∧
      ∀ i, r.judges.oneWord i = graph.words[i]?.getD true := by
  suffices r.code.base.params.boundaries = BoundaryGraph.read r.built r.outer ∧
      r.code.base.params.boundaries.isSome = true by
    obtain ⟨graph,h⟩ := Option.isSome_iff_exists.mp this.2
    refine ⟨graph, this.1.symm.trans h, h, ?_⟩
    unfold Parallel.judges judgesOf siteJudges
    simp [h]
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g p) (outerOf (builtOf g p))
      (programSites (builtOf g p) (outerOf (builtOf g p))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    refine ⟨(callsAtGraph result).2.2, ?_⟩
    change calls.points.code.base.params.boundaries.isSome = true
    cases h : calls.points.code.base.params.boundaries with
    | some graph => rfl
    | none => simp [h] at complete

theorem parallelSource {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) :
    r.built = builtOf g p ∧ r.outer = outerOf r.built ∧ r.code.base.source = (builtOf g p).source ∧
    r.code.sites = programSites r.built r.outer ∧
    r.loops = certificates g p r.code.base.params ∧
    (r.unread = [] → unreadData g p = [] ∧ r.loops.unread = [] ∧ unreadMembers r.built r.outer r.calls = []) := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g p) (outerOf (builtOf g p))
      (programSites (builtOf g p) (outerOf (builtOf g p))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    obtain ⟨src, sites⟩ := callsAtSites result
    refine ⟨rfl, rfl, src, sites, rfl, ?_⟩
    intro ok
    obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp ok
    obtain ⟨before,certs⟩ := List.append_eq_nil_iff.mp left
    exact ⟨before, certs, (List.append_eq_nil_iff.mp right).2⟩

theorem parallelCertified {g : Given} {p : SourceProgram} {r : Parallel} {a : Apart}
    (read : readParallel g p = .ok r) (complete : r.unread = []) (mem : a ∈ allApart g p) :
    ∃ l v, a.read r.code.base.params (builtOf g p).source = some (l,v) ∧ v ∈ r.certified := by
  obtain ⟨_, _, _, _, loops, ok⟩ := parallelSource read
  have clear := (ok complete).2.1
  rw [loops] at clear
  obtain ⟨⟨l,v⟩, _, ok, inList⟩ := certifiedOnComplete clear mem
  exact ⟨l, v, ok, by unfold Parallel.certified; rw [loops]; exact inList⟩

theorem Parallel.judgment (r : Parallel) {pt : SourcePt} {s : SourceSite} {k : Nat}
    {f : SourceFn} {m : SoloMember} (h : MemberEntry.Indexed r.code pt s k f m)
    (permission : (r.views pt).permits r.judges = true) :
    let ctx := MemberEntry.context r.code s f m
    (SiteTypes.read r.code.base.source).ready f.name = true ∧
      ((SiteTypes.read r.code.base.source).signatures.isEmpty = true ∧ ctx.owesNothing = true ∨
        m.owesNothing r.code.base.params r.code.base.source f
          (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) = true) := by
  obtain ⟨_, lt, fits⟩ := h.fits
  have bar := SiteView.unbarred _ _ fits permission lt
  rw [h.member] at bar
  obtain ⟨_, entry⟩ := h.globalPair
  apply MemberEntry.listedProved entry
  rw [← r.obligations]
  simpa using (Bool.or_eq_false_iff.mp bar).2

open MemberEntry CallProof

/-- A permission at this launch suffices. The enclosing path comes from
the site and does not assert that every enclosing overlap was taken. -/
theorem atLaunch {given : Given} {source : SourceProgram} {r : Parallel}
    (read : readParallel given source = .ok r) (complete : r.unread = [])
    {c : Started SiteCode} (same : c.code = r.code)
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch c env ms p j st g es cs q y k)
    (permission : (r.views g.point).permits r.judges = true) :
    ∃ s f m, Indexed r.code g.point s k.index f m ∧
      r.accesses s k.index = memberAccesses r.calls (context r.code s f m) ∧
      (SiteTypes.read r.code.base.source).ready f.name = true ∧
      ((SiteTypes.read r.code.base.source).signatures.isEmpty = true ∧
        (context r.code s f m).owesNothing = true ∨
        m.owesNothing r.code.base.params r.code.base.source f
          (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) = true) := by
  obtain ⟨s, f, m, h, _⟩ := launchIndexed L (by rw [same]; exact derivedCode read complete)
  rw [same] at h
  exact ⟨s, f, m, h, r.accessesAt h, r.judgment h permission⟩

/-- No certificate verdict is available for an incomplete reading.
A successful result contains the actual PAR-3 answer for each loop. -/
def Parallel.answers (r : Parallel) : Option (List (Option PermissionRejection)) :=
  if r.unread.isEmpty then some (r.certified.map r.judges.certificate) else none

theorem noAnswer {g : Given} {p : SourceProgram} {r : Parallel} {a : Apart}
    (read : readParallel g p = .ok r) (mem : a ∈ allApart g p)
    (inv : hasInvariant a.loop.f = true) : r.answers = none := by
  unfold Parallel.answers
  split
  · rename_i clear
    obtain ⟨_, _, ok, _⟩ := parallelCertified read (List.isEmpty_iff.mp clear) mem
    rw [invariantUnread inv] at ok
    cases ok
  · rfl

#print axioms atLaunch
#print axioms noAnswer
end Kernel.ReadProgram

namespace Kernel.MemberEntry

theorem Indexed.runPoint {c : SiteCode} {pt : SourcePt} {s : SourceSite} {k : Nat}
    {f : SourceFn} {m : SoloMember} (h : Indexed c pt s k f m) (run : s.form = .run) :
    c.inRun s.fn m.region = true ∧
      (s.outer = [] → ReadBodies.callMember c.sites {fn := s.fn, pos := m.region} = true) := by
  have mem : s ∈ c.sites := List.mem_of_find?_eq_some h.here
  have path := List.mem_of_getElem? h.path
  simp only [SourceSite.solo, run, List.mem_map] at path
  obtain ⟨p,hp,rfl⟩ := path
  exact ⟨List.any_eq_true.mpr ⟨s,mem,by simp [run, SoloMember.region, hp]⟩,
    fun outer => List.any_eq_true.mpr ⟨s,mem,by simp [run, outer, SoloMember.region, hp]⟩⟩

end Kernel.MemberEntry

namespace Kernel.ReadProgram

/-- The program and the independent judgment have the same actions at
the same positions and phases. Compare the typed observations, without
identifying states or moving a proof from one state to another. -/
theorem indexedChecks {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    memberAccounted r.built r.outer r.calls s f m = true := by
  obtain ⟨_, _, _, _, _, clear⟩ := parallelSource read
  have no := (clear complete).2.2
  have mem : s ∈ r.code.sites := List.mem_of_find?_eq_some h.here
  have test : siteAccounted r.built r.outer r.calls s = true := by
    cases check : siteAccounted r.built r.outer r.calls s with
    | true => rfl
    | false =>
      have bad : ({site := ((r.built.callable? s.fn).map (·.site)).getD (programSite r.built.parts.raw),
                    form := .node s!"parallel accesses or transfers at {s.first}"} : ReadRecords.Unread) ∈
          unreadMembers r.built r.outer r.calls := List.mem_filterMap.mpr ⟨s, mem, by simp [check]⟩
      simp [no] at bad
  have all : s.solo.all (memberAccounted r.built r.outer r.calls s f) = true := by
    unfold siteAccounted at test
    change (r.code.base.source.fn? s.fn).any _ = true at test
    rw [h.fn] at test
    exact test
  exact List.all_eq_true.mp all m (List.mem_of_getElem? h.path)

theorem indexedEntry {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    ∃ a z, r.params.entry f = some a ∧
      (siteStateParams r.code.base.source r.code.base.params).entry f = some z ∧
      (a.params : List (String × MT × Bool)).map (fun p => (p.1, encodedMT p.2.1, p.2.2)) = z.params ∧ a.fn = z.fn ∧
      (a.ctx.params : List (String × MT)).map (fun p => (p.1, encodedMT p.2)) = z.ctx.params := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (indexedChecks read complete h)).1).2
  change entriesMatch r.built r.outer r.code.base.params f = true at ok
  have src : r.code.base.source = r.built.source := by
    obtain ⟨b,_,s,_,_,_⟩ := parallelSource read
    rw [b,s]
  rw [src]
  unfold entriesMatch at ok
  dsimp only at ok
  split at ok
  · rename_i a z ha hz
    simp only [equalParams, equalContext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨a,z,ha,hz,ok.1.1,ok.1.2,ok.2⟩
  · contradiction

theorem indexedReading {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    accountsFor r.calls (MemberEntry.context r.code s f m) = true ∧
      memberTransfers encodedMT s.fn m (r.independent s m) =
        memberTransfers id s.fn m (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])) := by
  obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp (indexedChecks read complete h)
  exact ⟨(Bool.and_eq_true_iff.mp ok).1, of_decide_eq_true eq⟩

/-- Each numbered occurrence is represented separately in the member that
the judges read. The node number and argument ordinal remain in accesses. -/
theorem indexedAccesses {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (complete : r.unread = [])
    {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
    (h : MemberEntry.Indexed r.code pt s k f m) :
    ∃ accesses keys extra, r.accesses s k = some accesses ∧
      accesses.mapM (nodeKey r.calls f.name) = some keys ∧
      (keys ++ extra).Perm (((r.views pt).member k).accesses.map viewKey) ∧ spare keys extra = true := by
  obtain ⟨xs, keys, extra, got, mapped, perm⟩ := accounted (indexedReading read complete h).1
  rw [r.accessesAt h, Parallel.views, h.member]
  exact ⟨xs, keys, extra, got, mapped, perm⟩

variable {g : Given} {source : SourceProgram} {r : Parallel}
  {pt : SourcePt} {s : SourceSite} {k : Nat} {f : SourceFn} {m : SoloMember}
  {p q : SPt}

theorem indexedCall (read : readParallel g source = .ok r) (complete : r.unread = [])
    (h : MemberEntry.Indexed r.code pt s k f m) (inside : m.holds s.fn p = true)
    {before after : List (Act r.input.chapterSetting)} {info : CallInfo r.input.chapterSetting}
    (row : (q, .continuation p before info after) ∈ (r.independent s m).table) :
    ∃ xs c ys, (q, Into.continuation p xs c ys) ∈
        (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])).table ∧
      xs.map (action id) = before.map (action encodedMT) ∧ arguments id c = arguments encodedMT info ∧
      ys.map (action id) = after.map (action encodedMT) := by
  have mem := recordedCall row inside encodedMT
  rw [(indexedReading read complete h).2] at mem
  exact transferCall mem

/-- Select an action by index on the same edge, including when the same
operation is repeated within the statement. -/
theorem indexedAction (read : readParallel g source = .ok r) (complete : r.unread = [])
    (h : MemberEntry.Indexed r.code pt s k f m) (inside : m.holds s.fn p = true)
    {i : Into r.input.chapterSetting SPt} {acts : List (Act r.input.chapterSetting)}
    (row : (q,i) ∈ (r.independent s m).table) (edge : (p,acts) ∈ i.edges)
    {n : Nat} {a : Act r.input.chapterSetting} (atIndex : acts[n]? = some a) :
    ∃ j xs b, (q,j) ∈ (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])).table ∧
      (p,xs) ∈ j.edges ∧ xs[n]? = some b ∧ action id b = action encodedMT a ∧
      xs.map (action id) = acts.map (action encodedMT) := by
  obtain ⟨_, mem⟩ := recordedAction row edge inside encodedMT
  rw [(indexedReading read complete h).2] at mem
  obtain ⟨j, xs, here, incoming, eq⟩ := transferAction mem
  have same := congrArg (fun l : List Action => l[n]?) eq
  simp only [List.getElem?_map, atIndex, Option.map_some] at same
  obtain ⟨b, hb, matchAt⟩ := Option.map_eq_some_iff.mp same
  exact ⟨j, xs, b, here, incoming, hb, matchAt, eq⟩

open MemberEntry

theorem Parallel.independentTransfer (r : Parallel) {s : SourceSite} {m : SoloMember}
    {i : Into r.input.chapterSetting SPt} (row : (q,i) ∈ r.symbolic.table)
    (keep : ∀ n ∈ s.outer ++ [m], retained s.fn q n) :
    HasTransfer (r.independent s m) q i := by
  suffices ∀ (path : List SoloMember) (c : SrcCode r.input.chapterSetting),
      HasTransfer c q i → (∀ n ∈ path, retained s.fn q n) →
      HasTransfer (path.foldl (fun acc n => n.code s.fn acc) c) q i from
    this _ _ ⟨i, row, rfl⟩ keep
  intro path
  induction path with
  | nil => exact fun _ h _ => h
  | cons n path ih =>
    intro c h all
    exact ih _ (h.code (all n List.mem_cons_self)) (fun x hx => all x (List.mem_cons_of_mem _ hx))

/-- Start at the program table, before any redirections. The incoming
actions of a retained target are found at the same index in soloCode. -/
theorem programAction (read : readParallel g source = .ok r) (complete : r.unread = [])
    (h : Indexed r.code pt s k f m) (inside : m.holds s.fn p = true)
    {i : Into r.input.chapterSetting SPt} {acts : List (Act r.input.chapterSetting)}
    (row : (q,i) ∈ r.symbolic.table) (edge : (p,acts) ∈ i.edges)
    (keep : ∀ n ∈ s.outer ++ [m], retained s.fn q n)
    {n : Nat} {a : Act r.input.chapterSetting} (pos : acts[n]? = some a) :
    ∃ j xs b, (q,j) ∈ (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])).table ∧
      (p,xs) ∈ j.edges ∧ xs[n]? = some b ∧ action id b = action encodedMT a ∧
      xs.map (action id) = acts.map (action encodedMT) := by
  obtain ⟨j, mem, shape⟩ := r.independentTransfer row keep
  have edges (u : Into r.input.chapterSetting SPt) : (actionShape u).edges = u.edges := by cases u <;> rfl
  rw [← edges i, ← shape, edges] at edge
  exact indexedAction read complete h inside mem edge pos

/-- A continuation is tagged, so the run-entry rewrite cannot replace
it. Recover both ordered action lists and the actual call arguments. -/
theorem programCall (read : readParallel g source = .ok r) (complete : r.unread = [])
    (h : Indexed r.code pt s k f m) {e : SymEdge r.input.chapterSetting}
    (inside : m.holds s.fn (SPt.of e.src) = true)
    {before after : List (Act r.input.chapterSetting)} {info : CallInfo r.input.chapterSetting}
    (row : (e.callPoint, .continuation (SPt.of e.src) before info after) ∈ r.symbolic.table) :
    ∃ xs c ys, (e.callPoint, Into.continuation (SPt.of e.src) xs c ys) ∈
        (soloCode r.code.base.params r.code.base.source f (s.outer ++ [m])).table ∧
      xs.map (action id) = before.map (action encodedMT) ∧ arguments id c = arguments encodedMT info ∧
      ys.map (action id) = after.map (action encodedMT) := by
  obtain ⟨j, mem, shape⟩ := r.independentTransfer (s := s) (m := m) row (fun n _ => callRetained e s.fn n)
  cases j <;> cases shape
  exact indexedCall read complete h inside mem

#print axioms programCall
#print axioms programAction
end Kernel.ReadProgram

namespace Kernel.ReadProgram

theorem memberBoundaries {ctx : MemberCtx} {g : BoundaryGraph} {xs : List BNode}
    (graph : ctx.prm.boundaries = some g) (calls : g.calls ctx.boundaryNames = some xs) :
    ctx.view.calls = xs := by
  change ctx.boundaries = xs
  unfold MemberCtx.boundaries
  rw [graph]
  unfold BoundaryGraph.calls at calls
  generalize ctx.boundaryNames = names at *
  induction names generalizing xs with
  | nil => cases calls; rfl
  | cons name names ih =>
    rw [List.mapM_cons] at calls
    cases h : g.names.findIdx? (· == name) with
    | none => simp [h] at calls
    | some i =>
      simp only [h, Option.map_some, bind, Option.bind] at calls
      split at calls
      · cases calls
      · rename_i tail found
        cases calls
        simp only [List.map_cons, h, ih found]

theorem indexedBoundaries {r : Parallel} {pt : SourcePt} {s : SourceSite}
    {k : Nat} {f : SourceFn} {m : SoloMember} {g : BoundaryGraph} {xs : List BNode}
    (h : MemberEntry.Indexed r.code pt s k f m)
    (graph : r.code.base.params.boundaries = some g)
    (calls : g.calls (MemberEntry.context r.code s f m).boundaryNames = some xs) :
    ((r.views pt).member k).calls = xs := by
  rw [Parallel.views, h.member]
  exact memberBoundaries graph calls

end Kernel.ReadProgram
