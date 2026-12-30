import Whitefoot.SuppliedConditions
import Whitefoot.SafetyProof.SourceFirst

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

theorem noInput {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId} {ty : SourceTyping}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {dest next t events}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.input dest next)) t events) : False :=
  edge.noInput checks tells lookup frames path

theorem hostBindings {σ : StateSetting} {ty : σ.Ty} {targets : List (Place × σ.Ty)}
    {t : Store} (live : (y, 0) ∈ t.acts) (result : String)
    (slots : ∀ pair ∈ targets, ∃ name, child.reached pair.1 = Place.binding (y, 0) name) :
    HostSlots σ child (Place.binding (y, 0) result) ty targets t :=
  HostSlots.bindings live result slots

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

namespace Probe.FirstLaunch
open Kernel Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
  {child : Strand SourcePt} {f : Frame SourcePt}

theorem hostAtBirth (base : R.TrustedBase permits src env start)
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps q t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    {sig ty written targets} (declared : R.declaration src fn = some (sig, ty, written))
    (selected : hostTargets? (R.setting src) (R.hostArguments src f.point f.act t)
      (((R.setting src).rowWrites sig.fn).map Prod.fst) = some targets)
    (places : targets.map Prod.fst = ps)
    (slots : HostSlots (R.setting src) child (child.reached dest) ty targets t) :
    ControlReady env (b.afterRow child.id t events) (tick child) f (.host fn args false dest ps q) :=
  edge.hostAt base lookup frames path declared selected places slots

/-- The reader may reconstruct different argument values after a move.
Its selected write targets must agree with the actual call. -/
theorem hostFromCall
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps q t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    {caller offset target writes ends}
    (found : (R.params src).target caller offset = some target)
    (kind : target.kind = .host fn writes ends)
    {sig ty written d params targets}
    (declared : R.declaration src target.name = some (sig, ty, written))
    (state : (R.stateParams src).declared target.name = some d)
    (passed : HostPassed (R.setting src) sig args ps params targets)
    (slots : HostSlots (R.setting src) child (child.reached dest) ty targets t) :
    CutOperands R src child f t (.finish (.host fn args false dest ps q)) := by
  apply edge.hostOperands lookup frames path decls agree found kind
  intro sig' ty' written' d' actual actualState _
  cases Option.some.inj (declared.symm.trans actual)
  cases Option.some.inj (state.symm.trans actualState)
  exact ⟨params, targets, passed, slots⟩

#print axioms hostFromCall

end Probe.FirstLaunch

namespace Probe.FirstLaunch
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- The release input of sourceFirst uses the actual reader's parameter
table and type cells for both kinds of release. -/
theorem readerReleaseRoots {R : Reader} {src : SourceProgram}
    (bodies : ReadBodies.ReadBodies R.BodyTy)
    (release : (R.params src).release = releaseParam (R.cells src) bodies.edge)
    (remaining : (R.params src).remaining = fun pt act _ => bodies.remaining (R.cells src) pt act) :
    ReleaseRoots (R.code src).base.params :=
  bodyReleases (prm := R.params src) bodies (R.cells src) release remaining

#print axioms readerReleaseRoots

theorem sourceStep {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (roots : ReleaseRoots (R.code src).base.params)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved)
    (inputs : FirstInputs w src start received env m b y k) :
    ∃ n child f, b.strand? y = some child ∧ child.frames = [f] ∧
      stepBy (R.started src start received) env.solo b y = some n ∧
      ∀ i e a, b.trace.size ≤ i → n.trace[i]? = some e → e.kind = .access a →
        e.strand = y ∧ e.origin = y ∧ Occurrence (R.started src start received) env b n child f i a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, child, f, n, look, frames, _, _, done⟩ :=
    sourceFirst w accepted base names past birth roots checks tells formed members proved inputs
  exact ⟨n, child, f, look, frames, done.committed, done.occurrences⟩

end Probe.FirstLaunch

namespace Probe.FirstLaunch
open Kernel Kernel.CallProof Kernel.MemberEntry

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- With no enclosing member, creation needs no extra liveness input.
The starter may have inherited redirects. -/
theorem firstCreation {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {t : Store} {events : List RowEvent}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : SourcePt}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (formed : SitesFormed (R.code src))
    (outer : g.point.inside = none)
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.create kind walk value dest next)) t events) :
    CutOperands R src child f t (.finish (.create kind walk value dest next)) := by
  exact MemberEntry.sourceCut (R := R) (src := src) L batch formed lookup frames path
    (fun _ inside => by rw [outer] at inside; cases inside)

/-- With an enclosing member, only the homes of its visible names
are supplied here. The active starter's inherited copies are live. -/
theorem nestedShare {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {t : Store} {events : List RowEvent}
    {o : ObjId} {dest : Place} {next : SourcePt}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (formed : SitesFormed (R.code src))
    (outer : ∀ w, g.point.inside = some w → ∀ n, w.home g.act n ∈ (ms j).store.acts)
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.share o dest next)) t events) :
    CutOperands R src child f t (.finish (.share o dest next)) := by
  obtain ⟨_, _, _, ready⟩ := L.running
  exact MemberEntry.launchDestination L batch formed lookup frames path (objectTarget path) outer
    (MemberEntry.liveRedirects L.begins.begins.running.1 ready.lookup ready.active)

theorem creationAtFinish {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {t : Store} {events : List RowEvent}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place} {next : SourcePt}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.create kind walk value dest next)) t events)
    (x : String) (target : child.reached dest = Place.binding (y, 0) x) :
    CutOperands R src child f t (.finish (.create kind walk value dest next)) :=
  createBinding L batch path x target

end Probe.FirstLaunch

namespace Probe.FirstLaunch
open Kernel Kernel.MemberEntry

/-- Even an empty member must pass the check for work left in its frame. -/
theorem returnAtBirth {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {f : Frame SourcePt} {k : MemberKey}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f]) :
    (∀ v ∈ b.store.held f.act (child.redirect.map Prod.snd), v.releaseWork = false) ∧
    CutOperands R src child f b.store (.finish (.ret [])) :=
  ⟨edge.emptyReturn lookup frames, True.intro⟩

end Probe.FirstLaunch

namespace Probe.FirstLaunch
open Kernel Kernel.MemberEntry

variable {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {f : Frame SourcePt} {k : MemberKey}

theorem returnAfterCuts
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {t : Store} (left : ∀ v ∈ t.held f.act (child.redirect.map Prod.snd),
      v ∈ b.store.held f.act (child.redirect.map Prod.snd)) :
    (t.held f.act (child.redirect.map Prod.snd)).any Held.releaseWork = false :=
  edge.returnWork lookup frames (fun v h fresh => (fresh (left v h)).elim)

/-- Even after a handback, every value still held by this frame
was held at birth. No prior return by another member is required. -/
theorem returnedClean
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {vs : List Owned} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      b.store (.finish (.ret vs)) t events) :
    vs = [] ∧ (t.held f.act (child.redirect.map Prod.snd)).any Held.releaseWork = false := by
  obtain ⟨empty, kept⟩ := edge.returnHeld checks tells lookup frames path
  exact ⟨empty, returnAfterCuts edge lookup frames kept⟩

theorem releaseBindings
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child)
    {rel : List (Place × (Owned → List ObjId))}
    (roots : ∀ x ∈ rel, ∃ a name, x.1.root = .binding a name) :
    ∀ x ∈ rel, ({kind := .consume, place := child.reached x.1} : Access).admitted child.writes = true :=
  fun x h => edge.releaseBinding lookup (roots x h)

end Probe.FirstLaunch

namespace Probe.FirstLaunch
open Kernel Kernel.MemberEntry

/-- Recover the stored handle even when evaluating the operand first
consumed another place. No successful control step is assumed. -/
theorem shareOperand {code : Started SiteCode} {child : Strand SourcePt}
    {f : Frame SourcePt} {b : Machine SourcePt} {t : Store} {events : List RowEvent}
    {o : ObjId} {dest : Place} {next : SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.share o dest next)) t events) :
    ∃ place, b.store.get? place = some (.owned (.handle o)) :=
  MemberEntry.shareSource path

/-- Both allocation and sharing write a whole binding. A relocated
destination uses the home of the same name in the actual member. -/
theorem objectHome {code : Started SiteCode} {child : Strand SourcePt}
    {f : Frame SourcePt} {s t : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {dest : Place}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) s (.finish ctl) t events)
    (writes : (∃ o next, ctl = .share o dest next) ∨
      ∃ kind walk value next, ctl = .create kind walk value dest next) :
    ∃ x, dest = Place.binding f.act x ∨ ∃ w : MemberAt,
      f.point.caller = some (.member w) ∧ dest = Place.binding (w.home f.act x) x := by
  rcases writes with ⟨o, next, rfl⟩ | ⟨kind, walk, value, next, rfl⟩ <;>
    exact MemberEntry.objectTarget path

/-- A machine-level family can select a payload even for an empty
source path. This example makes no source acceptance claim. -/
example :
    let p := Place.binding ([], 0) "x"
    let family : CellPlaces := { toPlace := p, elements := some { steps := [] } }
    (p.redirectBy [(family, copyPlace ([0], 0) 0)]).path = [0, 0] := by
  rfl

theorem rootAfterRedirect {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {k : MemberKey}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (a : ActId) (x : String) :
    ∃ act name, (child.reached (Place.binding a x)).root = .binding act name :=
  edge.reachedBinding lookup ⟨a, x, rfl⟩

/-- Every layer of a source launch uses single cells, including
entries inherited from the starter. -/
theorem wholeAfterRedirect {R : Reader} {src : SourceProgram} {start : EntryStart}
    {received : start.Formed} {env : Env} {m u b : Machine SourcePt} {s y : StrandId}
    {child : Strand SourcePt} {k : MemberKey}
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (a : ActId) (x : String) :
    ∃ act name, child.reached (Place.binding a x) = Place.binding act name :=
  edge.wholeBinding lookup a x

/-- The body reader can release a field of a binding. Its path need
not be empty for the root to admit consumption. -/
theorem scopeFromBodies {Ty : Type} [DecidableEq Ty]
    (bodies : ReadBodies.ReadBodies Ty) (tc : TypeCells Ty)
    {code : Started SiteCode} {f : Frame SourcePt} {child : Strand SourcePt}
    {s t : Store} {events : List RowEvent} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : SourcePt}
    (release : code.code.base.params.release = releaseParam tc bodies.edge)
    (remaining : code.code.base.params.remaining = fun pt act _ => bodies.remaining tc pt act)
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) s
      (.finish (.scopeExit ends rel next)) t events) :
    ∀ x ∈ rel, ∃ a name, x.1.root = .binding a name :=
  MemberEntry.scopeRoots (MemberEntry.bodyReleases (prm := code.code.base.params)
    bodies tc release remaining) path

/-- A first return cannot carry a source function's results. If its
store changed, the row was handing back the member's references. -/
theorem firstReturn {code : Started SiteCode} {Q : Type} {J : Judges Q}
    {env : Env} {views : SourcePt → SiteView Q} {ty : SourceTyping}
    {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {child : Strand SourcePt} {f : Frame SourcePt}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {vs : List Owned} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.ret vs)) t events) :
    vs = [] ∧ (t = b.store ∨ ∃ w : MemberAt, f.point.caller = some (.member w) ∧
      Code.rowAt code f.point f.act = w.handBack f.act) :=
  edge.returnShape checks tells lookup frames path

end Probe.FirstLaunch
