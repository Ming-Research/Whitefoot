module

public import Whitefoot.SuppliedConditions
public import Whitefoot.SafetyProof.FirstCopies
public import Whitefoot.SafetyProof.FirstDestination
public import Whitefoot.SafetyProof.FirstScope
public import Whitefoot.SafetyProof.FirstShare
public import Whitefoot.SafetyProof.FirstReturn
public import Whitefoot.SafetyProof.SourceValues

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

/-- Data at a completed cut. Host values and handle counts are obtained
from the original execution, and waiting and tail controls are excluded
by the source and the launch. -/
def ControlOperands (R : Reader) (src : SourceProgram)
    (child : Strand SourcePt) (f : Frame SourcePt) (t : Store) : Control SourcePt → Prop
  | .create _ _ _ dest _ | .share _ dest _ => ExternalLive t child dest
  | .host fn _ false dest ps _ =>
    ∃ sig ty written targets, R.declaration src fn = some (sig, ty, written) ∧
      hostTargets? (R.setting src) (R.hostArguments src f.point f.act t)
        (((R.setting src).rowWrites sig.fn).map Prod.fst) = some targets ∧
      targets.map Prod.fst = ps ∧ HostSlots (R.setting src) child (child.reached dest) ty targets t
  | _ => True

/-- Each cut concerns the next operand in its own store, including the
empty cut and the control after the final access. -/
def CutOperands (R : Reader) (src : SourceProgram)
    (child : Strand SourcePt) (f : Frame SourcePt) (t : Store) : Row SourcePt → Prop
  | .outside _ => False
  | .finish ctl => ControlOperands R src child f t ctl
  | .read p _ => (∃ h, t.get? (child.reached p) = some h) ∧
      ({kind := .read, place := child.reached p} : Access).admitted child.reach.holding = true
  | .consume p _ mark => (∃ h, t.get? (child.reached p) = some h) ∧
      ({kind := .consume, place := child.reached p, updateTarget := mark} : Access).admitted child.writes = true
  | .write p v _ => ({kind := .write, place := child.reached p} : Access).defined t child.writes = true ∧
      FitsWrite t (child.reached p) v
  | .claim p update _ =>
    ({kind := .write, place := child.reached p, claim := true} : Access).admitted child.writes = true ∧
    ∃ old, t.get? (child.reached p) = some old ∧
      ∀ v, update old = some v → FitsWrite t (child.reached p) v

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
  {child : Strand SourcePt} {f : Frame SourcePt}

/-- Use the declaration of the resolved call and compare its passed
references with the reader at the store left by this very prefix. -/
theorem Edge.hostOperands
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps q t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    {caller offset target writes ends}
    (found : (R.params src).target caller offset = some target)
    (kind : target.kind = .host fn writes ends)
    (passed : ∀ sig ty written d,
      R.declaration src target.name = some (sig, ty, written) →
      (R.stateParams src).declared target.name = some d →
      DeclarationAgrees R src target sig ty written d →
      ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
        HostSlots (R.setting src) child (child.reached dest) ty targets t) :
    CutOperands R src child f t (.finish (.host fn args false dest ps q)) := by
  obtain ⟨sig, ty, written, d, declared, state, agreement⟩ := decls caller offset target found
  obtain ⟨params, targets, actual, slots⟩ := passed sig ty written d declared state agreement
  have name := (agreement.host fn writes ends kind).1
  rw [← name] at declared
  have selected := (agree b y child f t events fn args false dest ps q sig ty written
    (edge.runningFrom lookup frames) ((CutRow.path_runs path).trans (by rw [execRow]))
    declared params targets actual).2
  exact ⟨sig, ty, written, targets, declared, selected, actual.2.2.2.2, slots⟩

theorem Edge.handleWrite
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) {pt : SourcePt} {act : ActId} {dest : Place}
    {t : Store} {o : ObjId}
    (home : ∃ x, dest = Place.binding act x ∨ ∃ w : MemberAt,
      pt.caller = some (.member w) ∧ dest = Place.binding (w.home act x) x)
    (live : ExternalLive t child dest) (own : (child.id, 0) ∈ t.acts) :
    Writable t child.writes (child.reached dest) (.owned (.handle o)) := by
  have whole : ∃ a x, child.reached dest = Place.binding a x := by
    rcases home with ⟨x, rfl | ⟨w, _, rfl⟩⟩
    · exact edge.wholeBinding lookup act x
    · exact edge.wholeBinding lookup (w.home act x) x
  obtain ⟨a, x, eq⟩ := whole
  have active : a ∈ t.acts := by
    by_cases here : a = (child.id, 0)
    · exact here.symm ▸ own
    · exact live a x eq here
  rw [eq]
  exact ⟨FirstAccess.binding_there active x, rfl, rfl⟩

theorem Edge.activeChild
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (lookup : b.strand? y = some child) {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      b.store row t events) : (child.id, 0) ∈ t.acts := by
  obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
  obtain ⟨_,_,_,_,_,_,_,L,batch⟩ := edge.indexed ms p j run last lt cut post
  rw [strand?_id lookup]
  rw [← cut, ← post] at batch
  rw [← post] at path
  exact activeAt L batch path

theorem Edge.frameInputs
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m u b s y k)
    (base : R.TrustedBase permits src env start)
    (roots : ReleaseRoots (R.code src).base.params)
    (checks : WaitPoints.Checks (R.code src) (R.typing src))
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    (cuts : ∀ row t events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      b.store row t events → CutOperands R src child f t row) :
    FrameInputs (R.started src start received) env b child f := by
  constructor
  · intro row t events path
    have h := cuts _ _ _ path
    cases row with
    | outside => exact False.elim h
    | finish => exact True.intro
    | read =>
      obtain ⟨⟨_, value⟩, allowed⟩ := h
      exact (edge.readAt path value allowed).1
    | consume =>
      obtain ⟨⟨_, value⟩, allowed⟩ := h
      exact edge.consumeAt path value allowed
    | write => exact ReadyAt.write h.1 h.2
    | claim =>
      obtain ⟨allowed, _, value, fit⟩ := h
      exact edge.claimAt path value allowed fit
  intro t events ctl path
  have h : ControlOperands R src child f t ctl := cuts _ _ _ path
  have wait := edge.noWait checks tells formed members lookup frames path
  obtain ⟨tail, ends⟩ := edge.firstControl formed lookup frames path
  cases ctl
  case ret vs =>
    obtain ⟨rfl, kept⟩ := edge.returnHeld checks tells lookup frames path
    have clean := edge.returnWork (t := t) lookup frames (fun v mem fresh => (fresh (kept v mem)).elim)
    obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
    obtain ⟨_,_,_,_,_,_,_,L,batch⟩ := edge.indexed ms p j run last lt cut post
    have found := (batch.batch.children k.index _ (List.getElem?_eq_getElem L.index)).2
    have key := L.id
    rw [cut] at key
    rw [key] at lookup
    have same := Option.some.inj (lookup.symm.trans found)
    rw [same] at frames
    have frame := (List.cons.inj frames).1
    refine ⟨by rw [← frame]; rfl, by rw [same]; rfl, ?_, rfl⟩
    rw [Machine.afterRow_store]
    exact clean
  case scopeExit =>
    exact fun x mem => edge.releaseBinding lookup (scopeRoots roots path x mem)
  case create =>
    simp only [ControlReady, Machine.afterRow_counts, Machine.afterRow_store]
    apply edge.handleWrite (pt := f.point) (act := f.act) lookup (objectTarget path)
    · intro a x eq other
      rw [FrameStep.setRoot_acts]
      exact h a x eq other
    · rw [FrameStep.setRoot_acts]
      exact edge.activeChild lookup path
  case share =>
    obtain ⟨_, stored⟩ := shareSource path
    have id := strand?_id lookup
    refine ⟨?_, ?_⟩
    · rw [id]
      exact edge.shareCount stored t events
    · rw [Machine.afterRow_store]
      exact edge.handleWrite (pt := f.point) (act := f.act) lookup (objectTarget path) h
        (edge.activeChild lookup path)
  case input => exact (edge.noInput checks tells lookup frames path).elim
  case host _ _ waits _ _ _ =>
    cases waits
    · obtain ⟨_, _, _, _, declared, selected, places, slots⟩ := h
      exact edge.hostAt base lookup frames path declared selected places slots
    · cases wait
  case atomicEnd next => exact (ends next rfl).elim
  case tail => cases tail
  all_goals first | exact True.intro | cases wait

/-- For object operations the only additional homes to check belong
to the enclosing member, before the starter launches this batch. -/
def SourceOperands (R : Reader) (src : SourceProgram) (before : Store) (g : Frame SourcePt)
    (child : Strand SourcePt) (f : Frame SourcePt) (t : Store) : Row SourcePt → Prop
  | .finish (.create ..) | .finish (.share ..) =>
    ∀ w, g.point.inside = some w → ∀ name, w.home g.act name ∈ before.acts
  | row => CutOperands R src child f t row

theorem sourceCut {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell} {q : SourcePt}
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (formed : SitesFormed (R.code src))
    (lookup : (ms (j+1)).strand? y = some child) (frames : child.frames = [f])
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row t events)
    (h : SourceOperands R src (ms j).store g child f t row) :
    CutOperands R src child f t row := by
  cases row <;> try exact h
  case finish ctl =>
    obtain ⟨_, _, _, ready⟩ := L.running
    have prior := liveRedirects L.begins.begins.running.1 ready.lookup ready.active
    cases ctl <;> try exact h
    all_goals exact launchDestination L batch formed lookup frames path (objectTarget path) h prior

/-- The upstream launch inputs and the remaining local evaluation
judgments are indexed by the very same run, entry and batch. -/
def FirstInputs (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed)
    (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ ms p j, ∀ run : RunTo (R.started src start received) env ms p,
    ms p = m → ms (j+1) = b → ∀ st g es cs q,
    ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
    SourceBatch (R.started src start received) (ms j) b st g es cs q →
    Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y →
    LaunchInputs w src start received run L ∧
    (Edge (R.started src start received) env (R.judges src) (R.views src) m (ms j) b st.id y k →
      BirthValues w src start received run L →
      (R.judges src).obligations
        ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved →
      ∀ child f, b.strand? y = some child → child.frames = [f] →
      ∀ row t events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
        b.store row t events → SourceOperands R src (ms j).store g child f t row)

theorem sourceFirst (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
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
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        SourceBatch (R.started src start received) (ms j) b st g es cs q ∧
        BirthValues w src start received run L ∧
        ∃ child f n, b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y,0) ∧
          es[k.index]?.map Prod.fst = some f.point ∧ FirstRun (R.started src start received) env b n y child f := by
  obtain ⟨u,s,edge⟩ := (sourceBirth w accepted base names past birth).2.launch
  obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
  subst u
  have app := edge.firstAt run last lt rfl post proved
  have done := app fun st g es cs q starter L batch layers answer child f lookup frames => by
    obtain ⟨init, localCuts⟩ := inputs ms p j run last post st g es cs q L batch layers
    have values := launchValues w accepted base run L init
    apply edge.frameInputs base roots checks tells formed members lookup frames
    intro row t events path
    have operands := localCuts (by rw [starter]; exact edge) values answer child f lookup frames
      row t events path
    subst b
    exact sourceCut L batch formed lookup frames path operands
  obtain ⟨layers,st,g,es,cs,q,child,f,n,_,L,batch,look,frames,act,point,runFirst⟩ := done
  have init := (inputs ms p j run last post st g es cs q L batch layers).1
  exact ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,launchValues w accepted base run L init,
    child,f,n,look,frames,act,point,runFirst⟩

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Edge.hostOperands
#print axioms Kernel.MemberEntry.sourceCut
#print axioms Kernel.MemberEntry.sourceFirst

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
    {g f : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell} {q : SourcePt}
    {y : StrandId} {k : MemberKey} {t : Store} {events : List RowEvent} {dest : Place} {next : SourcePt}

private theorem bindingSlot {act : ActId} (live : act ∈ t.acts) (hs : List ObjId)
    (x : String) (v : Owned) : Writable t hs (Place.binding act x) (.owned v) :=
  ⟨FirstAccess.binding_there live x, rfl, rfl⟩

/-- Installing the object preserves the activation for the subsequent handle write. -/
theorem createBinding {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.create kind walk value dest next)) t events)
    (x : String) (target : child.reached dest = Place.binding (y, 0) x) :
    CutOperands R src child f t (.finish (.create kind walk value dest next)) := by
  intro a name eq _
  rw [target] at eq
  have root : Root.binding (y, 0) x = Root.binding a name := congrArg Place.root eq
  cases root
  exact activeAt L batch path

theorem shareBinding {o : ObjId}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.finish (.share o dest next)) t events)
    (x : String) (target : child.reached dest = Place.binding (y, 0) x) :
    CutOperands R src child f t (.finish (.share o dest next)) := by
  intro a name eq _
  rw [target] at eq
  have root : Root.binding (y, 0) x = Root.binding a name := congrArg Place.root eq
  cases root
  exact activeAt L batch path

/-- Both the result and each argument can be whole bindings. Repeated
destinations are allowed, and each put preserves the activation used
by all remaining writes. -/
theorem HostSlots.bindings {σ : StateSetting} {ty : σ.Ty} {targets : List (Place × σ.Ty)}
    (live : (y, 0) ∈ t.acts) (result : String)
    (slots : ∀ pair ∈ targets, ∃ name, child.reached pair.1 = Place.binding (y, 0) name) :
    HostSlots σ child (Place.binding (y, 0) result) ty targets t := by
  induction targets generalizing t with
  | nil => exact fun v _ => bindingSlot live _ result v
  | cons pair rest ih =>
    obtain ⟨p, kind⟩ := pair
    obtain ⟨name, target⟩ := slots (p, kind) List.mem_cons_self
    change child.reached p = Place.binding (y, 0) name at target
    refine ⟨fun v _ => bindingSlot live _ result v, fun v _ => ⟨?_, ?_⟩⟩
    · rw [target]
      exact bindingSlot live _ name v
    · intro u put
      exact ih (by rw [FrameStep.put_acts put]; exact live)
        (fun pair mem => slots pair (List.mem_cons_of_mem _ mem))

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.createBinding
#print axioms Kernel.MemberEntry.shareBinding
#print axioms Kernel.MemberEntry.HostSlots.bindings

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- One cut of the installed child's row. The launch and its prefix
share both endpoints even when the launch is the last step. -/
structure FirstCut (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId)
    (k : MemberKey) (row : Row SourcePt) where
  ms : Nat → Machine SourcePt
  p : Nat
  j : Nat
  run : RunTo (R.started src start received) env ms p
  last : ms p = m
  post : ms (j+1) = b
  st : Strand SourcePt
  g : Frame SourcePt
  es : Launch.Entries SourcePt
  cs : List Cell
  q : SourcePt
  launch : MemberLaunch (R.started src start received) env ms p j st g es cs q y k
  batch : SourceBatch (R.started src start received) (ms j) b st g es cs q
  layers : Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y
  edge : Edge (R.started src start received) env (R.judges src) (R.views src) m (ms j) b st.id y k
  values : BirthValues w src start received run launch
  answer : (R.judges src).obligations
    ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved
  child : Strand SourcePt
  f : Frame SourcePt
  lookup : b.strand? y = some child
  frames : child.frames = [f]
  t : Store
  events : List RowEvent
  path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
    b.store row t events

def LaunchPreparation (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ ms p j, ∀ run : RunTo (R.started src start received) env ms p,
      ms p = m → ms (j+1) = b → ∀ st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
      SourceBatch (R.started src start received) (ms j) b st g es cs q →
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y →
      LaunchInputs w src start received run L

def PrefixEvaluation (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ row, ∀ c : FirstCut w src start received env m b y k row,
      (∀ ctl, row ≠ .finish ctl) → CutOperands R src c.child c.f c.t row

def EnclosingHomes (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ ctl, ∀ c : FirstCut w src start received env m b y k (.finish ctl),
      (match ctl with | .create .. | .share .. => True | _ => False) →
      ∀ outer, c.g.point.inside = some outer → ∀ name,
        outer.home c.g.act name ∈ (c.ms c.j).store.acts

def HostAtFinish (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ fn args dest ps q, ∀ c : FirstCut w src start received env m b y k
        (.finish (.host fn args false dest ps q)),
      ∃ caller offset target writes ends,
        (R.params src).target caller offset = some target ∧ target.kind = .host fn writes ends ∧
        ∀ sig ty written d, R.declaration src target.name = some (sig, ty, written) →
          (R.stateParams src).declared target.name = some d →
          DeclarationAgrees R src target sig ty written d →
          ∃ params targets, HostPassed (R.setting src) sig args ps params targets ∧
            HostSlots (R.setting src) c.child (c.child.reached dest) ty targets c.t

/-- The evaluator owes no control checks. The two extra inputs below
are used only at the corresponding finish cuts. -/
theorem firstInputsOfCuts (w : Witness R)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (prepare : LaunchPreparation w src start received env m b y k)
    (evaluate : PrefixEvaluation w src start received env m b y k)
    (homes : EnclosingHomes w src start received env m b y k)
    (host : HostAtFinish w src start received env m b y k) :
    FirstInputs w src start received env m b y k := by
  intro ms p j run last post st g es cs q L batch layers
  refine ⟨prepare ms p j run last post st g es cs q L batch layers, ?_⟩
  intro edge values answer child f lookup frames row t events path
  suffices ∀ r, ∀ c : FirstCut w src start received env m b y k r,
      SourceOperands R src (c.ms c.j).store c.g c.child c.f c.t r from
    this row ⟨ms, p, j, run, last, post, st, g, es, cs, q, L, batch, layers, edge, values,
      answer, child, f, lookup, frames, t, events, path⟩
  intro r cut
  cases r <;> try exact evaluate _ cut (by intro ctl eq; cases eq)
  case finish ctl =>
    cases ctl <;> try exact True.intro
    case create => exact homes _ cut trivial
    case share => exact homes _ cut trivial
    case host fn args waits dest ps next =>
      cases waits
      · obtain ⟨_, _, _, _, _, found, kind, passed⟩ := host _ _ _ _ _ cut
        exact cut.edge.hostOperands cut.lookup cut.frames cut.path decls agree found kind passed
      · trivial

/-- Apply the reader equations and the separate cut proofs to the
source birth. Acceptance supplies the rejection check for waits. -/
theorem sourceFirstFromCuts (w : Witness R)
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    (prepare : LaunchPreparation w src start received env m b y k)
    (evaluate : PrefixEvaluation w src start received env m b y k)
    (homes : EnclosingHomes w src start received env m b y k)
    (host : HostAtFinish w src start received env m b y k)
    (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (bodies : ReadBodies.ReadBodies R.BodyTy)
    (release : (R.params src).release = releaseParam (R.cells src) bodies.edge)
    (remaining : (R.params src).remaining = fun pt act _ => bodies.remaining (R.cells src) pt act)
    (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (stay : MembersStayInRegion (R.code src))
    (calls : CallsDeclareWaits (R.code src).base.params (R.code src).base.source = true)
    (tells : ViewsTellWaits (R.code src) (R.views src))
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        SourceBatch (R.started src start received) (ms j) b st g es cs q ∧
        BirthValues w src start received run L ∧
        ∃ child f n, b.strand? y = some child ∧ child.frames = [f] ∧ f.act = (y,0) ∧
          es[k.index]?.map Prod.fst = some f.point ∧ FirstRun (R.started src start received) env b n y child f := by
  have roots := bodyReleases (prm := R.params src) bodies (R.cells src) release remaining
  have checks : WaitPoints.Checks (R.code src) (R.typing src) :=
    ⟨(sourceBirth w accepted base names past birth).1, formed, texts, stay, calls⟩
  exact sourceFirst w accepted base names past birth roots checks tells formed members proved
    (firstInputsOfCuts w decls agree prepare evaluate homes host)

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.firstInputsOfCuts
#print axioms Kernel.MemberEntry.sourceFirstFromCuts
