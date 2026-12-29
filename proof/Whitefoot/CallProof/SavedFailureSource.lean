import Whitefoot.CallProof.SavedFailure
import Whitefoot.ConcurrencyProof.SerialChildren
import Whitefoot.OwnProofs.RowPart
import Whitefoot.ReadBodies.Releases
import Whitefoot.SourceCopies

namespace Kernel.CallProof

open ReadBodies (ReadBodies)

/-- These return phases do not dispatch to a site or to a special loop row.
The actual started program therefore runs the generated source row there. -/
theorem startedForwardingRow (c : Started SiteCode) (pt : SourcePt) (act : ActId)
    (plain : pt.caller = none) (phase : pt.phase ∈ [4, 9, 12, 13, 14]) :
    Code.rowAt c pt act = Code.rowAt c.code.base pt act := by
  have phaseCases : pt.phase = 4 ∨ pt.phase = 9 ∨ pt.phase = 12 ∨ pt.phase = 13 ∨ pt.phase = 14 := by
    simpa using phase
  have noSite : c.code.siteAt pt = none := by
    cases found : c.code.siteAt pt with
    | none => rfl
    | some site =>
      have selected := List.find?_some found
      cases form : site.form <;> rcases phaseCases with eq | eq | eq | eq | eq <;>
        simp [form, plain, eq] at selected
  change c.code.rowAt pt act = _
  simp only [SiteCode.rowAt, noSite, plain, SiteCode.plainRow]
  split
  · rfl
  · rcases phaseCases with eq | eq | eq | eq | eq <;> simp [eq, runLeavePhase, loopLaunchPhase] <;> rfl

theorem startedForwardingStartArgsAreValues (c : Started SiteCode) : StartArgsAreValues c :=
  siteCode_startArgsAreValues c.code

#print axioms startedForwardingRow
#print axioms startedForwardingStartArgsAreValues

theorem runsAtCut {P : Type} {reach : StrandReach} {row rest : Row P} {initial current : Store}
    {events : List RowEvent} (cut : RowPrefix reach row initial rest current events) :
    execRow reach row initial [] = execRow reach rest current events := by
  induction cut with
  | entry => rfl
  | step _ move ih => exact ih.trans (move.runs _)

/-- The actual save writes the reached result binding of the forwarding
activation. Taking the outgoing control commits this value to the machine
from which the isolation interval starts. -/
theorem savedFailureWritten {C : Type} [Code C SourcePt] {code : C} {env : Env}
    {m n : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {v : Owned} {ctl : Control SourcePt} {mid out : Store} {events added : List RowEvent} {a : Access}
    (run : RunningFrame code env m s st f) (step : stepAt code env m (.strand s) = some n)
    (cut : RowPrefix st.reach (Code.rowAt code f.point f.act) m.store
      (.write (.binding f.act (hiddenName "ret0" f.point.pos)) (.owned v) (.finish ctl)) mid events)
    (write : RowAdvance st.reach
      (.write (.binding f.act (hiddenName "ret0" f.point.pos)) (.owned v) (.finish ctl)) mid a added (.finish ctl) out)
    (leaves : (∃ next, ctl = .goto next) ∨ (∃ ends rel next, ctl = .scopeExit ends rel next) ∨
      ∃ next, ctl = .join next) :
    n.store.get? (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = some (.owned v) := by
  obtain ⟨_, _, here, pending, mode, fs, frames⟩ := run
  have eval : execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok out (events ++ added) ctl :=
    (runsAtCut cut).trans (write.runs events)
  obtain ⟨raw, _, control, done⟩ := ReplaySteps.rowNextOf step here pending mode frames eval
  have same : raw.store = out := by
    rcases leaves with ⟨next, rfl⟩ | ⟨ends, rel, next, rfl⟩ | ⟨next, rfl⟩
    · simp only [applyControl] at control
      cases control
      exact ReplaySteps.rowMachine_store _ _ _ _
    · exact (scopeExit_store control).trans (ReplaySteps.rowMachine_store _ _ _ _)
    · simp only [applyControl] at control
      cases control
      exact ReplaySteps.rowMachine_store _ _ _ _
  rw [done]
  change raw.store.get? _ = _
  rw [same]
  cases write with
  | write name defined put =>
    cases name
    exact StateProof.get?_put_self put

#print axioms savedFailureWritten

theorem savedFailureSaveExitState {C : Type} [Code C SourcePt] {code : C} {env : Env}
    {m n : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {v : Owned} {next : SourcePt} {ctl : Control SourcePt} {rel : List (Place × (Owned → List ObjId))}
    {mid out : Store} {events added : List RowEvent} {a : Access}
    (run : RunningFrame code env m s st f) (step : stepAt code env m (.strand s) = some n)
    (place : Place) (saved : place = .binding f.act (hiddenName "ret0" f.point.pos))
    (cut : RowPrefix st.reach (Code.rowAt code f.point f.act) m.store
      (.write place (.owned v) (.finish ctl)) mid events)
    (write : RowAdvance st.reach (.write place (.owned v) (.finish ctl)) mid a added (.finish ctl) out)
    (leaves : (ctl = .goto next ∧ rel = []) ∨ ∃ ends, ctl = .scopeExit ends rel next)
    (apart : ∀ p walk, (p, walk) ∈ rel → (st.reached p).overlaps (st.reached place) = false) :
    n.store.get? (st.reached place) = some (.owned v) ∧ AtSink s st f next n ∧
      ∀ z, n.strand? s = some z → ∀ p walk, .release p walk ∈ z.pending →
        p.overlaps (st.reached place) = false := by
  subst place
  have exit : (∃ p, ctl = .goto p) ∨ (∃ es rs p, ctl = .scopeExit es rs p) ∨ ∃ p, ctl = .join p :=
    leaves.elim (fun h => Or.inl ⟨next, h.1⟩) (fun ⟨ends, h⟩ => Or.inr (Or.inl ⟨ends, rel, next, h⟩))
  have stored := savedFailureWritten run step cut write exit
  obtain ⟨_, _, here, pending, mode, fs, frames⟩ := run
  have eval : execRow st.reach (Code.rowAt code f.point f.act) m.store [] =
      .ok out (events ++ added) ctl := (runsAtCut cut).trans (write.runs events)
  obtain ⟨raw, _, control, done⟩ := ReplaySteps.rowNextOf step here pending mode frames eval
  let y : Strand SourcePt := { st with
    steps := st.steps + 1
    frames := { f with point := next } :: fs
    pending := rel.map fun r => Pending.release (st.reached r.1) r.2 }
  have strands : raw.strands = Strands.setL m.strands y := by
    rcases leaves with ⟨rfl, releases⟩ | ⟨ends, rfl⟩
    · have eq := Strands.goto_strands control
      rw [ReplaySteps.rowMachine_strands] at eq
      simpa only [y, releases, pending, List.map_nil] using eq
    · have eq := ReplaySteps.scopeExit_exact control
      rw [ReplaySteps.rowMachine_strands, pending, List.nil_append, List.map_map] at eq
      exact eq
  have sid := ReplaySteps.foundId here
  have found : n.strand? s = some y := by
    rw [done, ReplaySteps.commit_strand]
    exact ReplaySteps.found here (by exact sid) strands
  have atNext : AtSink s st f next n := by
    refine ⟨y, found, mode, rfl, by rw [frames]; rfl, ?_⟩
    intro job mem
    obtain ⟨⟨p, walk⟩, _, rfl⟩ := List.mem_map.mp mem
    exact .inl ⟨_, _, rfl⟩
  have releases : ∀ z, n.strand? s = some z → ∀ p walk, .release p walk ∈ z.pending →
      p.overlaps (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = false := by
    intro z there p walk mem
    cases Option.some.inj (there.symm.trans found)
    obtain ⟨⟨q, w⟩, picked, eq⟩ := List.mem_map.mp mem
    cases eq
    exact apart q w picked
  exact ⟨stored, atNext, releases⟩

/-- The scope exit on the saving row may queue releases before the next
ordinary row. The queue uses the same reach that the save did. -/
theorem savedFailureSaveAndExit {C : Type} [Code C SourcePt] {code : C} {env : Env}
    {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {v : Owned} {next : SourcePt} {ctl : Control SourcePt} {rel : List (Place × (Owned → List ObjId))}
    {mid out : Store} {events added : List RowEvent} {a : Access} {sources : List StepSource}
    (run : RunningFrame code env m s st f) (step : stepAt code env m (.strand s) = some n)
    (place : Place) (saved : place = .binding f.act (hiddenName "ret0" f.point.pos))
    (root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos))
    (cut : RowPrefix st.reach (Code.rowAt code f.point f.act) m.store
      (.write place (.owned v) (.finish ctl)) mid events)
    (write : RowAdvance st.reach (.write place (.owned v) (.finish ctl)) mid a added (.finish ctl) out)
    (leaves : (ctl = .goto next ∧ rel = []) ∨ ∃ ends, ctl = .scopeExit ends rel next)
    (apart : ∀ p walk, (p, walk) ∈ rel → (st.reached p).overlaps (st.reached place) = false)
    (values : StartArgsAreValues code)
    (rows : ∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u)
    (path : Confluence.Path (stepAt code env) n sources last)
    (before : OnReturnPath code env n sources last (BeforeReturnRow s)) :
    ResultUntouched code env n sources last (st.reached place) ∧
      last.store.get? (st.reached place) = some (.owned v) ∧ AtSink s st f next last ∧
      ∀ {T : Type} {copy : T → Bool} {ty : T},
        TakesToReturn copy [(place, ty)] [] (Code.rowAt code next f.act) →
        ∀ y, last.strand? s = some y → y.pending = [] → ∀ after, stepAt code env last (.strand s) = some after →
          (∃ store events, execRow y.reach (Code.rowAt code next f.act) last.store [] = .ok store events (.ret [v])) ∧
          CallerReceives st f v after := by
  obtain ⟨stored, atNext, releases⟩ := savedFailureSaveExitState run step place saved cut write leaves apart
  have reach := run.1.tail step
  obtain ⟨untouched, held, atLast⟩ :=
    savedFailureAtContinuation root reach atNext stored releases values rows path before
  exact ⟨untouched, held, atLast, fun takes =>
    (savedFailureReturnedAtSink root reach atNext stored takes releases values rows path before).2⟩

#print axioms savedFailureSaveAndExit

/-- When the saving row itself starts the whole join, even a prefix ending
in a blocked wait preserves the value that the row committed. -/
theorem savedFailureSaveAndJoin {C : Type} [Code C SourcePt] {code : C} {env : Env}
    {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {v : Owned} {next : SourcePt} {mid out : Store} {events added : List RowEvent} {a : Access}
    {sources : List StepSource} {place : Place} (saved : place = .binding f.act (hiddenName "ret0" f.point.pos))
    (root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos))
    (run : RunningFrame code env m s st f) (step : stepAt code env m (.strand s) = some n)
    (cut : RowPrefix st.reach (Code.rowAt code f.point f.act) m.store
      (.write place (.owned v) (.finish (.join next))) mid events)
    (write : RowAdvance st.reach (.write place (.owned v) (.finish (.join next))) mid
      a added (.finish (.join next)) out)
    (unbound : joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt code f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false)
    (values : StartArgsAreValues code)
    (rows : ∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u)
    (path : Confluence.Path (stepAt code env) n sources last) (other : ∀ src ∈ sources, src ≠ .strand s) :
    ResultUntouched code env n sources last (st.reached place) ∧
      last.store.get? (st.reached place) = some (.owned v) ∧
      (∀ {T : Type} {copy : T → Bool} {ty : T} {joined ready : Machine SourcePt} {beforeTake : List StepSource},
        stepAt code env last (.strand s) = some joined →
        Confluence.Path (stepAt code env) joined beforeTake ready →
        OnReturnPath code env joined beforeTake ready (BeforeReturnRow s) →
        TakesToReturn copy [(place, ty)] [] (Code.rowAt code next f.act) →
        ResultUntouched code env n (sources ++ .strand s :: beforeTake) ready (st.reached place) ∧
          ∀ z, ready.strand? s = some z → z.pending = [] → ∀ after, stepAt code env ready (.strand s) = some after →
            (∃ store events, execRow z.reach (Code.rowAt code next f.act) ready.store [] = .ok store events (.ret [v])) ∧
            CallerReceives st f v after) ∧
      (∀ {joined ready exited sinkMachine : Machine SourcePt} {between cleanup : List StepSource}
        {ends : List String} {rel : List (Place × (Owned → List ObjId))} {sink : SourcePt}
        {T : Type} {copy : T → Bool} {ty : T},
        stepAt code env last (.strand s) = some joined →
        Confluence.Path (stepAt code env) joined between ready →
        (∀ src ∈ between, src ≠ .strand s) →
        stepAt code env ready (.strand s) = some exited →
        Code.rowAt code next f.act = .finish (.scopeExit ends rel sink) →
        (∀ p walk, (p, walk) ∈ rel → (st.reached p).overlaps (st.reached place) = false) →
        TakesToReturn copy [(place, ty)] [] (Code.rowAt code sink f.act) →
        Confluence.Path (stepAt code env) exited cleanup sinkMachine →
        OnReturnPath code env exited cleanup sinkMachine (BeforeReturnRow s) →
        ResultUntouched code env n (sources ++ .strand s :: (between ++ .strand s :: cleanup))
          sinkMachine (st.reached place) ∧
        ∀ z, sinkMachine.strand? s = some z → z.pending = [] → ∀ after, stepAt code env sinkMachine (.strand s) = some after →
          (∃ store events, execRow z.reach (Code.rowAt code sink f.act) sinkMachine.store [] = .ok store events (.ret [v])) ∧
          CallerReceives st f v after) := by
  subst place
  have stored := savedFailureWritten run step cut write (.inr (.inr ⟨next, rfl⟩))
  have eval : execRow st.reach (Code.rowAt code f.point f.act) m.store [] =
      .ok out (events ++ added) (.join next) := (runsAtCut cut).trans (write.runs events)
  obtain ⟨y, found, frames, mode, same, empty, children⟩ := savedFailureJoinEntry run step eval unbound contexts
  have reach := run.1.tail step
  have waits := (savedFailureAcrossJoin (f := { f with children := [] }) root
    reach found frames empty mode children values rows path other).1
  have samePlace (p : Place) : y.reached p = st.reached p := by simp only [Strand.reached, same]
  have tailSame : y.frames.tail = st.frames.tail := by rw [frames]; rfl
  have receives {after : Machine SourcePt} (caller : CallerReceives y { f with children := [] } v after) :
      CallerReceives st f v after := by
    intro d tail dest
    rw [← samePlace]
    exact caller d (by rwa [tailSame]) dest
  have yRoot : (y.reached (.binding f.act (hiddenName "ret0" f.point.pos))).root =
      .binding f.act (hiddenName "ret0" f.point.pos) := by rwa [samePlace]
  have yValue : n.store.get? (y.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = some (.owned v) := by
    rwa [samePlace]
  refine ⟨waits, keptValue reach stored path waits, ?_, ?_⟩
  · intro T copy ty joined ready beforeTake join nextPath before takes
    obtain ⟨intact, _, receive⟩ := savedFailureThroughJoinToTake (f := { f with children := [] })
      yRoot reach found frames empty mode children yValue values rows path other join nextPath before takes
    rw [samePlace] at intact
    refine ⟨intact, fun z lookup clean after returned => ?_⟩
    obtain ⟨result, caller⟩ := receive z lookup clean after returned
    exact ⟨result, receives caller⟩
  · intro joined ready exited sinkMachine between cleanup ends rel sink T copy ty
      join stretch interleaves scope exit apart takes drain before
    obtain ⟨intact, _, receive⟩ := savedFailureThroughJoinAndScope (f := { f with children := [] })
      yRoot reach found frames empty mode children yValue values rows path other join stretch interleaves scope exit
      (fun p walk mem => by rw [samePlace, samePlace]; exact apart p walk mem) takes drain before
    rw [samePlace] at intact
    refine ⟨intact, fun z lookup clean after returned => ?_⟩
    obtain ⟨result, caller⟩ := receive z lookup clean after returned
    exact ⟨result, receives caller⟩

#print axioms savedFailureSaveAndJoin

private theorem savedNameReserved (pos : SPos) : ¬ OpenName (hiddenName "ret0" pos) :=
  hidden_reserved (w := "#ret") (by decide +kernel) (by decide +kernel) pos

private theorem savedPlaceApart (pos : SPos) (act : ActId) {p : Place} (plain : p.Open) :
    p.overlaps (.binding act (hiddenName "ret0" pos)) = false :=
  ov_overlaps_of_root fun eq => savedNameReserved pos (plain.named _ _ eq)

/-- Existing source row and execution invariants rule out live references
and recorded reference bindings that select the saved temporary. -/
theorem savedFailureSourceReferences {c : Started SiteCode} {env : Env} {m : Machine SourcePt}
    (names : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (reach : Reaches c env (Machine.start c) m) (localRows : RowsStayLocalIn c env m)
    (act : ActId) (pos : SPos) :
    (∀ root h, m.store.root? root = some h → ∀ p ∈ h.places,
      p.overlaps (.binding act (hiddenName "ret0" pos)) = false) ∧
    (∀ e ∈ m.trace.toList, ∀ root targets support, e.kind = .refBind root targets support →
      ∀ p, p ∈ targets ∨ p ∈ support.places → p.overlaps (.binding act (hiddenName "ret0" pos)) = false) := by
  have plain := CopiesUnnamed.plain (c := c) caller (SiteCode.rowAt_plain names) localRows ⟨reach, .refl _⟩
  refine ⟨fun root h found p mem => savedPlaceApart pos act (plain.store root h found p mem), ?_⟩
  intro e mem root targets support kind p chosen
  have event := plain.trace e mem
  rw [kind] at event
  exact savedPlaceApart pos act (event p chosen)

private theorem savedNameDiffersFromResult (pos : SPos) :
    hiddenName "ret0" pos ≠ hiddenName "result" pos := by
  intro same
  have head := congrArg (fun s : String => s.toList.take 4) same
  simp only [hiddenName, binderName, String.toList_append,
    show "#".toList = ['#'] by decide +kernel,
    show "ret0".toList = ['r', 'e', 't', '0'] by decide +kernel,
    show "result".toList = ['r', 'e', 's', 'u', 'l', 't'] by decide +kernel] at head
  cases head

/-- A return's scope lists the source bindings and possibly the statement's
operand temporary. Neither is the binding in which the return value was saved. -/
theorem savedFailureReturnScope {fn : SourceFn} (names : FnNames fn)
    (prm : RowParams) (src : Source) (caller : String) (s : Tree) (pos : SPos) (phase : Nat) :
    hiddenName "ret0" pos ∉ returnScope posInfo fn s pos phase (takenAt prm src caller fn.body s pos phase) := by
  intro mem
  rcases List.mem_append.mp mem with taken | inScope
  · unfold takenAt takenNames at taken
    repeat' split at taken
    all_goals first
      | exact savedNameDiffersFromResult pos (List.mem_singleton.mp taken)
      | cases taken
  · exact savedNameReserved pos (SourceNames.pointScope_plain names pos phase _ (List.mem_filter.mp inScope).1)

private theorem savedFailureLeavingRootsApart {fn : SourceFn} (names : FnNames fn)
    (pos toPos : SPos) (phase toPhase : Nat) {established : List String}
    (absent : hiddenName "ret0" pos ∉ established) :
    hiddenName "ret0" pos ∉ leavingRootsBy posInfo fn pos phase toPos toPhase established := by
  intro mem
  unfold leavingRootsBy at mem
  dsimp only at mem
  have out := (List.mem_filter.mp mem).1
  split at out
  · exact absent out
  · rcases List.mem_append.mp out with added | prior
    · exact absent added
    · apply savedNameReserved pos
      have here := SourceNames.pointScope_plain names pos phase
      repeat' split at prior
      all_goals first
        | exact here _ prior
        | exact here _ (List.mem_of_mem_drop prior)
        | (rcases List.mem_append.mp prior with inner | outer
           · exact here _ ((List.takeWhile_sublist _).subset inner)
           · rcases List.mem_cons.mp outer with eq | outer
             · rw [eq]
               exact binder_open (SourceNames.enclosingInit_plain names (by assumption)) _
             · exact here _ (List.mem_of_mem_drop outer))

/-- The exit from phase 13 establishes no binding. The outgoing roots come
from the source scope and therefore exclude the reserved result name. -/
theorem savedFailureLeavingRoots {fn : SourceFn} (names : FnNames fn)
    (pos toPos : SPos) (phase toPhase : Nat) :
    hiddenName "ret0" pos ∉ leavingRootsBy posInfo fn pos phase toPos toPhase [] :=
  savedFailureLeavingRootsApart names pos toPos phase toPhase List.not_mem_nil

/-- A forwarding save takes its edge to atomic completion with either
no newly established root or the operand temporary. -/
theorem savedFailureSaveEdgeRoots {fn : SourceFn} (names : FnNames fn)
    (prm : RowParams) (src : Source) (pt : SourcePt) (pi : PosInfo) :
    hiddenName "ret0" pt.pos ∉ leavingRootsBy posInfo fn pt.pos pt.phase pt.pos 12
      (if pt.phase == 1 then takenNames prm src pt.fn pi.stmt pt.pos else []) := by
  apply savedFailureLeavingRootsApart names
  intro mem
  unfold takenNames at mem
  repeat' split at mem
  all_goals first
    | exact savedNameDiffersFromResult pt.pos (List.mem_singleton.mp mem)
    | cases mem

private theorem releaseName {Ty : Type} [DecidableEq Ty] {b : Body Ty} {st : AState Ty}
    {scopes : List (List String)} {x : String} {t : Ty} (mem : (x, t) ∈ edgeReleases b st scopes) :
    x ∈ scopes.flatten := by
  obtain ⟨scope, has, selected⟩ := List.mem_flatMap.mp mem
  obtain ⟨name, there, chose⟩ := List.mem_filterMap.mp selected
  have eq : name = x := by
    split at chose <;> try contradiction
    split at chose <;> try contradiction
    exact congrArg Prod.fst (Option.some.inj chose)
  exact List.mem_flatten.mpr ⟨scope, has, eq ▸ List.mem_reverse.mp there⟩

private theorem edgeName {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (pt : SourcePt) (gone : List String)
    {x : String} (mem : x ∈ (r.edge pt gone).2.2.flatten) : x ∈ gone := by
  unfold Kernel.ReadBodies.ReadBodies.edge at mem
  split at mem
  · simp at mem
  · split at mem
    · obtain ⟨scope, has, there⟩ := List.mem_flatten.mp mem
      obtain ⟨name, fromScope, rfl⟩ := List.mem_map.mp has
      rw [List.mem_singleton.mp there]
      exact fromScope
    · simp at mem

/-- The derived release reader releases only bindings in the source edge's
scope list. For a strand with no redirects, excluding the saved name from
that list excludes the saved physical place from every release. -/
theorem savedFailureSourceReleases {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (cells : TypeCells Ty)
    (prm : RowParams) (pt : SourcePt) (act : ActId) (gone : List String) (st : Strand SourcePt)
    (straight : st.redirect = []) (saved : hiddenName "ret0" pt.pos ∉ gone)
    {p : Place} {walk : Owned → List ObjId} (mem : (p, walk) ∈ (r.params cells prm).release pt act gone) :
    (st.reached p).overlaps (st.reached (Place.binding act (hiddenName "ret0" pt.pos))) = false := by
  let data := r.edge pt gone
  change (p, walk) ∈ (edgeReleases data.1 data.2.1 data.2.2).map
    (fun (x, t) => (Place.binding act x, releaseWalk cells t)) at mem
  obtain ⟨⟨name, ty⟩, selected, eq⟩ := List.mem_map.mp mem
  cases eq
  simp only [Strand.reached_nil straight]
  apply ov_overlaps_of_root
  intro same
  have eqName : name = hiddenName "ret0" pt.pos := (Root.binding.inj same).2
  exact saved (eqName ▸ edgeName r pt gone (releaseName selected))

def forwardingEdge (ends : List String) (releases : List (Place × (Owned → List ObjId)))
    (next : SourcePt) : Control SourcePt :=
  match ends, releases with
  | [], [] => .goto next
  | _, _ => .scopeExit ends releases next

private theorem forwardingEdge_cases (ends : List String) (rel : List (Place × (Owned → List ObjId)))
    (next : SourcePt) :
    (forwardingEdge ends rel next = .goto next ∧ rel = []) ∨
      ∃ es, forwardingEdge ends rel next = .scopeExit es rel next := by
  cases ends <;> cases rel
  · exact .inl ⟨rfl, rfl⟩
  all_goals exact .inr ⟨_, rfl⟩

/-- A saving edge to phase 12 with its generated releases leaves
the forwarding value in its reached binding through that initial cleanup. -/
theorem savedFailureSourceAtomicSave {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {env : Env} {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} (names : FnNames fn) (pi : PosInfo) (straight : st.redirect = [])
    {v : Owned} {mid out : Store} {events added : List RowEvent} {a : Access} {sources : List StepSource} :
    let code : SourceCodeK := ⟨src, r.params cells prm⟩
    let pt := f.point
    let place := Place.binding f.act (hiddenName "ret0" pt.pos)
    let next : SourcePt := { fn := fn.name, pos := pt.pos, phase := 12 }
    let ends := leavingRootsBy posInfo fn pt.pos pt.phase pt.pos 12
      (if pt.phase == 1 then takenNames code.params src pt.fn pi.stmt pt.pos else [])
    let ctl := forwardingEdge ends (code.params.release { fn := fn.name, pos := pt.pos, phase := pt.phase } f.act ends) next
    RunningFrame code env m s st f → stepAt code env m (.strand s) = some n →
    RowPrefix st.reach (Code.rowAt code pt f.act) m.store (.write place (.owned v) (.finish ctl)) mid events →
    RowAdvance st.reach (.write place (.owned v) (.finish ctl)) mid a added (.finish ctl) out →
    StartArgsAreValues code →
    (∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u) →
    Confluence.Path (stepAt code env) n sources last →
    OnReturnPath code env n sources last (BeforeReturnRow s) →
    ResultUntouched code env n sources last (st.reached place) ∧
      last.store.get? (st.reached place) = some (.owned v) ∧ AtSink s st f next last := by
  intro code pt place next ends ctl run step cut write values rows path before
  have root : (st.reached place).root = .binding f.act (hiddenName "ret0" pt.pos) := by
    rw [Strand.reached_nil straight]
    rfl
  have apart : ∀ p walk, (p, walk) ∈ code.params.release
      { fn := fn.name, pos := pt.pos, phase := pt.phase } f.act ends →
      (st.reached p).overlaps (st.reached place) = false :=
    fun _ _ mem => savedFailureSourceReleases r cells prm
      { fn := fn.name, pos := pt.pos, phase := pt.phase } f.act ends st straight
      (savedFailureSaveEdgeRoots names code.params src pt pi) mem
  obtain ⟨alone, held, there, _⟩ := savedFailureSaveAndExit run step place rfl root cut write
    (forwardingEdge_cases ends _ next) apart values rows path before
  exact ⟨alone, held, there⟩

#print axioms savedFailureSourceAtomicSave

/-- Applying the generated phase-14 row initiates a result-less whole join.
The unbound condition is the existing `RowsRealizeAt` join conjunct. -/
theorem savedFailureSourceJoinEntry {code : SourceCodeK} {env : Env} {m n : Machine SourcePt}
    {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt} {fn : SourceFn} {pi : PosInfo}
    {q : Place} {name : String} (root : q.root = .binding f.act name)
    (running : RunningFrame code env m s x f) (step : stepAt code env m (.strand s) = some n)
    (plain : f.point.caller = none) (found : code.source.fn? f.point.fn = some fn)
    (pos : posInfo fn f.point.pos = some pi) (phase : f.point.phase = 14) (kind : pi.stmt.prod = "let_stmt")
    (starts : startsWhole fn.body = true) (noMove : partMove? pi.scope pi.stmt = none)
    (unbound : joinsTakeUnboundStarts m f (execRow x.reach (Code.rowAt code f.point f.act) m.store []) = true)
    (contexts : ∀ i ∈ f.children, ∃ child, m.strand? i = some child ∧ child.member = false) :
    LeavesResultAlone q m (.strand s) n ∧
    ∃ y, n.strand? s = some y ∧ y.frames = { f with children := [] } :: x.frames.tail ∧
      y.mode = .joining f.children [] { f.point with phase := 9 } ∧ y.reach = x.reach ∧ y.pending = [] ∧
      ∀ i ∈ f.children, ∃ child, n.strand? i = some child ∧ child.member = false ∧ child.resultTo = none := by
  exact savedFailureQuietJoinEntry root running step
    (savedFailureJoinRow code f.point f.act fn pi plain found pos phase kind starts noMove) unbound contexts

/-- At a phase-14 row of the started code, use the reachable context facts
and the row realization to recover the children of the join. The execution
determines the interval through waiting and completion, up to the next
ordinary row. References at join entry miss the reached binding. -/
theorem startedSavedFailureWait {Ty Q : Type} [DecidableEq Ty]
    {c : Started SiteCode} {env : Env} {m n last : Machine SourcePt}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {fn : SourceFn} {pi : PosInfo}
    {v : Owned} {sources : List StepSource}
    (facts : MemberFacts c env J V den T m) (realized : RowsRealizeAt c env tc pr prog nodeOf val m)
    (names : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (running : RunningFrame c env m s st f) (context : st.member = false)
    (step : stepAt c env m (.strand s) = some n)
    (plain : f.point.caller = none) (found : c.code.base.source.fn? f.point.fn = some fn)
    (pos : posInfo fn f.point.pos = some pi) (phase : f.point.phase = 14) (kind : pi.stmt.prod = "let_stmt")
    (starts : startsWhole fn.body = true) (noMove : partMove? pi.scope pi.stmt = none)
    (stored : m.store.get? (.binding f.act (hiddenName "ret0" f.point.pos)) = some (.owned v))
    (path : Confluence.Path (stepAt c env) n sources last) :
    let q := st.reached (.binding f.act (hiddenName "ret0" f.point.pos))
    (∀ root h, m.store.root? root = some h → ∀ p ∈ h.places,
      p.overlaps q = false) ∧
    (∀ i ∈ f.children, ∃ child, n.strand? i = some child ∧ child.member = false ∧ child.resultTo = none) ∧
    ((ResultUntouched c env m (.strand s :: sources) last q ∧ last.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after y, sources = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m (.strand s :: pre) ready ∧
        ResultUntouched c env m (.strand s :: pre) ready q ∧ ready.store.get? q = some (.owned v) ∧
        RunningFrame c env ready s y { f with children := [], point := { f.point with phase := 9 } } ∧
        y.frames.tail = st.frames.tail ∧ stepAt c env ready (.strand s) = some after ∧
        Confluence.Path (stepAt c env) after post last) := by
  obtain ⟨reach, unended, here, empty, mode, fs, frames⟩ := running
  have running : RunningFrame c env m s st f := ⟨reach, unended, here, empty, mode, fs, frames⟩
  have state := (SerialJoins.preserves facts unended).state ⟨reach, .refl _⟩
  have straight := ((state.get here).within context).2
  have refs := (savedFailureSourceReferences names caller reach (rows m reach) f.act f.point.pos).1
  obtain ⟨_, _, _, _, unbound, _⟩ := realized s st f running
  have children := SerialChildren.contexts facts unended s st here f (by rw [frames]; exact List.mem_cons_self)
  have row := (startedForwardingRow c f.point f.act plain (by simp [phase])).trans
    (savedFailureJoinRow c.code.base f.point f.act fn pi plain found pos phase kind starts noMove)
  let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
  have root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    rw [Strand.reached_nil straight]
    rfl
  obtain ⟨alone, _, there, landed, mode, _, pending, childRecords⟩ :=
    savedFailureQuietJoinEntry root running step row unbound children
  have held : m.store.get? (st.reached place) = some (.owned v) := by rwa [Strand.reached_nil straight]
  have afterEntry := (place_kept reach step alone).trans held
  refine ⟨?_, childRecords, ?_⟩
  · simpa only [Strand.reached_nil straight] using refs
  · rcases savedFailureUntilJoinReturnRow (f := { f with children := [] }) root (reach.tail step)
        there landed pending mode childRecords afterEntry (startedForwardingStartArgsAreValues c) rows path with
      ⟨untouched, stored⟩ | ⟨pre, post, ready, after, y, labels, prior, untouched, stored, atReady, tail, next, suffix⟩
    · exact .inl ⟨(resultUntouchedCons step path).2 ⟨alone, untouched⟩, stored⟩
    · exact .inr ⟨pre, post, ready, after, y, labels, .cons _ _ _ _ _ step prior,
        (resultUntouchedCons step prior).2 ⟨alone, untouched⟩, stored, atReady, tail, next, suffix⟩

#print axioms startedSavedFailureWait

/-- The generated row at phase 12 completes the atomic statement before
the failure can proceed to the return edge. -/
theorem savedFailureSourceAtomicEnd (code : SourceCodeK) (pt : SourcePt) (act : ActId)
    (fn : SourceFn) (pi : PosInfo)
    (plain : pt.caller = none) (found : code.source.fn? pt.fn = some fn)
    (pos : posInfo fn pt.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (phase : pt.phase = 12) :
    Code.rowAt code pt act = .finish (.atomicEnd { pt with phase := 13 }) := by
  change sourceRowOf code.params code.source posInfo pt act = _
  have stage : listStage? code.params code.source pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
  simp only [stmtRow, phase, kind, show ¬ leavePhase 0 ≤ 12 from by decide, ↓reduceIte, plain]

/-- A saved forwarding result at phase 12 survives that phase's atomic
completion and any prefix before the row at phase 13. -/
theorem savedFailureSourceAfterAtomicEnd {code : SourceCodeK} {env : Env}
    {m n last : Machine SourcePt} {s : StrandId} {st y : Strand SourcePt}
    {f : Frame SourcePt} {v : Owned} {sources : List StepSource} {fn : SourceFn} {pi : PosInfo}
    (reach : Reaches code env (Machine.start code) m)
    (straight : st.redirect = [])
    (atTwelve : AtSink s st f { fn := fn.name, pos := f.point.pos, phase := 12 } m)
    (here : m.strand? s = some y) (empty : y.pending = [])
    (step : stepAt code env m (.strand s) = some n)
    (found : code.source.fn? fn.name = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (stored : m.store.get? (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = some (.owned v))
    (values : StartArgsAreValues code)
    (rows : ∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u)
    (path : Confluence.Path (stepAt code env) n sources last)
    (before : OnReturnPath code env n sources last (BeforeReturnRow s)) :
    ResultUntouched code env m (.strand s :: sources) last
      (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) ∧
    last.store.get? (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = some (.owned v) := by
  let next : SourcePt := { fn := fn.name, pos := f.point.pos, phase := 12 }
  let atPhase : Frame SourcePt := { f with point := next }
  obtain ⟨z, there, mode, _, frames, _⟩ := atTwelve
  cases Option.some.inj (there.symm.trans here)
  obtain ⟨_, _, raw⟩ := stepBy_next (step : stepBy code env m s = some n)
  have running : RunningFrame code env m s y atPhase :=
    ⟨reach, (stepStrand_next_shape raw).1, here, empty, mode, _, frames⟩
  have root : (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))).root =
      .binding atPhase.act (hiddenName "ret0" f.point.pos) := by rw [Strand.reached_nil straight]; rfl
  exact savedFailureAfterAtomicEnd root running step
    (savedFailureSourceAtomicEnd code next f.act fn pi rfl found pos kind noMove rfl) stored values rows path before

#print axioms savedFailureSourceAfterAtomicEnd

/-- On the started source execution, identify the binding written by the
save, then find atomic completion and the next ordinary row from the
given path. A prefix may end during either phase's cleanup. -/
theorem startedSavedFailureAtomicPrefix {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {c : Started SiteCode} (base : c.code.base = ⟨src, r.params cells prm⟩)
    {env : Env} {m saved last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {mid out : Store} {events added : List RowEvent}
    {a : Access} {sources : List StepSource}
    (names : FnNames fn) (straight : st.redirect = []) (found : src.fn? fn.name = some fn)
    (pos : posInfo fn f.point.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) :
    let params := r.params cells prm
    let pt (phase : Nat) : SourcePt := { fn := fn.name, pos := f.point.pos, phase }
    let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let q := st.reached place
    let ends := leavingRootsBy posInfo fn f.point.pos f.point.phase f.point.pos 12
      (if f.point.phase == 1 then takenNames params src f.point.fn pi.stmt f.point.pos else [])
    let rel := params.release (pt f.point.phase) f.act ends
    let ctl := forwardingEdge ends rel (pt 12)
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some saved →
    RowPrefix st.reach (Code.rowAt c f.point f.act) m.store (.write place (.owned v) (.finish ctl)) mid events →
    RowAdvance st.reach (.write place (.owned v) (.finish ctl)) mid a added (.finish ctl) out →
    (∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u) →
    Confluence.Path (stepAt c env) saved sources last →
    (ResultUntouched c env saved sources last q ∧ last.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after y,
        sources = pre ++ .strand s :: post ∧ Confluence.Path (stepAt c env) saved pre ready ∧
        ResultUntouched c env saved pre ready q ∧ ready.store.get? q = some (.owned v) ∧
        RunningFrame c env ready s y { f with point := pt 13 } ∧ y.frames.tail = st.frames.tail ∧
        stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post last := by
  intro params pt place q ends rel ctl run save cut write rows path
  have root : q.root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    change (st.reached place).root = _
    rw [Strand.reached_nil straight]
    rfl
  have apart : ∀ p walk, (p, walk) ∈ rel → (st.reached p).overlaps q = false :=
    fun _ _ mem => savedFailureSourceReleases r cells prm (pt f.point.phase) f.act ends st straight
      (savedFailureSaveEdgeRoots names params src f.point pi) mem
  obtain ⟨stored, atTwelve, releases⟩ := savedFailureSaveExitState run save place rfl cut write
    (forwardingEdge_cases ends rel (pt 12)) apart
  have reach := run.1.tail save
  have values := startedForwardingStartArgsAreValues c
  rcases savedFailureUntilNextRow root reach atTwelve stored releases values rows path with
    ⟨kept, held, _⟩ | ⟨first, rest, twelve, completed, x, labels, prior, kept, held, atReady, here, empty, step, later⟩
  · exact .inl ⟨kept, held⟩
  · obtain ⟨z, there, mode, _, frames, _⟩ := atReady
    cases Option.some.inj (there.symm.trans here)
    have twelveReach := reach.trans (reaches_iff_path.mpr ⟨first, prior⟩)
    obtain ⟨_, _, raw⟩ := stepBy_next (step : stepBy c env twelve s = some completed)
    have running : RunningFrame c env twelve s x { f with point := pt 12 } :=
      ⟨twelveReach, (stepStrand_next_shape raw).1, here, empty, mode, _, frames⟩
    have atomic : Code.rowAt c (pt 12) f.act = .finish (.atomicEnd (pt 13)) := by
      rw [startedForwardingRow c (pt 12) f.act rfl (by simp [pt]), base]
      exact savedFailureSourceAtomicEnd _ (pt 12) f.act fn pi rfl found pos kind noMove rfl
    obtain ⟨alone, y, foundY, atThirteen, _, yTail, jobs⟩ :=
      savedFailureAtomicEnd (f := { f with point := pt 12 }) root running step atomic
    have completedReach := twelveReach.tail step
    have savedValue := (place_kept twelveReach step alone).trans held
    have noRelease : ∀ a, completed.strand? s = some a → ∀ p walk, .release p walk ∈ a.pending →
        p.overlaps q = false := by
      intro a same p walk mem
      cases Option.some.inj (same.symm.trans foundY)
      obtain ⟨_, impossible⟩ := jobs _ mem
      cases impossible
    rcases savedFailureUntilNextRow (f := { f with point := pt 12 })
        root completedReach atThirteen savedValue noRelease values rows later with
      ⟨kept', held', _⟩ | ⟨mid, post, ready, after, nextStrand, labels', toReady, kept', held', atEdge, edgeHere, edgeEmpty,
        edge, suffix⟩
    · rw [labels]
      exact .inl ⟨resultUntouchedAppend prior (.cons _ _ _ _ _ step later) kept
        ((resultUntouchedCons step later).2 ⟨alone, kept'⟩), held'⟩
    · obtain ⟨w, wHere, wRun, _, wFrames, _⟩ := atEdge
      cases Option.some.inj (wHere.symm.trans edgeHere)
      obtain ⟨_, _, rawEdge⟩ := stepBy_next (edge : stepBy c env ready s = some after)
      have edgeReach := completedReach.trans (reaches_iff_path.mpr ⟨mid, toReady⟩)
      have atEdge : RunningFrame c env ready s nextStrand { f with point := pt 13 } :=
        ⟨edgeReach, (stepStrand_next_shape rawEdge).1, edgeHere, edgeEmpty, wRun, _, wFrames⟩
      exact .inr ⟨first ++ .strand s :: mid, post, ready, after, nextStrand,
        by simp [labels, labels', List.append_assoc], path_then prior step toReady,
        resultUntouchedAppend prior (.cons _ _ _ _ _ step toReady) kept
          ((resultUntouchedCons step toReady).2 ⟨alone, kept'⟩), held', atEdge,
        by rw [wFrames, List.tail_cons, yTail, frames]; rfl, edge, suffix⟩

#print axioms startedSavedFailureAtomicPrefix

/-- Phase 13 takes the edge out of the atomic statement. It either goes
straight to its continuation or queues separate releases first. -/
theorem savedFailureSourceAtomicEdge {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (cells : TypeCells Ty)
    (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (st : Strand SourcePt) (straight : st.redirect = [])
    (names : FnNames fn) (plain : pt.caller = none) (found : src.fn? pt.fn = some fn)
    (pos : posInfo fn pt.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (phase : pt.phase = 13)
    (next : SourcePt) (target : next = { fn := fn.name, pos := pt.pos, phase := if startsWhole fn.body then 14 else 9 }) :
    let row := Code.rowAt (⟨src, r.params cells prm⟩ : SourceCodeK) pt act
    row = .finish (.goto next) ∨
      ∃ ends rel, row = .finish (.scopeExit ends rel next) ∧ ∀ p walk, (p, walk) ∈ rel →
        (st.reached p).overlaps (st.reached (.binding act (hiddenName "ret0" pt.pos))) = false := by
  let params := r.params cells prm
  have row : Code.rowAt (⟨src, params⟩ : SourceCodeK) pt act =
      edge (fun q _ => q) params posInfo fn act pt.pos 13 [] (some ((next.pos, next.phase), [])) := by
    change sourceRowOf params src posInfo pt act = _
    have stage : listStage? params src pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
    simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
    simp only [stmtRow, phase, kind, show ¬ leavePhase 0 ≤ 13 from by decide, ↓reduceIte, target]
  rw [row]
  let ends := leavingRootsBy posInfo fn pt.pos 13 next.pos next.phase []
  let rel := params.release { fn := fn.name, pos := pt.pos, phase := 13 } act ends
  have separated : ∀ p walk, (p, walk) ∈ rel →
      (st.reached p).overlaps (st.reached (.binding act (hiddenName "ret0" pt.pos))) = false :=
    fun _ _ mem => savedFailureSourceReleases r cells prm
      { fn := fn.name, pos := pt.pos, phase := 13 } act ends st straight
      (savedFailureLeavingRoots names _ _ _ _) mem
  have fixed : ({ fn := fn.name, pos := next.pos, phase := next.phase } : SourcePt) = next := by rw [target]
  have completes : throughCompletion fn.body pt.pos 13 ((next.pos, next.phase), []) =
      ((next.pos, next.phase), []) := by
    simp [throughCompletion]
  simp only [edge, Option.map_some, completes, List.nil_append, fixed]
  generalize ended : leavingRootsBy posInfo fn pt.pos 13 next.pos next.phase [] = outgoing
  generalize queued : params.release { fn := fn.name, pos := pt.pos, phase := 13 } act outgoing = releases
  simp only [rel, ends, ended, queued] at separated
  cases outgoing <;> cases releases
  · exact Or.inl rfl
  all_goals exact Or.inr ⟨_, _, rfl, separated⟩

/-- Follow the started program's phase-13 row to either phase 9 or phase
14, preserving the failure through every cleanup prefix. -/
theorem startedSavedFailureAtomicEdge {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {c : Started SiteCode} (base : c.code.base = ⟨src, r.params cells prm⟩)
    {env : Env} {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt}
    {f : Frame SourcePt} {fn : SourceFn} {pi : PosInfo} {v : Owned} {sources : List StepSource}
    (names : FnNames fn) (straight : st.redirect = []) (plain : f.point.caller = none)
    (found : src.fn? f.point.fn = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (phase : f.point.phase = 13) :
    let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let q := st.reached place
    let next : SourcePt := { fn := fn.name, pos := f.point.pos, phase := if startsWhole fn.body then 14 else 9 }
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some n → m.store.get? q = some (.owned v) →
    (∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u) →
    Confluence.Path (stepAt c env) n sources last →
    (ResultUntouched c env m (.strand s :: sources) last q ∧ last.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after y, sources = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m (.strand s :: pre) ready ∧
        ResultUntouched c env m (.strand s :: pre) ready q ∧ ready.store.get? q = some (.owned v) ∧
        RunningFrame c env ready s y { f with point := next } ∧ y.frames.tail = st.frames.tail ∧
        stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post last := by
  intro place q next run step stored rows path
  have root : q.root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    change (st.reached place).root = _
    rw [Strand.reached_nil straight]
    rfl
  have edge : Code.rowAt c f.point f.act = .finish (.goto next) ∨
      ∃ ends rel, Code.rowAt c f.point f.act = .finish (.scopeExit ends rel next) ∧
        ∀ p walk, (p, walk) ∈ rel → (st.reached p).overlaps q = false := by
    rw [startedForwardingRow c f.point f.act plain (by simp [phase]), base]
    exact savedFailureSourceAtomicEdge r cells prm src f.point f.act fn pi st straight names
      plain found pos kind noMove phase next rfl
  rcases savedFailureEdgeUntilNextRow root run step edge stored (startedForwardingStartArgsAreValues c) rows path with
    kept | ⟨pre, post, ready, after, y, labels, prior, kept, held, atReady, run', nextStep, suffix⟩
  · exact .inl kept
  · obtain ⟨z, here, _, _, frames, _⟩ := atReady
    cases Option.some.inj (here.symm.trans run'.2.2.1)
    exact .inr ⟨pre, post, ready, after, y, labels, prior, kept, held, run', by rw [frames]; rfl, nextStep, suffix⟩

#print axioms startedSavedFailureAtomicEdge

/-- In phase 9 a nonempty generated release list yields a scope exit to
phase 4, and every queued release misses the saved binding. -/
theorem savedFailureSourceReturnExit {Ty : Type} [DecidableEq Ty] (r : ReadBodies Ty) (cells : TypeCells Ty)
    (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (st : Strand SourcePt) (straight : st.redirect = [])
    (names : FnNames fn) (plain : pt.caller = none) (found : src.fn? pt.fn = some fn)
    (pos : posInfo fn pt.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (phase : pt.phase = 9)
    (ends : List String) (scope : ends = returnScope posInfo fn pi.stmt pt.pos 9
      (takenAt (r.params cells prm) src pt.fn fn.body pi.stmt pt.pos 9))
    (hasReleases : ((r.params cells prm).release pt act ends).isEmpty = false) :
    Code.rowAt (⟨src, r.params cells prm⟩ : SourceCodeK) pt act =
        .finish (.scopeExit ends ((r.params cells prm).release pt act ends) { pt with phase := 4 }) ∧
      ∀ p walk, (p, walk) ∈ (r.params cells prm).release pt act ends →
        (st.reached p).overlaps (st.reached (.binding act (hiddenName "ret0" pt.pos))) = false := by
  constructor
  · change sourceRowOf (r.params cells prm) src posInfo pt act = _
    have stage : listStage? (r.params cells prm) src pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
    simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
    simp only [stmtRow, phase, kind, show ¬ leavePhase 0 ≤ 9 from by decide, ← scope, hasReleases, Bool.false_eq_true,
      ↓reduceIte, plain]
  · intro p walk mem
    apply savedFailureSourceReleases r cells prm pt act ends st straight _ mem
    rw [scope]
    exact savedFailureReturnScope names _ _ _ _ _ _

/-- The forwarding activation's generated sink takes precisely its hidden
result binding, with the copy flag supplied by the result's type. -/
theorem savedFailureSourceTake {T : Type} {copy : T → Bool} {ty : T}
    (code : SourceCodeK) (pt : SourcePt) (act : ActId) (fn : SourceFn) (pi : PosInfo)
    (plain : pt.caller = none) (found : code.source.fn? pt.fn = some fn) (pos : posInfo fn pt.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (one : fn.results.length = 1) (copies : code.params.copyResult fn 0 = some (copy ty))
    (phase : pt.phase = 4 ∨ pt.phase = 9 ∧
      (code.params.release pt act (returnScope posInfo fn pi.stmt pt.pos pt.phase
        (takenAt code.params code.source pt.fn fn.body pi.stmt pt.pos pt.phase))).isEmpty = true) :
    TakesToReturn copy [(Place.binding act (hiddenName "ret0" pt.pos), ty)] [] (Code.rowAt code pt act) := by
  let saved := Place.binding act (hiddenName "ret0" pt.pos)
  let done : Held → Row SourcePt := fun h => match ownedAll [h] with
    | some vs => .finish (.ret vs)
    | none => .outside whyReturnRef
  have name : (toString "ret" ++ toString (0 : Nat)) = "ret0" := by decide
  have row : Code.rowAt code pt act = takeOne saved (some (copy ty)) done := by
    change sourceRowOf code.params code.source posInfo pt act = _
    have stage : listStage? code.params code.source pt.fn pi.stmt pt.phase = none := by simp [listStage?, kind]
    simp only [sourceRowOf, sourceRowWith, plain, found, pos, stage, noMove]
    rcases phase with four | ⟨nine, empty⟩
    · simp only [stmtRow, four, kind, one, show ¬ leavePhase 0 ≤ 4 from by decide, ↓reduceIte]
      change takeOne (Place.binding act (hiddenName _ pt.pos)) (code.params.copyResult fn 0) done = _
      simp only [copies, name, saved]
    · rw [nine] at empty
      simp only [stmtRow, nine, kind, one, show ¬ leavePhase 0 ≤ 9 from by decide, empty, ↓reduceIte]
      change takeOne (Place.binding act (hiddenName _ pt.pos)) (code.params.copyResult fn 0) done = _
      simp only [copies, name, saved]
  refine ⟨done, ?_, ?_⟩
  · rw [row]
    cases h : copy ty
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  · intro h
    cases h with
    | owned v => rfl
    | ref => exact ⟨whyReturnRef, rfl, by unfold L6Stuck; decide⟩
    | range => exact ⟨whyReturnRef, rfl, by unfold L6Stuck; decide⟩

#print axioms savedFailureSourceReleases
#print axioms savedFailureSourceReferences
#print axioms savedFailureReturnScope
#print axioms savedFailureLeavingRoots
#print axioms savedFailureSaveEdgeRoots
#print axioms savedFailureSourceJoinEntry
#print axioms savedFailureSourceAtomicEnd
#print axioms savedFailureSourceAtomicEdge
#print axioms savedFailureSourceReturnExit
#print axioms savedFailureSourceTake

/-- The successful take runs the top frame of the original activation.
Its caller stack and destination interpretation are those at the save,
even when an atomic completion changed the strand's holdings. -/
def FailureTake (c : Started SiteCode) (env : Env) (u w : Machine SourcePt)
    (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (v : Owned) : Prop :=
  ∃ y g, RunningFrame c env u s y g ∧ y.frames = g :: st.frames.tail ∧
    g.act = f.act ∧ g.dests = f.dests ∧ (∀ d, y.reached d = st.reached d) ∧
    (∃ store evs, execRow y.reach (Code.rowAt c g.point g.act) u.store [] = .ok store evs (.ret [v])) ∧
    CallerReceives st f v w

private theorem FailureTake.original {c : Started SiteCode} {env : Env} {u w : Machine SourcePt}
    {s : StrandId} {host st : Strand SourcePt} {g f : Frame SourcePt} {v : Owned}
    (take : FailureTake c env u w s host g v)
    (tail : host.frames.tail = st.frames.tail) (fromHost : host.redirect = []) (fromSave : st.redirect = [])
    (act : g.act = f.act) (dests : g.dests = f.dests) : FailureTake c env u w s st f v := by
  obtain ⟨y, top, running, frames, same, targets, places, eval, received⟩ := take
  have eq (d : Place) : host.reached d = st.reached d := by
    rw [Strand.reached_nil fromHost, Strand.reached_nil fromSave]
  refine ⟨y, top, running, frames.trans (by rw [tail]), same.trans act, targets.trans dests,
    fun d => (places d).trans (eq d), eval, ?_⟩
  intro d callers target
  rw [← eq]
  exact received d (by rwa [tail]) (dests.trans target)

theorem failureTakeAtSink {c : Started SiteCode} {env : Env} {u w : Machine SourcePt}
    {s : StrandId} {st y : Strand SourcePt} {f : Frame SourcePt} {pt : SourcePt} {v : Owned}
    {Ty : Type} {copy : Ty → Bool} {ty : Ty} {place : Place}
    (reach : Reaches c env (Machine.start c) u) (atSink : AtSink s st f pt u)
    (held : u.store.get? (st.reached place) = some (.owned v))
    (takes : TakesToReturn copy [(place, ty)] [] (Code.rowAt c pt f.act))
    (here : u.strand? s = some y) (empty : y.pending = []) (one : stepAt c env u (.strand s) = some w) :
    FailureTake c env u w s st f v := by
  have never {holds : Machine SourcePt → StepSource → Machine SourcePt → Prop} :
      OnReturnPath c env u [] u holds := by
    intro pre src post before after eq
    cases pre <;> cases eq
  obtain ⟨_, x, found, mode, same, frames, _, delivers⟩ := failure_at_sink reach atSink held takes [] u (.nil u) never
  cases Option.some.inj (found.symm.trans here)
  obtain ⟨_, _, raw⟩ := stepBy_next (one : stepBy c env u s = some w)
  exact ⟨y, { f with point := pt },
    ⟨reach, (stepStrand_next_shape raw).1, here, empty, mode, _, frames⟩, frames, rfl, rfl,
    fun d => by simp only [Strand.reached, same], (delivers never).2 w empty one⟩

/-- The interval may stop anywhere. If it reaches the take, split there. -/
def SavedInterval (c : Started SiteCode) (env : Env) (saved last : Machine SourcePt)
    (sources : List StepSource) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (v : Owned) : Prop :=
  let q := Place.binding f.act (hiddenName "ret0" f.point.pos)
  (ResultUntouched c env saved sources last q ∧ last.store.get? q = some (.owned v)) ∨
    ∃ pre post ready after, sources = pre ++ .strand s :: post ∧
      Confluence.Path (stepAt c env) saved pre ready ∧ ResultUntouched c env saved pre ready q ∧
      stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post last ∧
      FailureTake c env ready after s st f v

/-- The phase-9 row of the started program either takes the saved failure
directly or exits its scope before phase 4 takes it. The finite execution
determines how far cleanup runs and whether the take occurs. -/
theorem startedSavedFailureReturn {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {c : Started SiteCode} (base : c.code.base = ⟨src, r.params cells prm⟩)
    {env : Env} {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {sources : List StepSource} (ty : Ty)
    (names : FnNames fn) (straight : st.redirect = []) (plain : f.point.caller = none)
    (found : src.fn? f.point.fn = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (phase : f.point.phase = 9) (one : fn.results.length = 1)
    (copies : (r.params cells prm).copyResult fn 0 = some (cells.copy ty)) :
    let q := st.reached (.binding f.act (hiddenName "ret0" f.point.pos))
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some n → m.store.get? q = some (.owned v) →
    (∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u) →
    Confluence.Path (stepAt c env) n sources last →
    (ResultUntouched c env m (.strand s :: sources) last q ∧ last.store.get? q = some (.owned v)) ∨
      ∃ pre post ready after, (.strand s :: sources) = pre ++ .strand s :: post ∧
        Confluence.Path (stepAt c env) m pre ready ∧ ResultUntouched c env m pre ready q ∧
        stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post last ∧
        FailureTake c env ready after s st f v := by
  intro q run step stored rows path
  let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
  let params := r.params cells prm
  let ends := returnScope posInfo fn pi.stmt f.point.pos 9 (takenAt params src f.point.fn fn.body pi.stmt f.point.pos 9)
  let four := { f.point with phase := 4 }
  have root : q.root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    change (st.reached place).root = _
    rw [Strand.reached_nil straight]
    rfl
  cases releases : (params.release f.point f.act ends).isEmpty with
  | true =>
    have picks : TakesToReturn cells.copy [(place, ty)] [] (Code.rowAt c f.point f.act) := by
      rw [startedForwardingRow c f.point f.act plain (by simp [phase]), base]
      apply savedFailureSourceTake _ f.point f.act fn pi plain found pos kind noMove one copies
      refine .inr ⟨phase, ?_⟩
      rw [phase]
      exact releases
    have atNine : AtSink s st f f.point m := by
      obtain ⟨_, _, here, empty, mode, fs, frames⟩ := run
      refine ⟨st, here, mode, rfl, ?_, ?_⟩
      · rw [frames]
        cases f
        rfl
      · intro job mem
        rw [empty] at mem
        cases mem
    refine .inr ⟨[], sources, m, n, rfl, .nil m, ?_, step, path,
      failureTakeAtSink run.1 atNine stored picks run.2.2.1 run.2.2.2.1 step⟩
    intro pre src post before after eq
    cases pre <;> cases eq
  | false =>
    obtain ⟨row, apart⟩ := savedFailureSourceReturnExit r cells prm src f.point f.act fn pi st straight names
      plain found pos kind noMove phase ends rfl releases
    have edge : Code.rowAt c f.point f.act = .finish (.scopeExit ends (params.release f.point f.act ends) four) := by
      rw [startedForwardingRow c f.point f.act plain (by simp [phase]), base]
      exact row
    rcases savedFailureEdgeUntilNextRow root run step (.inr ⟨_, _, edge, apart⟩) stored
          (startedForwardingStartArgsAreValues c) rows path with
      kept | ⟨pre, post, ready, after, y, labels, prior, kept, held, atReady, readyRun, take, suffix⟩
    · exact .inl kept
    · have picks : TakesToReturn cells.copy [(place, ty)] [] (Code.rowAt c four f.act) := by
        rw [startedForwardingRow c four f.act plain (by simp [four]), base]
        exact savedFailureSourceTake _ four f.act fn pi plain found pos kind noMove one copies (.inl rfl)
      exact .inr ⟨.strand s :: pre, post, ready, after, congrArg (List.cons (.strand s)) labels,
        prior, kept, take, suffix,
        failureTakeAtSink readyRun.1 atReady held picks readyRun.2.2.1 readyRun.2.2.2.1 take⟩

#print axioms startedSavedFailureReturn

/-- Starting from a successful atomic propagation save, follow an arbitrary
finite suffix of the started program. Either the whole suffix stays in the
protected interval or it has a cut at the take that returns the saved value. -/
theorem startedSavedFailureAtomicExecution {Ty Q : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {c : Started SiteCode} (base : c.code.base = ⟨src, r.params cells prm⟩)
    {env : Env} {m saved last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {mid out : Store} {events added : List RowEvent}
    {a : Access} {sources : List StepSource}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}
    (facts : ∀ u, Reaches c env (Machine.start c) u → MemberFacts c env J V den T u)
    (realized : ∀ u, Reaches c env (Machine.start c) u → RowsRealizeAt c env cells pr prog nodeOf val u)
    (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (readerNames : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (names : FnNames fn) (context : st.member = false) (found : src.fn? fn.name = some fn)
    (pos : posInfo fn f.point.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (one : fn.results.length = 1) (ty : Ty)
    (copies : (r.params cells prm).copyResult fn 0 = some (cells.copy ty)) :
    let params := r.params cells prm
    let pt (phase : Nat) : SourcePt := { fn := fn.name, pos := f.point.pos, phase }
    let q := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let ends := leavingRootsBy posInfo fn f.point.pos f.point.phase f.point.pos 12
      (if f.point.phase == 1 then takenNames params src f.point.fn pi.stmt f.point.pos else [])
    let ctl := forwardingEdge ends (params.release (pt f.point.phase) f.act ends) (pt 12)
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some saved →
    RowPrefix st.reach (Code.rowAt c f.point f.act) m.store (.write q (.owned v) (.finish ctl)) mid events →
    RowAdvance st.reach (.write q (.owned v) (.finish ctl)) mid a added (.finish ctl) out →
    Confluence.Path (stepAt c env) saved sources last →
    SavedInterval c env saved last sources s st f v := by
  intro params pt q ends ctl run save cut write path
  have redirect {u : Machine SourcePt} {x : Strand SourcePt} {g : Frame SourcePt}
      (running : RunningFrame c env u s x g) (ctx : x.member = false) : x.redirect = [] := by
    have state := (SerialJoins.preserves (facts u running.1) running.2.1).state ⟨running.1, .refl _⟩
    exact ((state.get running.2.2.1).within ctx).2
  have straight := redirect run context
  have follows {u : Machine SourcePt} {pre : List StepSource} {x : Strand SourcePt} {g : Frame SourcePt}
      (prior : Confluence.Path (stepAt c env) saved pre u)
      (running : RunningFrame c env u s x g) : x.member = false := by
    have sinceSave : Reaches c env saved u := reaches_iff_path.mpr ⟨pre, prior⟩
    have past : Reaches c env m u := ((Reaches.refl m).tail save).trans sinceSave
    obtain ⟨y, here, same⟩ := HandleOrder.member_kept run.1 past
      s st run.2.2.1
    exact (congrArg Strand.member (Option.some.inj (running.2.2.1.symm.trans here))).trans (same.trans context)
  have savePrefix := startedSavedFailureAtomicPrefix r cells prm src base names straight found pos kind noMove
    run save cut write rows path
  rw [Strand.reached_nil straight] at savePrefix
  rcases savePrefix with
    kept | ⟨pre, rest, edgeReady, edged, x, splitEdge, beforeEdge, kept, held, edgeRun, edgeTail, edgeStep, later⟩
  · exact .inl kept
  have edgeStraight := redirect edgeRun (follows beforeEdge edgeRun)
  have edgeHeld : edgeReady.store.get? (x.reached q) = some (.owned v) := by
    rwa [Strand.reached_nil edgeStraight]
  have edgePrefix := startedSavedFailureAtomicEdge r cells prm src base (f := { f with point := pt 13 }) names edgeStraight rfl
    found pos kind noMove rfl edgeRun edgeStep edgeHeld rows later
  rw [Strand.reached_nil edgeStraight] at edgePrefix
  rcases edgePrefix with
    ⟨kept', held'⟩ | ⟨mid, post, nextReady, nextAfter, y, splitNext, beforeNext, kept', held', nextRun, nextTail, nextStep, suffix⟩
  · rw [splitEdge]
    exact .inl ⟨resultUntouchedAppend beforeEdge (.cons _ _ _ _ _ edgeStep later) kept kept', held'⟩
  let nextPrefix := pre ++ .strand s :: mid
  have toNext : Confluence.Path (stepAt c env) saved nextPrefix nextReady := beforeEdge.append beforeNext
  have keptNext := resultUntouchedAppend beforeEdge beforeNext kept kept'
  have splitPath : sources = nextPrefix ++ .strand s :: post := by
    simp [splitEdge, splitNext, nextPrefix, List.append_assoc]
  have finish {before : List StepSource} {tail : List StepSource} {u w : Machine SourcePt}
      {host : Strand SourcePt} {g : Frame SourcePt}
      (labels : sources = before ++ .strand s :: tail)
      (prior : Confluence.Path (stepAt c env) saved before u)
      (isolated : ResultUntouched c env saved before u q) (stored : u.store.get? q = some (.owned v))
      (running : RunningFrame c env u s host g) (point : g.point = pt 9)
      (act : g.act = f.act) (dests : g.dests = f.dests) (stack : host.frames.tail = st.frames.tail)
      (step : stepAt c env u (.strand s) = some w) (later : Confluence.Path (stepAt c env) w tail last) :
      SavedInterval c env saved last sources s st f v := by
    have hostStraight := redirect running (follows prior running)
    have qEq : host.reached (.binding g.act (hiddenName "ret0" g.point.pos)) = q := by
      rw [Strand.reached_nil hostStraight, point, act]
    have returns := startedSavedFailureReturn r cells prm src base ty names hostStraight
      (by rw [point]) (by rwa [point]) (by rwa [point]) kind noMove (by rw [point])
      one copies running step (by rwa [qEq]) rows later
    rw [qEq] at returns
    rcases returns with
      ⟨untouched, held⟩ | ⟨localPre, post, ready, after, localLabels, localPath, untouched, take, rest, returned⟩
    · rw [labels]
      exact .inl ⟨resultUntouchedAppend prior (.cons _ _ _ _ _ step later) isolated untouched, held⟩
    · exact .inr ⟨before ++ localPre, post, ready, after,
        by simp [labels, localLabels, List.append_assoc], prior.append localPath,
        resultUntouchedAppend prior localPath isolated untouched, take, rest,
        returned.original stack hostStraight straight act dests⟩
  cases starts : startsWhole fn.body with
  | false =>
    exact finish splitPath toNext keptNext held' nextRun (by simp [pt, starts]) rfl rfl
      (nextTail.trans edgeTail) nextStep suffix
  | true =>
    have joinRun : RunningFrame c env nextReady s y { f with point := pt 14 } := by
      simpa [pt, starts] using nextRun
    have wait := startedSavedFailureWait (f := { f with point := pt 14 })
      (facts _ joinRun.1) (realized _ joinRun.1) readerNames caller rows joinRun
      (follows toNext joinRun) nextStep rfl (by rwa [base]) pos rfl kind starts noMove held' suffix
    have joinStraight := redirect joinRun (follows toNext joinRun)
    rw [Strand.reached_nil joinStraight] at wait
    rcases wait.2.2 with
      ⟨untouched, stored⟩ | ⟨waitPre, tail, ready, after, host, waitLabels, waitPath, untouched, stored, runNine, waitTail, next, rest⟩
    · rw [splitPath]
      exact .inl ⟨resultUntouchedAppend toNext (.cons _ _ _ _ _ nextStep suffix) keptNext untouched, stored⟩
    · exact finish (before := nextPrefix ++ .strand s :: waitPre)
        (by simp [splitPath, waitLabels, List.append_assoc]) (toNext.append waitPath)
        (resultUntouchedAppend toNext waitPath keptNext untouched) stored runNine rfl rfl rfl
        (waitTail.trans (nextTail.trans edgeTail)) next rest

#print axioms startedSavedFailureAtomicExecution

/-- A non-atomic saving row can enter the whole join itself. Use the
actual children and the subsequent execution to find the phase-9 row,
including when the join or later releases are still pending. -/
theorem startedSavedFailureJoinExecution {Ty Q : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {c : Started SiteCode} (base : c.code.base = ⟨src, r.params cells prm⟩)
    {env : Env} {m saved last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {mid out : Store} {events added : List RowEvent}
    {a : Access} {sources : List StepSource}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {nodeOf : NodeMap SourcePt Ty} {val : Machine SourcePt → Frame SourcePt → Valuation}
    (facts : ∀ u, Reaches c env (Machine.start c) u → MemberFacts c env J V den T u)
    (realized : RowsRealizeAt c env cells pr prog nodeOf val m)
    (rows : ∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u)
    (readerNames : ReaderNames c.code.base.params c.code.base.source) (caller : c.start.CallerPlain)
    (names : FnNames fn) (context : st.member = false) (plain : f.point.caller = none)
    (found : src.fn? f.point.fn = some fn) (pos : posInfo fn f.point.pos = some pi) (kind : pi.stmt.prod = "let_stmt")
    (noMove : partMove? pi.scope pi.stmt = none) (one : fn.results.length = 1) (ty : Ty)
    (copies : (r.params cells prm).copyResult fn 0 = some (cells.copy ty)) :
    let q := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let ctl := Control.join { f.point with phase := 9 }
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some saved →
    RowPrefix st.reach (Code.rowAt c f.point f.act) m.store (.write q (.owned v) (.finish ctl)) mid events →
    RowAdvance st.reach (.write q (.owned v) (.finish ctl)) mid a added (.finish ctl) out →
    Confluence.Path (stepAt c env) saved sources last →
    (∀ root h, m.store.root? root = some h → ∀ p ∈ h.places, p.overlaps q = false) ∧
    (∀ i ∈ f.children, ∃ child, saved.strand? i = some child ∧ child.member = false ∧ child.resultTo = none) ∧
    (SavedInterval c env saved last sources s st f v) := by
  intro q ctl run save cut write path
  have state := (SerialJoins.preserves (facts m run.1) run.2.1).state ⟨run.1, .refl _⟩
  have straight := ((state.get run.2.2.1).within context).2
  have refs := (savedFailureSourceReferences readerNames caller run.1 (rows m run.1) f.act f.point.pos).1
  obtain ⟨_, _, _, _, unbound, _⟩ := realized s st f run
  have children := SerialChildren.contexts (facts m run.1) run.2.1 s st run.2.2.1 f (by
    obtain ⟨rest, frames⟩ := run.2.2.2.2.2
    rw [frames]
    exact List.mem_cons_self)
  have evaluation : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out (events ++ added) ctl := (runsAtCut cut).trans (write.runs events)
  obtain ⟨waiting, there, frames, mode, _, empty, childRecords⟩ :=
    savedFailureJoinEntry run save evaluation unbound children
  have stored := savedFailureWritten run save cut write (.inr (.inr ⟨_, rfl⟩))
  rw [Strand.reached_nil straight] at stored
  have savedReach := run.1.tail save
  have root : q.root = .binding f.act (hiddenName "ret0" f.point.pos) := rfl
  refine ⟨refs, childRecords, ?_⟩
  rcases savedFailureUntilJoinReturnRow (x := waiting) (f := { f with children := [] })
      root savedReach there frames empty mode childRecords stored (startedForwardingStartArgsAreValues c) rows path with
    kept | ⟨pre, post, ready, after, host, labels, prior, kept, held, running, hostTail, step, later⟩
  · exact .inl kept
  · have past : Reaches c env m ready :=
      ((Reaches.refl m).tail save).trans (reaches_iff_path.mpr ⟨pre, prior⟩)
    obtain ⟨x, here, same⟩ := HandleOrder.member_kept run.1 past s st run.2.2.1
    have member : host.member = false :=
      (congrArg Strand.member (Option.some.inj (running.2.2.1.symm.trans here))).trans (same.trans context)
    have atReady := (SerialJoins.preserves (facts ready running.1) running.2.1).state ⟨running.1, .refl _⟩
    have hostStraight := ((atReady.get running.2.2.1).within member).2
    have returns := startedSavedFailureReturn r cells prm src base (f := { f with children := [], point := { f.point with phase := 9 } })
      ty names hostStraight plain found pos kind noMove rfl one copies running step
      (by rwa [Strand.reached_nil hostStraight]) rows later
    rw [Strand.reached_nil hostStraight] at returns
    rcases returns with
      ⟨untouched, held'⟩ | ⟨pre', post', takeReady, returned, localLabels, localPath, untouched, take, rest, delivered⟩
    · rw [labels]
      exact .inl ⟨resultUntouchedAppend prior (.cons _ _ _ _ _ step later) kept untouched, held'⟩
    · exact .inr ⟨pre ++ pre', post', takeReady, returned,
        by simp [labels, localLabels, List.append_assoc], prior.append localPath,
        resultUntouchedAppend prior localPath kept untouched, take, rest,
        delivered.original hostTail hostStraight straight rfl rfl⟩

#print axioms startedSavedFailureJoinExecution

/-- Follow the actual edge out of the atomic statement when its function
does not start a whole context. Its continuation is phase 9, and the prefix
may stop during the edge's cleanup without taking the phase-9 row. -/
theorem savedFailureSourceAtomicWithoutJoin {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {env : Env} {m n last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {sources : List StepSource}
    (names : FnNames fn) (straight : st.redirect = []) (plain : f.point.caller = none)
    (found : src.fn? f.point.fn = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (phase : f.point.phase = 13) (starts : startsWhole fn.body = false) :
    let code : SourceCodeK := ⟨src, r.params cells prm⟩
    let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let next : SourcePt := { fn := fn.name, pos := f.point.pos, phase := 9 }
    RunningFrame code env m s st f → stepAt code env m (.strand s) = some n →
    m.store.get? (st.reached place) = some (.owned v) → StartArgsAreValues code →
    (∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u) →
    Confluence.Path (stepAt code env) n sources last →
    OnReturnPath code env n sources last (BeforeReturnRow s) →
    ResultUntouched code env m (.strand s :: sources) last (st.reached place) ∧
      last.store.get? (st.reached place) = some (.owned v) ∧ AtSink s st f next last := by
  intro code place next running step stored values rows path before
  have root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    rw [Strand.reached_nil straight]
    rfl
  have edge := savedFailureSourceAtomicEdge r cells prm src f.point f.act fn pi st straight names
    plain found pos kind noMove phase next (by simp [next, starts])
  exact savedFailureAfterControlEdge root running step edge stored values rows path before

#print axioms savedFailureSourceAtomicWithoutJoin

/-- A phase-9 continuation with an empty generated release list takes the
saved failure directly. Finite prefixes may stop before that take. -/
theorem savedFailureSourceTakeAfterNine {Ty : Type} [DecidableEq Ty] {code : SourceCodeK}
    {env : Env} {m last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {v : Owned} {sources : List StepSource} {copy : Ty → Bool} {ty : Ty}
    (straight : st.redirect = []) (reach : Reaches code env (Machine.start code) m)
    (stored : m.store.get? (st.reached (.binding f.act (hiddenName "ret0" f.point.pos))) = some (.owned v))
    (found : code.source.fn? fn.name = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (one : fn.results.length = 1) (copies : code.params.copyResult fn 0 = some (copy ty)) :
    let pt : SourcePt := { fn := fn.name, pos := f.point.pos, phase := 9 }
    let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
    (code.params.release pt f.act (returnScope posInfo fn pi.stmt pt.pos pt.phase
      (takenAt code.params code.source pt.fn fn.body pi.stmt pt.pos pt.phase))).isEmpty = true →
    AtSink s st f pt m →
    (∀ y, m.strand? s = some y → ∀ p walk, .release p walk ∈ y.pending →
      p.overlaps (st.reached place) = false) →
    StartArgsAreValues code →
    (∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u) →
    Confluence.Path (stepAt code env) m sources last →
    OnReturnPath code env m sources last (BeforeReturnRow s) →
    ResultUntouched code env m sources last (st.reached place) ∧
      ∀ y, last.strand? s = some y → y.pending = [] → ∀ after, stepAt code env last (.strand s) = some after →
        (∃ store events, execRow y.reach (Code.rowAt code pt f.act) last.store [] = .ok store events (.ret [v])) ∧
        CallerReceives st f v after := by
  intro pt place empty atNine separate values rows path before
  have root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    rw [Strand.reached_nil straight]
    rfl
  have take := savedFailureSourceTake code pt f.act fn pi rfl found pos kind noMove one copies (.inr ⟨rfl, empty⟩)
  exact ⟨resultUntouchedAtSink root reach atNine separate values rows before,
    (savedFailureReturnedAtSink root reach atNine stored take separate values rows path before).2⟩

#print axioms savedFailureSourceTakeAfterNine

/-- A forwarding path that exits an atomic statement, waits for whole starts,
and releases its return scope. The cuts are in one actual execution. Each
row is read from the source and the releases come from the body reader. -/
theorem savedFailureSourceAtomicReturn {Ty : Type} [DecidableEq Ty]
    (r : ReadBodies Ty) (cells : TypeCells Ty) (prm : RowParams) (src : Source)
    {env : Env} {m saved twelve ended thirteen edged fourteen joined waited resumed nine exited last : Machine SourcePt}
    {s : StrandId} {st atTwelve atThirteen atFourteen : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} (names : FnNames fn) (pi : PosInfo) (straight : st.redirect = [])
    {v : Owned} {mid out : Store} {events added : List RowEvent} {a : Access}
    {initial afterAtomic afterEdge waiting afterJoin cleanup : List StepSource}
    (found : src.fn? fn.name = some fn) (pos : posInfo fn f.point.pos = some pi)
    (kind : pi.stmt.prod = "let_stmt") (noMove : partMove? pi.scope pi.stmt = none)
    (starts : startsWhole fn.body = true) (one : fn.results.length = 1)
    (ty : Ty) :
    let code : SourceCodeK := ⟨src, r.params cells prm⟩
    let pt (phase : Nat) : SourcePt := { fn := fn.name, pos := f.point.pos, phase }
    let place := Place.binding f.act (hiddenName "ret0" f.point.pos)
    let saveRoots := leavingRootsBy posInfo fn f.point.pos f.point.phase f.point.pos 12
      (if f.point.phase == 1 then takenNames code.params src f.point.fn pi.stmt f.point.pos else [])
    let save := forwardingEdge saveRoots
      (code.params.release (pt f.point.phase) f.act saveRoots) (pt 12)
    let returnRoots := returnScope posInfo fn pi.stmt f.point.pos 9
      (takenAt code.params src fn.name fn.body pi.stmt f.point.pos 9)
    let returns := code.params.release (pt 9) f.act returnRoots
    RunningFrame code env m s st f → stepAt code env m (.strand s) = some saved →
    RowPrefix st.reach (Code.rowAt code f.point f.act) m.store (.write place (.owned v) (.finish save)) mid events →
    RowAdvance st.reach (.write place (.owned v) (.finish save)) mid a added (.finish save) out →
    StartArgsAreValues code →
    (∀ u, Reaches code env (Machine.start code) u → RowsStayLocalIn code env u) →
    Confluence.Path (stepAt code env) saved initial twelve →
    OnReturnPath code env saved initial twelve (BeforeReturnRow s) →
    twelve.strand? s = some atTwelve → atTwelve.pending = [] → stepAt code env twelve (.strand s) = some ended →
    Confluence.Path (stepAt code env) ended afterAtomic thirteen →
    OnReturnPath code env ended afterAtomic thirteen (BeforeReturnRow s) →
    RunningFrame code env thirteen s atThirteen { f with point := pt 13 } → atThirteen.redirect = [] →
    stepAt code env thirteen (.strand s) = some edged →
    Confluence.Path (stepAt code env) edged afterEdge fourteen →
    OnReturnPath code env edged afterEdge fourteen (BeforeReturnRow s) →
    RunningFrame code env fourteen s atFourteen { f with point := pt 14 } → atFourteen.redirect = [] →
    stepAt code env fourteen (.strand s) = some joined →
    joinsTakeUnboundStarts fourteen { f with point := pt 14 }
      (execRow atFourteen.reach (Code.rowAt code (pt 14) f.act) fourteen.store []) = true →
    (∀ i ∈ f.children, ∃ child, fourteen.strand? i = some child ∧ child.member = false) →
    Confluence.Path (stepAt code env) joined waiting waited → (∀ src ∈ waiting, src ≠ .strand s) →
    stepAt code env waited (.strand s) = some resumed →
    Confluence.Path (stepAt code env) resumed afterJoin nine → (∀ src ∈ afterJoin, src ≠ .strand s) →
    stepAt code env nine (.strand s) = some exited → returns.isEmpty = false →
    code.params.copyResult fn 0 = some (cells.copy ty) →
    Confluence.Path (stepAt code env) exited cleanup last →
    OnReturnPath code env exited cleanup last (BeforeReturnRow s) →
    ResultUntouched code env saved
      (initial ++ ((.strand s :: afterAtomic) ++ (.strand s :: afterEdge) ++
        .strand s :: (waiting ++ .strand s :: (afterJoin ++ .strand s :: cleanup)))) last (st.reached place) ∧
    ∀ y, last.strand? s = some y → y.pending = [] → ∀ after, stepAt code env last (.strand s) = some after →
      (∃ store events, execRow y.reach (Code.rowAt code (pt 4) f.act) last.store [] = .ok store events (.ret [v])) ∧
        CallerReceives atFourteen { f with point := pt 14 } v after := by
  intro code pt place saveRoots save returnRoots returns run saveStep cut write values rows prep beforePrep
    here ready atomicEnd atomicCleanup beforeEdge edgeRunning edgeStraight edgeStep
    edgeCleanup beforeJoin joinRunning joinStraight joinStep unbound contexts wait other join
    between betweenOther scope nonempty copies drain before
  obtain ⟨first, stored, atNext⟩ :=
    savedFailureSourceAtomicSave r cells prm src names pi straight run saveStep cut write values rows prep beforePrep
  have base := (run.1.tail saveStep).trans (reaches_iff_path.mpr ⟨initial, prep⟩)
  obtain ⟨z, zHere, zMode, _, zFrames, _⟩ := atNext
  cases Option.some.inj (zHere.symm.trans here)
  obtain ⟨_, _, raw⟩ := stepBy_next (atomicEnd : stepBy code env twelve s = some ended)
  have running : RunningFrame code env twelve s atTwelve { f with point := pt 12 } :=
    ⟨base, (stepStrand_next_shape raw).1, here, ready, zMode, _, zFrames⟩
  have root : (st.reached place).root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    rw [Strand.reached_nil straight]
    rfl
  have atomicRow := savedFailureSourceAtomicEnd code (pt 12) f.act fn pi rfl found pos kind noMove rfl
  have edgeRow := savedFailureSourceAtomicEdge r cells prm src (pt 13) f.act fn pi atThirteen edgeStraight
    names rfl found pos kind noMove rfl (pt 14) (by simp [pt, starts])
  have sameEdge : atThirteen.reached place = st.reached place := by
    simp only [Strand.reached_nil edgeStraight, Strand.reached_nil straight]
  have edge : Code.rowAt code (pt 13) f.act = .finish (.goto (pt 14)) ∨
      ∃ ends rel, Code.rowAt code (pt 13) f.act = .finish (.scopeExit ends rel (pt 14)) ∧
        ∀ p walk, (p, walk) ∈ rel → (atThirteen.reached p).overlaps (st.reached place) = false := by
    rw [← sameEdge]
    exact edgeRow
  have joinRow := savedFailureJoinRow code (pt 14) f.act fn pi rfl found pos rfl kind starts noMove
  obtain ⟨exitRow, apart⟩ := savedFailureSourceReturnExit r cells prm src (pt 9) f.act fn pi atFourteen joinStraight
    names rfl found pos kind noMove rfl returnRoots rfl nonempty
  have take := savedFailureSourceTake code (pt 4) f.act fn pi rfl found pos kind noMove one copies (.inl rfl)
  have same : atFourteen.reached place = st.reached place := by
    simp only [Strand.reached_nil joinStraight, Strand.reached_nil straight]
  obtain ⟨_, _, tail⟩ := savedFailureFromAtomicToWait (f := { f with point := pt 12 })
    root running stored values rows atomicEnd atomicRow
    atomicCleanup beforeEdge edgeRunning rfl edgeStep edge edgeCleanup beforeJoin joinRunning rfl joinStep
    joinRow unbound contexts wait other
  obtain ⟨untouched, received⟩ := tail same join between betweenOther scope exitRow
    (fun p walk mem => by rw [← same]; exact apart p walk mem) take drain before
  have rest := (Confluence.Path.cons _ _ _ _ _ atomicEnd atomicCleanup).append
    (Confluence.Path.cons _ _ _ _ _ edgeStep edgeCleanup)
  have finish := wait.append (.cons _ _ _ _ _ join (between.append (.cons _ _ _ _ _ scope drain)))
  exact ⟨resultUntouchedAppend prep (rest.append (.cons _ _ _ _ _ joinStep finish)) first untouched, received⟩

#print axioms savedFailureSourceAtomicReturn

end Kernel.CallProof
