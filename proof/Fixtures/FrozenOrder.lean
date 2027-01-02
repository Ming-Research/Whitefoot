import Whitefoot.SafetyPremises.Common
import Fixtures.FrozenBorrow
import Fixtures.Examples
import Whitefoot.Determinism
import Whitefoot.ConcurrencyProof.BorrowBinding
import Whitefoot.ConcurrencyProof.BorrowOrder
import Whitefoot.SafetyProof.RowDeliveries

/-! # Contrasts for the order of a borrowed use [EXEC-4, PAR-1]

`ConcurrencyProof/BorrowOrder.lean` proves the comparison. These cases
withhold one input, compare event projections, and execute the turns of
a nested release and a member join.
-/

namespace Kernel.FrozenBorrow.Order

variable {C P Q : Type} [Code C P] {c : C} {env : Env}
  {V : Views Q} {den : Denotes Q} {m : Machine P} {p : Place}

/-- At one missing layer, even a covered immutable use cannot supply an
external caller binding: the member's view lists nothing, and the other
member's view declares a write whose place it does not resolve. -/
theorem missingActualLayer {b : MemberSite P} {y z : StrandId} {k l : MemberKey}
    (site : b.Occurs c env m) (left : b.Starts y k) (right : b.Starts z l)
    (ne : k.index ≠ l.index) (hy : (y, k) ∈ m.members) (hz : (z, l) ∈ m.members)
    (external : ¬ OwnRoot y p.root) (mutableRoot : p.root.immutableB = false)
    (empty : ((V k.origin k.site).member k.index).accesses = [])
    (anywhere : ∃ u ∈ ((V l.origin l.site).member l.index).accesses,
      u.own = false ∧ u.use.writes = true ∧ u.place = none) :
    ¬ Layers c env V den m y p := by
  intro layers
  rcases layers b y z k l site left right ne hy hz (List.prefix_refl _) with
    ⟨a, cov, cover⟩ | own | caller
  · have root := (ov_covers_iff.mp cover).1
    have outside : ¬ OwnRoot y a.place.root := by rw [← root]; exact external
    have view := (cov.resolve_left outside).2
    rw [← root] at view
    simp [mutableRoot, empty] at view
  · exact external own
  · obtain ⟨u, listed, foreign, writes, unresolved⟩ := anywhere
    obtain ⟨q, resolved, _⟩ := caller.apart u listed foreign writes
    rw [unresolved] at resolved
    cases resolved

end Kernel.FrozenBorrow.Order

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

/-- A new crossing changes the selected object. The original holder
still has to survive up to the final access, past the intermediate read. -/
theorem throughInner :
    Retained (passedLoan frozenValue [callerLink "k"]) lastRead.store
      (history container lastRead.prior) ∧
    Protected container.machine lastRead.store (history container lastRead.prior)
      (passedLoan frozenValue [callerLink "k"]) :=
  (newCrossing.source.inherited (loan := passedLoan frozenValue [callerLink "k"])
    (u := zero) (bound := 2) rfl).2.2

/-- Event projections only. No permission or execution is asserted for
the sibling that consumes the retaining handle. -/
private def forkEvents : Array Event :=
  #[event param, ⟨[], .start [0], [], false⟩, ⟨[], .start [1], [], false⟩,
    ⟨[0], .access incoming, [0], false⟩, ⟨[0], .access value, [0], false⟩]

private def siblingTake := forkEvents.push { take "k" with strand := [1], origin := [1] }
private def joinedTake := (forkEvents.push ⟨[], .join [0], [], false⟩).push (take "k")

/-- The lookup alone cannot distinguish a covering write from a write
beside the holder. These are event projections, not execution claims. -/
private def written (x : String) : Machine Nat :=
  { pairStart with trace := pairStart.trace.push (replace x) }

theorem restoredTake :
    pairStart.heldAt zero (.place (callerLink "f").place) = true ∧
    (written "f").heldAt zero (.place (callerLink "f").place) = true ∧
    pairStart.takes (written "f") (.strand []) zero (.place (callerLink "f").place) = true ∧
    pairStart.takes (written "g") (.strand []) zero (.place (callerLink "f").place) = false := by
  decide +kernel

/-- Both paths start at the same pair. The actual write to g
preserves f's path and invalidates g's path even with both lookups
restored. -/
theorem restoredPaths :
    Intact (viaCaller "f").links [replace "g"] ∧
    ¬ Intact (viaCaller "g").links [replace "g"] := by
  constructor
  · apply twoEntries.1.path.intact
    · intro l hl e he a kind _ same
      obtain rfl := List.mem_singleton.mp hl
      obtain rfl := List.mem_singleton.mp he
      cases kind
      exact absurd same (by decide +kernel)
    · intro _ _ e he rs kind
      obtain rfl := List.mem_singleton.mp he
      cases kind
  · exact fun h => Bool.noConfusion
      (show false = true from h (callerLink "g") List.mem_cons_self (replace "g") List.mem_cons_self)

theorem delayed :
    HappensBefore siblingTake 0 4 ∧ HappensBefore siblingTake 0 5 ∧
    ¬ HappensBefore siblingTake 4 5 ∧ ¬ HappensBefore siblingTake 5 4 ∧
    HappensBefore joinedTake 4 6 := by
  unfold HappensBefore
  decide +kernel

end RowPlaces.Frozen

namespace RowPlaces.Frozen.Review

open Kernel Kernel.FrozenBorrow

/-- Both projections start with the same intact loan. The only take is
of its selector's holder, after the use. No accepted launch is assumed. -/
private def sharedPrefix : Machine Nat :=
  { keptKeys.machine with trace := keptKeys.machine.trace ++
      #[⟨[], .start [0], [], false⟩, ⟨[], .start [1], [], false⟩,
        ⟨[0], .access incoming, [0], false⟩, ⟨[0], .access value, [0], false⟩] }

private def beside : Machine Nat :=
  { sharedPrefix with trace := sharedPrefix.trace.push { eraseKey with strand := [1], origin := [1] } }

private def afterJoin : Machine Nat :=
  { sharedPrefix with trace := (sharedPrefix.trace.push ⟨[], .join [0], [], false⟩).push eraseKey }

theorem delayedSelector :
    Checked keptKeys (trial keptKeys (sampleLoan (callerLink "k") keyed)) zero ∧
    sharedPrefix.takes beside (.strand [1]) zero (.place (callerLink "k").place) = false ∧
    sharedPrefix.takes afterJoin (.strand []) zero (.place (callerLink "k").place) = false ∧
    sharedPrefix.takes beside (.strand [1]) innerId (.place keyLink.place) = true ∧
    sharedPrefix.takes afterJoin (.strand []) innerId (.place keyLink.place) = true ∧
    ¬ HappensBefore beside.trace 6 7 ∧ HappensBefore afterJoin.trace 6 8 := by
  refine ⟨keptSupport, ?_⟩
  unfold HappensBefore
  decide +kernel

/-! These machine scripts exercise the order of actual steps. They do
not assert acceptance of the scripts as source programs. Each get
requires stepAt to produce a successor for the specified strand. -/

namespace Turns

private def throughRef (a : ActId) (next : Row Probe.Pt) : Row Probe.Pt :=
  .read (Probe.v a "r") fun h => match h with
    | .ref p _ => .read p fun _ => next
    | _ => .outside "expected a borrowed value"

private def cleanup : Probe.Script := ⟨[[
  fun a => throughRef a <|
    .consume (callerLink "k").place fun h =>
      .write (Probe.v a "moved") h
        (.finish (.scopeExit [] [(Probe.v a "moved", Owned.handles)] (0, 1))),
  fun _ => .finish (.ret []) ]]⟩

private def start : Machine Probe.Pt := Machine.startAt (0, 0) [] (nestedStart inside)
private def advance (m : Machine Probe.Pt) := stepAt cleanup {} m (.strand [])
private def moved := (advance start).get (by decide +kernel)
private def dropped := (advance moved).get (by decide +kernel)
private def expiredOuter := (advance dropped).get (by decide +kernel)
private def cleaned := (advance expiredOuter).get (by decide +kernel)

/-- The entry reference leads through both handles. The row reads
the inner value before moving the outer handle to its release slot. -/
theorem sameTurn :
    Checked (nested inside) inherited innerId ∧
    start.trace.size = 4 ∧ moved.trace[4]? = some (event param) ∧
    moved.trace[5]? = some (event { kind := .read, place := inside }) ∧
    moved.trace[6]? = some (take "k") ∧
    start.heldAt zero (.place (callerLink "k").place) = true ∧
    start.takes moved (.strand []) zero (.place (callerLink "k").place) = true ∧
    HappensBefore moved.trace 5 6 := by
  refine ⟨inheritedBoth, ?_⟩
  unfold HappensBefore
  decide +kernel

/-- Moving and then dropping the outer handle leaves the nested slot
untaken. Only the pending release after the outer lifetime ends takes it. -/
theorem nestedCleanup :
    start.takes expiredOuter (.strand []) innerId (.place innerLink.place) = false ∧
    expiredOuter.heldAt innerId (.place innerLink.place) = true ∧
    expiredOuter.trace[10]? = some ⟨[], .endOfLife zero false, [], false⟩ ∧
    expiredOuter.trace.size = 11 ∧
    cleaned.trace[11]? = some (event { kind := .consume, place := innerLink.place }) ∧
    expiredOuter.takes cleaned (.strand []) innerId (.place innerLink.place) = true ∧
    HappensBefore cleaned.trace 5 10 ∧ HappensBefore cleaned.trace 10 11 ∧
    HappensBefore cleaned.trace 5 11 := by
  unfold HappensBefore
  decide +kernel

private def members : Probe.Script := ⟨[
  [fun a => .read (Probe.v a "r") fun h =>
     .finish (.overlap [((1, 0), [("r", h)]), ((2, 0), [])] [] (0, 1)),
   fun _ => .finish (.scopeExit [] [(keyLink.place, Owned.handles)] (0, 2)),
   fun _ => .finish (.ret [])],
  [fun a => throughRef a (.finish (.ret []))],
  [fun _ => .finish (.ret [])]]⟩

private def entry : Machine Probe.Pt := Machine.startAt (0, 0) []
  { args := [("r", keyed)], caller := [("k", .handle zero), ("keys", .handle innerId)]
    objects := [⟨.frozen, 1, OwnFixture.u 5, Owned.handles⟩,
      ⟨.frozen, 1, OwnFixture.u 7, Owned.handles⟩] }

private def runAt (m : Machine Probe.Pt) (s : StrandId) :=
  stepAt members Probe.overlapAll m (.strand s)

private def launched := (runAt entry []).get (by decide +kernel)
private def used := (runAt launched [0]).get (by decide +kernel)
private def ready := (runAt used [1]).get (by decide +kernel)
private def joined := (runAt ready []).get (by decide +kernel)
private def queued := (runAt joined []).get (by decide +kernel)
private def taken := (runAt queued []).get (by decide +kernel)

/-- The reader returns first. The starter cannot join until the
second member returns, then releases only the selector's handle. -/
theorem executableJoin :
    launched.store.get? incoming.place = some keyed ∧
    used.trace[7]? = some ⟨[0], .access incoming, [0], false⟩ ∧
    used.trace[8]? = some ⟨[0], .access value, [0], false⟩ ∧
    (match stepStrand members Probe.overlapAll used [] with
      | .stop (.waits (.join [1])) => true
      | _ => false) = true ∧
    joined.trace[9]? = some ⟨[], .join [0], [], false⟩ ∧
    joined.trace[10]? = some ⟨[], .join [1], [], false⟩ ∧
    launched.takes queued (.strand []) innerId (.place keyLink.place) = false ∧
    queued.heldAt innerId (.place keyLink.place) = true ∧
    taken.trace[queued.trace.size]? = some eraseKey ∧
    queued.takes taken (.strand []) innerId (.place keyLink.place) = true ∧
    launched.takes taken (.strand []) zero (.place (callerLink "k").place) = false ∧
    HappensBefore taken.trace 8 9 ∧ HappensBefore taken.trace 9 queued.trace.size ∧
    HappensBefore taken.trace 8 queued.trace.size := by
  unfold HappensBefore
  decide +kernel

end Turns

end RowPlaces.Frozen.Review

/-! ## Opening orders can expose a new delivery

This tests the implication between two machine predicates alone. The
script and host are not an instance of Reader.Accepts and TrustedBase.
-/

namespace Probe.OpenDelivery

open Kernel

def code : Script := ⟨[[
  fun _ => .finish (.goto (0, 1)),
  fun a => .finish (.host "read" [] false (v a "r") [] (0, 2)),
  fun _ => .finish (.ret []) ]]⟩

def closed : Env :=
  { exhaust := fun _ _ => true
    inputs := { hostOutcome := fun _ _ => .ref (v ([], 0) "x") } }

def initial : Machine Pt := Machine.start code

private theorem closedImpossible {m n : Machine Pt} {s : StepSource}
    (reach : Reaches code closed initial m) (step : stepAt code closed m s = some n) : False := by
  have stopped {m : Machine Pt} {s : StepSource} (h : stepAt code closed initial s = some m) :
      False := by
    have no := stepAt_unexhausted h
    have yes : initial.exhausted closed = true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
  cases reach with
  | refl => exact (stopped step).elim
  | step _ _ _ _ first _ => exact (stopped first).elim

theorem original : RowsNameTheirPlaces (P := Pt) code closed :=
  fun _ _ _ reach _ step => (closedImpossible reach step).elim

private def g : Frame Pt := { point := (0, 1), act := ([], 0), origin := [] }
private def st : Strand Pt := { id := [], frames := [g], steps := 1 }
private def ready : Machine Pt := { initial with strands := [st] }

theorem openedDelivery :
    ¬ AfterRaceFree code closed.unordered (CopiesUnnamed.Deliveries (P := Pt) code closed.unordered) := by
  intro deliveries
  have first : stepAt code closed.unordered initial (.strand []) = some ready := by rfl
  have path : Reaches code closed.unordered initial ready := .step _ _ _ _ first (.refl _)
  have enabled : (stepBy code closed.unordered ready []).isSome = true := by decide +kernel
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  have free : ¬ Race ready.trace := by unfold Race; decide +kernel
  have rows := deliveries ready n (.strand []) path free step
  have taken : StepTaken code closed.unordered n ready st.id := ⟨path, n, step, .refl _⟩
  have row := rows.immediate ready st g [] ready.store []
    (.host "read" [] false (v g.act "r") [] (0, 2)) taken List.mem_cons_self rfl rfl rfl rfl
  have bad : false = true := row
  cases bad

theorem opened : ¬ RowsNameTheirPlaces (P := Pt) code closed.unordered := by
  intro localRows
  exact openedDelivery fun m n s reach free step =>
    CopiesUnnamed.deliveries_of_local (localRows m n s reach free step)

end Probe.OpenDelivery

/-! ## Which closed assumptions constrain a later host outcome?

This reduction keeps the Reader and its entry fixed. Instantiating it
still requires an accepted source with the indicated open execution.
-/

namespace Probe.OpenDelivery

open Kernel

variable {R : Reader} {src : SourceProgram} {start : EntryStart}
  {env : Env} {permits : HostPermits}

/-- Only change the outcome stream and the exhaustion schedule. -/
def stopped (env : Env) (p : Place) : Env :=
  { env with exhaust := fun _ _ => true
             inputs := { env.inputs with hostOutcome := fun _ _ => .ref p } }

private theorem onlyStart {p : Place} {m : Machine SourcePt}
    (path : Reaches (R.code src) (stopped env p) (R.startOf src start) m) :
    m = R.startOf src start := by
  cases path with
  | refl => rfl
  | step _ _ _ _ first _ =>
    have full : (R.startOf src start).exhausted (stopped env p) = true := rfl
    exact Bool.noConfusion (full.symm.trans (stepAt_unexhausted first))

private theorem firstFrame {p : Place} {m : Machine SourcePt}
    {s : StrandId} {x : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrom (R.code src) (stopped env p) (R.startOf src start) m s x f) :
    f.point = Code.entry (R.code src) := by
  obtain ⟨path, _, look, _, _, rest, frames⟩ := run
  rw [onlyStart path] at look
  rw [List.mem_singleton.mp (List.mem_of_find?_eq_some look)] at frames
  exact congrArg Frame.point (List.cons.inj frames).1.symm

private theorem stoppedWith (base : R.TrustedBase permits src env start)
    (other : Env) (inputs : other.inputs.inputValue = env.inputs.inputValue)
    (choice : other.overlap = env.overlap)
    (status : ∀ k h, other.inputs.termination = some (k, h) → ∃ v, h = .owned v)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next)) (p : Place) :
    R.TrustedBase permits src (stopped other p) start := by
  refine ⟨base.entry, ?_, base.supplied, ?_, ?_, base.frozen⟩
  · refine ⟨?_, ?_, ?_, status⟩
    · intro m path
      rw [onlyStart path]
      exact base.host.histories _ (.refl _)
    · intro m s x f store es fn args waits dest writes next sig ty written run row
      rw [firstFrame run] at row
      exact (first _ _ _ _ _ _ _ _ _ _ _ row).elim
    · intro m s x f store es dest next ty run row declared
      have path : Reaches (R.code src) env (R.startOf src start) m := by
        rw [onlyStart run.1]
        exact .refl _
      have before := base.host.inputs m s x f store es dest next ty ⟨path, run.2⟩ row declared
      change (∃ w, other.inputs.inputValue f.origin (m.counts f.origin).inputs = .owned w) ∧
        typedHeld (R.setting src) (other.inputs.inputValue f.origin (m.counts f.origin).inputs) ty = true
      rw [inputs]
      exact before
  · intro m₀ m s₀ s x₀ x f₀ f fn sig ty written run _ supplied
    rw [firstFrame run, source] at supplied
    cases supplied
  · intro m x f members cells next path site picked
    have old : Reaches (R.code src) env (R.startOf src start) m := by
      rw [onlyStart path]
      exact .refl _
    exact base.choice m x f members cells next old site (by rw [← choice]; exact picked)

/-- A source entry which does not immediately invoke the host leaves
the later outcome stream unconstrained when exhausted at entry. -/
theorem stoppedBase (base : R.TrustedBase permits src env start)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next)) (p : Place) :
    R.TrustedBase permits src (stopped env p) start :=
  stoppedWith base env rfl rfl base.host.status source first p

/-- The remaining execution obligation for an accepted example is a
successful immediate call with a race-free predecessor. No later
execution, use of the result or violation of SAFE is required. -/
theorem openHost {p : Place} {received : start.Formed}
    {m n : Machine SourcePt} {x : Strand SourcePt} {f : Frame SourcePt}
    {rest : List (Frame SourcePt)} {store : Store} {es : List RowEvent}
    {fn : HostFn} {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}
    (path : Reaches (R.started src start received) (stopped env p).unordered
      (Machine.start (R.started src start received)) m)
    (free : ¬ Race m.trace)
    (step : stepBy (R.started src start received) (stopped env p).unordered m x.id = some n)
    (mem : x ∈ m.strands) (mode : x.mode = .run) (pending : x.pending = [])
    (frames : x.frames = f :: rest)
    (row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store es (.host fn args false dest writes next)) :
    ¬ RowsNameTheirPlaces (P := SourcePt) (R.started src start received) (stopped env p).unordered := by
  intro places
  have rows := places m n (.strand x.id) path free step
  have values := (CopiesUnnamed.deliveries_of_local rows).immediate
    m x f rest store es (.host fn args false dest writes next)
    ⟨path, n, step, .refl _⟩ mem mode pending frames row
  have bad : false = true := values
  cases bad

end Probe.OpenDelivery

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow

variable {C P Q : Type} [Code C P] {c : C} {env : Env}
  {V : Views Q} {den : Denotes Q} {start m n : Machine P}
  {z w y : StrandId} {k l : MemberKey} {st : Strand P} {b : MemberSite P}

private theorem externalCaller (ne : z ≠ []) :
    ¬ OwnRoot z (callerLink "k").place.root := by
  intro own
  change z.isPrefixOf [] = true at own
  obtain ⟨tail, eq⟩ := List.isPrefixOf_iff_prefix.mp own
  exact ne (List.append_eq_nil_iff.mp eq).1

private theorem noCallerCover (ne : z ≠ [])
    (empty : ((V k.origin k.site).member k.index).accesses = [])
    {a : Access} (cov : AccessCovered V den m z k a)
    (over : a.place.covers (callerLink "k").place = true) : False := by
  have root := (ov_covers_iff.mp over).1
  have ext : ¬ OwnRoot z a.place.root := by rw [← root]; exact externalCaller ne
  have visible := (cov.resolve_left ext).2
  have modifiable : a.place.root.immutableB = false := by rw [← root]; rfl
  simp [modifiable, empty] at visible

/-- One missing enclosing view suffices, even when all other layers
are available. The immutable access is still covered. The holder is
external, and the other member's view declares a write whose place it
does not resolve, so that view does not leave the holder alone. -/
theorem missingLayer (site : b.Occurs c env m) (earlier : Reaches c env b.start start)
    (left : b.Starts z k) (right : b.Starts w l) (different : k.index ≠ l.index)
    (hz : (z, k) ∈ start.members) (hw : (w, l) ∈ start.members) (above : z <+: y)
    (actual : (z, k) ∈ m.members)
    (members : ∀ s key, (s, key) ∈ m.members → s ≠ [])
    (empty : ((V k.origin k.site).member k.index).accesses = [])
    (anywhere : ∃ u ∈ ((V l.origin l.site).member l.index).accesses,
      u.own = false ∧ u.use.writes = true ∧ u.place = none) :
    AccessCovered V den m z k value ∧
    ¬ Order.Listed V den m y (callerLink "k").place ∧
    ¬ Ordinary.HolderLayers c env V den start m n y st (callerLink "k").place := by
  have ne := members z k actual
  refine ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s key mem _ _
    exact externalCaller (members s key mem)
  · rw [ite_eq_left (show value.place.root.immutableB = true from rfl)]
    rfl
  · intro listed
    obtain ⟨_, cov, over⟩ := listed z k actual left.2.2.1 above
    exact noCallerCover ne empty cov over
  · intro layers
    rcases layers.layer b z w k l site earlier left right different hz hw above with
      ⟨_, over, _, cov, _⟩ | own | alone
    · exact noCallerCover ne empty cov over
    · exact externalCaller ne own
    · obtain ⟨u, listed, foreign, writes, unresolved⟩ := anywhere
      obtain ⟨q, resolved, _⟩ := alone.apart u listed foreign writes
      rw [unresolved] at resolved
      cases resolved

end RowPlaces.Frozen

namespace RowPlaces.Frozen.Review

open Kernel Kernel.FrozenBorrow

/-- Insert an outside event before the same read. A matching end
closes the inherited opening even when the storage did not change. -/
theorem insertedEnd :
    inScope [stateLink] (some ⟨[], 0⟩) 1 (#[begin] ++ (#[finish [1]] ++ #[event value])) = true ∧
    inScope [stateLink] (some ⟨[], 0⟩) 1 (#[begin] ++ (#[finish []] ++ #[event value])) = false := by
  decide +kernel

/-- A write to the selector alone breaks the replay of the dependency. -/
theorem insertedSelector :
    Intact [(callerLink "k")] [eraseKey] ∧ ¬ Intact keyDep.links [eraseKey] := by
  constructor
  · intro l hl e he
    obtain rfl := List.mem_singleton.mp hl
    obtain rfl := List.mem_singleton.mp he
    decide +kernel
  · intro ok
    have bad := ok keyLink List.mem_cons_self eraseKey List.mem_cons_self
    have lost : keyLink.survives eraseKey = false := by decide +kernel
    rw [lost] at bad
    cases bad

end RowPlaces.Frozen.Review

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow OwnFixture.EntryStartTesting

private def sameBind : Event :=
  ⟨[], .refBind param.place.root [frozenValue] lent.value.support, [], false⟩

private def besideBind : Event :=
  ⟨[1], .refBind (.binding ([1], 0) "r") [frozenValue] lent.value.support, [1], false⟩

/-- Inserting another root's binding leaves the earlier ordinal alone
and moves the later one. Inserting the very same binding at this root
replaces the earlier ordinal despite identical targets and support. -/
theorem bindingOrdinals :
    lastBind (#[sameBind] ++ (#[besideBind] ++ #[event param])) param.place.root =
      some (0, [frozenValue], lent.value.support) ∧
    lastBind (#[sameBind] ++ (#[besideBind] ++ #[sameBind])) param.place.root =
      some (2, [frozenValue], lent.value.support) ∧
    lastBind (#[sameBind] ++ (#[sameBind] ++ #[event param])) param.place.root =
      some (1, [frozenValue], lent.value.support) := by
  have away : ∀ e ∈ #[besideBind].toList, ∀ ts b, e.kind ≠ .refBind param.place.root ts b := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    intro ts b h
    cases h
  refine ⟨?_, ?_, rfl⟩
  · exact lastInsert (pre := #[sameBind]) (extra := #[besideBind]) (tail := #[event param])
      (i := 0) (ts := [frozenValue]) (base := lent.value.support) rfl away
  · exact lastInsert (pre := #[sameBind]) (extra := #[besideBind]) (tail := #[sameBind])
      (i := 1) (ts := [frozenValue]) (base := lent.value.support) rfl away

end RowPlaces.Frozen

namespace Probe.OpenDelivery

open Kernel

/-- The production alone suffices, even with no resumption or
subsequent reads. Retain the termination restriction on host turns. -/
theorem waitingDelivery {C P : Type} [Code C P] {c : C} {env : Env}
    {m : Machine P} {x : Strand P} {k : Nat} {dest : Place} {next : P} {writes : List Place}
    (path : Reaches c env.unordered (Machine.start c) m) (free : ¬ Race m.trace)
    (running : m.ended = none) (lookup : m.strand? x.id = some x)
    (active : x.completed = false) (mode : x.mode = .host k dest writes next none)
    (empty : (writes.map x.reached).zip (env.unordered.inputs.hostWrites x.origin k) = [])
    (turn : terminatesBy env.unordered m.hostDone = false)
    (bad : env.unordered.inputs.hostValues x.origin k writes = false) :
    ¬ RowsNameTheirPlaces c env.unordered := by
  have host : m.hostMay env.unordered = true := by
    simp [Machine.hostMay, running, exhausted_unordered]
  have allowed : stepInTurn env.unordered m x.id [.host] = true := by
    change (inTurn env.unordered m x.id 0 .host && true) = true
    simp [inTurn, unordered_hostOrder, namesNext, turn]
  have enabled : (stepAt c env.unordered m (.host x.id)).isSome = true := by
    rw [stepAt, ite_eq_left host]
    unfold produceStep
    rw [lookup]
    simp only [mode, active, allowed, Bool.not_false, Bool.true_and, ↓reduceIte, empty]
    rfl
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  intro places
  have rows := places m n (.host x.id) path free step
  have ok := (CopiesUnnamed.deliveries_of_local rows).waiting m n x k dest writes next
    path step (.refl _) lookup mode
  exact Bool.noConfusion (bad.symm.trans ok)

private def waits : Script := ⟨[[
  fun _ => .finish (.goto (0, 1)),
  fun a => .finish (.host "read" [] true (v a "r") [] (0, 2)),
  fun _ => .finish (.ret []) ]]⟩

private def suspended : Machine Pt :=
  (stepBy waits closed.unordered ready []).getD ready

private def caller : Strand Pt :=
  (suspended.strand? []).getD st

theorem openedWaiting : ¬ RowsNameTheirPlaces (P := Pt) waits closed.unordered := by
  have first : stepAt waits closed.unordered (Machine.start waits) (.strand []) = some ready := rfl
  have second : stepAt waits closed.unordered ready (.strand []) = some suspended := rfl
  have path : Reaches waits closed.unordered (Machine.start waits) suspended :=
    .step _ _ _ _ first (.step _ _ _ _ second (.refl _))
  have free : ¬ Race suspended.trace := by unfold Race; decide +kernel
  exact waitingDelivery (x := caller) (k := 0) (dest := v g.act "r") (next := (0, 2)) (writes := [])
    path free rfl rfl rfl rfl rfl rfl rfl

end Probe.OpenDelivery

namespace Probe.OpenDelivery

open Kernel

def waitingEnv (env : Env) (p : Place) : Env :=
  stopped { env with inputs := { env.inputs with
    hostWrites := fun _ _ => [], termination := none } } p

/-- The same selected program and entry suffice. It remains to exhibit
the reachable waiting caller in the open environment. The closed
environment is checked against the original trusted-base definition. -/
theorem waitingBase {R : Reader} {src : SourceProgram} {start : EntryStart}
    {env : Env} {permits : HostPermits} {p : Place}
    (base : R.TrustedBase permits src env start)
    (source : (R.layout src).supplied (Code.entry (R.code src)) = none)
    (first : ∀ (r : StrandReach) a store out es fn args waits dest writes next,
      execRow r (Code.rowAt (R.code src) (Code.entry (R.code src)) a) store [] ≠
        .ok out es (.host fn args waits dest writes next))
    {m : Machine SourcePt} {x : Strand SourcePt} {k : Nat} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (path : Reaches (R.started src start base.entry.2.formed) (waitingEnv env p).unordered
      (R.startOf src start) m)
    (free : ¬ Race m.trace) (running : m.ended = none) (lookup : m.strand? x.id = some x)
    (active : x.completed = false) (mode : x.mode = .host k dest writes next none) :
    R.TrustedBase permits src (waitingEnv env p) start ∧
      ¬ RowsNameTheirPlaces (P := SourcePt) (R.started src start base.entry.2.formed)
        (waitingEnv env p).unordered := by
  constructor
  · exact stoppedWith base { env with inputs := { env.inputs with
      hostWrites := fun _ _ => [], termination := none } } rfl rfl
      (fun _ _ h => by cases h) source first p
  · refine waitingDelivery (c := R.started src start base.entry.2.formed)
      (env := waitingEnv env p) path free running lookup active mode ?_ rfl rfl
    change (writes.map x.reached).zip ([] : List Held) = []
    simp

end Probe.OpenDelivery

namespace RowPlaces.Frozen

open Kernel Kernel.FrozenBorrow

/-- The actual entry loan has the required ancestry without a handle
read in the entry frame. A synthetic descendant is not an existing
write path even though it passes the non-covering test. -/
theorem entryHolder :
    (∀ l ∈ lent.links, BindingOrigin initial [] l.place) ∧
    (callerLink "k").atStore initial.store ∧
    ((callerLink "k").place.below [0]).covers (callerLink "k").place = false := by
  exact ⟨fun l mem => entryLoan.path.origin mem Ordinary.Same.refl, rfl, by decide +kernel⟩

theorem noHandleChild :
    initial.store.placeExists ((callerLink "k").place.below [0]) = false := by
  apply Bool.eq_false_iff.mpr
  intro child
  have apart := Link.apart (l := callerLink "k") entryHolder.2.1 child entryHolder.2.2
  have overlaps : ((callerLink "k").place.below [0]).overlaps (callerLink "k").place = true := by
    decide +kernel
  exact Bool.noConfusion (overlaps.symm.trans apart)

/-- The entry reads the parameter and then its frozen value. The
caller did not pass the handle and there is no handle read. -/
theorem creationBeforeLoan :
    ∃ n, stepBy program {} initial [] = some n ∧
      n.trace[4]? = some ⟨[], .access value, [], false⟩ ∧
      HappensBefore n.trace 0 4 := by
  have enabled : (stepBy program {} initial []).isSome = true := by decide +kernel
  obtain ⟨n, step⟩ := Option.isSome_iff_exists.mp enabled
  have events : ((stepBy program {} initial []).getD initial).trace[4]? =
      some ⟨[], .access value, [], false⟩ := by decide +kernel
  rw [step, Option.getD_some] at events
  have reach : Reaches program {} initial n := .step _ _ _ (.strand []) step (.refl _)
  have made : initial.trace[0]? = some ⟨[], .create zero, [], false⟩ := rfl
  have res : Resources initial :=
    ⟨storedHandlesLive_of_storedHandlesLiveB (by decide +kernel),
      handlesCounted_of_handlesCountedAt (by decide +kernel)⟩
  have held : Anchored initial lent.links zero := entryChecked.source.anchored res
  refine ⟨n, step, events, ?_⟩
  exact held.createdBefore (l := callerLink "k") List.mem_cons_self reach
    (HandleOrder.at_longer (prefix_of_reaches (.refl _) reach) made) rfl
    (by decide +kernel) events

end RowPlaces.Frozen
