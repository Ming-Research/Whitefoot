import Whitefoot.CallProof.MemberCompanion
import Whitefoot.CallProof.RowCovered
import Fixtures.LaunchCover
import Fixtures.RowCover
import Whitefoot.SourceSiblings
import Whitefoot.CallProof.MemberRedirect

/-!
# Bounds at a call member's launch [OP-4, PAR-1]

These machine rows test the hypotheses of the call proofs. The row for
the read uses the raw slot operation without establishing its domain.
Chapter 9 checks the row, not the subscript obligation.
-/

namespace ArgumentRuns.MemberBounds

open Kernel
open OwnFixture (cells u expectEq)
open ViewsFixture (refP valP bnd fnName own par rd wr litArg callTo)
open Probe (v)
open Probe.Calls (ent)

/-- Two members pass the same ring. One writes element 0 and the other
reads element 4. The comparison uses the true fact that 0 and 4 differ. -/
def pair (size : Nat) : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" LaunchCover.ring] [writesAll],
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w"], litArg "zero"], [3], []),
        (callTo 3 [.ref [par "w"], litArg "j"], [3], []), finished] },
    { name := fnName 2, boundary := bnd [refP "w" LaunchCover.ring, valP "zero" "u64"]
        [ent .writes "w" [.index "zero"]], body := bodyOf [finished [wr (elem "zero")]] },
    { name := fnName 3, boundary := bnd [refP "w" LaunchCover.ring, valP "j" "u64"]
        [readsAt "j"], body := bodyOf [finished [rd (elem "j")]] }]
  code := [[initial (window size size), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]),
        ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("w", .ref w), ("zero", .owned (u 0))] (1, 4),
      into "w" fun w => call 3 [("w", .ref w), ("j", .owned (u 4))] (1, 4), leave, leave],
    [into "w" fun w => withSlot (cells.subscript LaunchCover.ring) w 0 fun p =>
      .write p (.owned (u 7)) (.finish (.ret []))],
    [into "w" fun w => withSlot (cells.subscript LaunchCover.ring) w 4 fun p =>
      .read p fun _ => .finish (.ret [])]]
  roots := [[(.binding "a", LaunchCover.ring)]] ++ List.replicate 3 [(.refParam "w", LaunchCover.ring)]
  facts := [((1, 0), .ne (.at 103) (.at 101))]
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]
  launches := [((1, 0), [1, 2])]

/-- Run both calls up to entry, then perform the write before the read. -/
def witness (x : Case) : Option (List Taken) :=
  x.runs.find? fun h =>
    let pts := h.filterMap fun t => t.frame?.map (·.2.point)
    (pts.filter fun pt => pt.1 ≥ 2 || pt == (1, 1) || pt == (1, 2)) ==
      [(1, 1), (1, 2), (2, 0), (3, 0)]

def check (size : Nat) : Option (List String × Bool × Bool × Bool × List (Path × Bool)) := do
  let x := pair size
  let h ← witness x
  let b ← (memberBegins (beginnings h)).find? fun p => p.2.index == 1
  let read ← h.find? fun t => t.frame?.any (·.2.point == (3, 0))
  let q : RPlace OwnFixture.T := ⟨.refParam "w", [.index LaunchCover.ring (.at 101)]⟩
  let pt := b.1.frame.point
  let [u] := ((x.reading.views pt).member b.2.index).accesses | none
  guard (!u.own && !u.use.writes && u.use.cell?.isNone && (u.place.bind (x.reading.loc pt)) == some (.path q))
  let seen := (Run.of h).made.filter fun y =>
    y.strand == b.1.act.1 && y.access.place.root == .binding ([], 0) "a"
  let hits := seen.map fun y => (y.access.place.path,
    LaunchCover.covered cells values b.1.before b.1.frame [LaunchCover.reads q] true y.access)
  return (x.fails h ++ x.refused h, races read.before.trace, races read.after.trace,
    LaunchCover.stands cells values b.1.before b.1.frame (.path q), hits)

-- The position check in ArgumentRuns reports any row with a position.
-- Both calls here substitute each parameter's own symbol, with a fixed value.
#eval expectEq "two indices within the ring" (check 5)
  (some (["CoverPositionsKeptAt"], false, false, true,
    [([Layout.head], true), ([Layout.cap], true), (Layout.slotPath 4, true)]))
#eval expectEq "different indices giving the same slot" (check 4)
  (some (["RowUntouchedFromOutside", "CoverPositionsKeptAt"], false, true, false,
    [([Layout.head], false), ([Layout.cap], false), (Layout.slotPath 0, false)]))

/-! ## A slot that crosses the length between launch and call

`crossedMembers` deliberately takes a refused permission. Stop at the take,
varying when the other member appends. Compare the actual consumption with
the callee's row at entry and the member's listed writes at launch.
-/

def crossing (order : List StrandId) : Option (Path × Bool × Bool × Bool × Bool) := do
  let x := crossedMembers
  let schedule : List StrandId := [[], [], []] ++ order
  let (_, rev) ← schedule.foldlM (fun (m, steps) s => do
    let after ← stepAt x.rows env m (.strand s)
    pure (after, (⟨m, .strand s, after⟩ : Taken) :: steps)) (Machine.start x.rows, [])
  let last :: _ := rev | none
  guard (!x.permittedAt last.after && !races last.before.trace)
  let h := Run.of rev.reverse
  let (launch, key) ← (memberBegins h.begun).find? fun p => p.2.index == 1
  let callee ← h.begun.find? fun b => b.frame.act == launch.act
  let e ← h.first callee
  let [take] := h.made.filter (fun y => y.actor == callee.act && y.access.kind == .consume) | none
  let pt := launch.frame.point
  let uses ← ((x.reading.views pt).member key.index).accesses.mapM fun u => do
    let some (.path q) := u.place.bind (x.reading.loc pt) | none
    pure ({ use := u.use, own := u.own, defines := u.defines, place := some q } : LaunchCover.Use')
  return (take.access.place.path, h.touched e take.turn take.index take.access.place,
    x.covered h callee take, LaunchCover.covered cells values launch.before launch.frame uses true take.access,
    races last.after.trace)

#eval expectEq "take before the append" (crossing [[1], [1]])
  (some (Layout.slotPath 3, false, true, true, false))
#eval expectEq "append before the call to take" (crossing [[0], [0], [1], [1]])
  (some (Layout.slotPath 4, false, true, false, true))
#eval expectEq "append after the call to take" (crossing [[0], [1], [0], [1]])
  (some (Layout.slotPath 4, true, false, false, true))

/-! ## An outer write before an inner launch

The two outer calls have started. One writes, then the other launches a
pair whose first call reads element zero. The machine takes both sites
unconditionally. The two conflicting schedules test the proof at the step
that would introduce a race. -/

def nested (edit : Place → Row Probe.Pt) : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
  [initial (window 2 2), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
  [into "w" fun w => .finish (.overlap [((2, 0), bound [("w", .ref w)]),
      ((3, 0), bound [("w", .ref w)])] [] (1, 1)), leave],
  [into "w" fun w => call 4 [("w", .ref w)] (2, 1), leave],
  [into "w" fun w => call 8 [("w", .ref w)] (3, 1), leave],
  [into "w" fun w => .finish (.overlap [((5, 0), bound [("w", .ref w)]), ((6, 0), [])] [] (4, 1)), leave],
  [into "w" fun w => call 7 [("w", .ref w)] (5, 1), leave],
  [leave],
  [into "w" fun w => withSlot (cells.subscript LaunchCover.ring) w 0 fun p => .read p fun _ => .finish (.ret [])],
  [into "w" edit]], none⟩

def outer (edit : Place → Row Probe.Pt) : Option (Path × Bool × Bool × Bool) := do
  let c := nested edit
  let order : List StrandId := [[], [], [], [0], [1], [1], [0], [0, 0], [0, 0]]
  let (_, rev) ← order.foldlM (fun (m, steps) s => do
    let after ← stepAt c env m (.strand s)
    pure (after, (⟨m, .strand s, after⟩ : Taken) :: steps)) (Machine.start c, [])
  let last :: _ := rev | none
  guard (!races last.before.trace)
  let h := Run.of rev.reverse
  let [(first, _), (second, _)] := (memberBegins h.begun).filter (·.2.index == 0) | none
  let [head, cap, element] := (stepAccesses last.before last.after).filter
    (fun x => x.1 == [0, 0] && x.2.place.root == .binding ([], 0) "a") | none
  guard (head.2.place.path == [Layout.head] && cap.2.place.path == [Layout.cap])
  let hits := fun (b : Beginning) (step : StepR OwnFixture.T) (a : Access) =>
    LaunchCover.covered cells values b.before b.frame [LaunchCover.reads ⟨.refParam "w", [step]⟩] true a
  -- The full ring's free part selects an empty run. It still has position words.
  let free := hits first (.part LaunchCover.ring .next)
  guard (free head.2 && free cap.2 && !free element.2)
  -- A field below a part cannot select. Bounds and shape still hold,
  -- and removing just the original selection check would admit head.
  let bad : RPlace OwnFixture.T := ⟨.refParam "w", [.part LaunchCover.ring .last, .field 0]⟩
  let loc := (Loc.path bad).duringCall
  let select := LaunchCover.selected cells values first.before first.frame
  guard (LaunchCover.stands cells values first.before first.frame loc && (select loc).isNone)
  guard ((loc.positionReads cells).any fun word => (select word).any fun sel =>
    sel.reach.any (·.covers head.2.place))
  guard (!LaunchCover.covered cells values first.before first.frame [LaunchCover.reads bad] true head.2)
  let index := StepR.index LaunchCover.ring (.at 103)
  return (element.2.place.path, hits first index element.2, hits second index element.2, races last.after.trace)

#eval expectEq "a different slot" (outer fun w => .write (slot w 1) (.owned (u 7)) (.finish (.ret [])))
  (some (Layout.slotPath 0, true, true, false))
#eval expectEq "same selection after a conflicting write"
  (outer fun w => .write (slot w 0) (.owned (u 7)) (.finish (.ret [])))
  (some (Layout.slotPath 0, true, true, true))
#eval expectEq "new selection after replacing the ring"
  (outer fun w => .write w (.owned (window 2 2 1)) (.finish (.ret [])))
  (some (Layout.slotPath 1, false, true, true))

#print axioms Kernel.CallProof.StepsAlike.changed
#print axioms Kernel.CallProof.StepsAlike.backToLaunch
#print axioms Kernel.CallProof.Linked.readAt

end ArgumentRuns.MemberBounds

section
open Kernel Kernel.CallProof

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]

-- Keep the former requirement as a negative control only.
private def LegacyNodeSource {C P : Type} [Code C P] (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (ms : Nat → Machine P) (p t : Nat) : Prop :=
  ∀ n s x a, PassedHandBack c r env ms t n s x a → PassedTo c env r ms p x t a.place →
    ∃ q z g fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s z g ∧ g.act = x ∧
      AtNode prog r g.point fn i f b ∧ Executing c env ms p x q s z g t s x ∧
      FullNode prog r (ms q) g (ms q).store fn i b a.writes a.place

-- A passed access on a member return cannot be attributed to a node
-- executing for the returning activation. An ordinary binding of a
-- frame running when the member began already satisfies PassedTo.
example {C P : Type} [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
    {env : Env} {ms : Nat → Machine P} {p t n : Nat} {s : StrandId} {a : Access}
    {st : Strand P} {fr : Frame P} {name : String} {owner : String → ActId}
    {names : List String} {store now : Store} {evs : List RowEvent}
    (run : RunTo c env ms p) (lt : t < p) (laid : Laid prog c r)
    (here : RunningFrame c env (ms t) s st fr) (marked : r.memberEnd fr.point = some name)
    (shape : Code.rowAt c fr.point fr.act = Row.handBackEach fr.act owner names)
    (trace : execRow st.reach (Row.handBackEach (P := P) fr.act owner names) (ms t).store [] =
      .ok store evs (.ret []))
    (hit : (RowEvent.accesses evs)[n]? = some a)
    (hnow : rowStoreBefore c (ms t) st fr n = some now)
    {j : Nat} {parent : StrandId} {prior : Strand P} {caller : Frame P}
    (begins : BeginsAt c env (ms j) parent prior caller (ms (j + 1)) fr.act)
    (first : j < t) {x : String} (target : a.place.root = .binding caller.act x)
    (ordinary : ∀ i, x ≠ copyName i) :
    HandBackSources c r env ms t → ¬ LegacyNodeSource prog c r env ms p t := by
  intro sources source
  have passed : PassedTo c env r ms p fr.act t a.place := by
    refine ⟨?_, .inl ⟨caller.act, x, target, ?_⟩⟩
    · rintro ⟨d, i, eq⟩
      exact ordinary i (Root.binding.inj (target.symm.trans eq)).2
    · intro below
      exact begun_after run begins (Nat.lt_trans first lt) below (running_allocated begins.running)
  have hand : HandBackAt c r env ms t n s st fr name owner names store evs a now :=
    ⟨here, marked, shape, trace, hit, hnow⟩
  obtain ⟨q, z, g, fn, i, f, b, _, earlier, same, node, exec, _⟩ :=
    source n s fr.act a (sources.passed hand passed) passed
  rcases exec with rfl | ⟨less, ⟨B, starts, below⟩ | ⟨_, idle⟩⟩
  · obtain ⟨_, _, found, _, _, _, frames⟩ := here
    obtain ⟨_, _, found', _, _, _, frames'⟩ := earlier
    obtain rfl := Option.some.inj (found.symm.trans found')
    obtain rfl := (List.cons.inj (frames.symm.trans frames')).1
    have bad := node.site
    rw [(laid.members.1 _ _ marked).1] at bad
    cases bad
  · apply begun_after run starts (Nat.lt_trans less lt) below
    rw [← same]
    exact running_allocated earlier
  · exact idle _ _ here

-- A read need not supply an induction hypothesis, even within one step.
example {C P : Type} [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
    {env : Env} {ms : Nat → Machine P} {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}
    (R : RowPremises prog c r env ms p) (lt : t < p) (made : MadeAt ms t n s x a)
    (named : ¬ OwnRelease (ms t) s a)
    (outside : OutsideAt c env r ms p t n x a)
    (earlier : ∀ t' n', Precedes t' n' t n → ∀ s' x' a', MadeAt ms t' n' s' x' a' →
      a'.writes = true → ¬ OwnRelease (ms t') s' a' →
      ∀ j s₀ st₀ g A, BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) A → j < p →
        ¬ SuppliedRun r ms p A → BegunFrom c env ms p A x' → PassedTo c env r ms p A t' a'.place →
        Claim prog c r env ms t' n' j A a'.writes a'.place) :
    Reading prog c r env ms p t n s x a :=
  ⟨R, lt, made, named, outside, fun i k pre y b u h wr no j z v g A start hj plain under passed =>
    .inl (earlier i k pre y b u h wr no j z v g A start hj plain under passed)⟩

-- At index two, both edits of this very turn supply the row and
-- launch witnesses, even when the two places coincide.
example {C P : Type} [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
    {env : Env} {ms : Nat → Machine P} {p t : Nat} {s : StrandId} {x : ActId} {a b : Place}
    {listed : Nat → Nat → StrandId → ActId → Access → Prop}
    (history : EarlierWrites prog c r env ms p t 2 listed)
    (first : MadeAt ms t 0 s x { kind := .consume, place := a })
    (second : MadeAt ms t 1 s x { kind := .write, place := b })
    (taken : ¬ OwnRelease (ms t) s { kind := .consume, place := a })
    (written : ¬ OwnRelease (ms t) s { kind := .write, place := b }) :
    (RowAtAccess prog c r env ms p t 0 s x { kind := .consume, place := a } ∧
      listed t 0 s x { kind := .consume, place := a }) ∧
    (RowAtAccess prog c r env ms p t 1 s x { kind := .write, place := b } ∧
      listed t 1 s x { kind := .write, place := b }) :=
  ⟨history t 0 (.inr ⟨rfl, by decide⟩) s x _ first rfl taken,
   history t 1 (.inr ⟨rfl, by decide⟩) s x _ second rfl written⟩

-- Other sites may be loops. Only this point has to launch a run.
example {Q : Type} {c : Started SiteCode} {env : Env} {prog : Prog T K}
    {r : Realization T SourcePt} {J : Judges Q} {R : RunReading SourcePt Q T} {m : Machine SourcePt}
    (read : ViewsHaveTheirMembers c.code J R.views)
    (states : ∀ pt s fn i f b, c.code.siteAt pt = some s → AtNode prog r pt fn i f b →
      R.states pt = (r.states fn i).withRow f.boundary)
    {y st g members cells next fn i f b}
    (_running : RunningFrame c env m y st g) (site : AtSite c m st g members cells next)
    (_taken : env.overlap g.origin (m.counts g.origin).sites = true) (node : AtNode prog r g.point fn i f b)
    (form : ∀ s, c.code.siteAt g.point = some s → s.form = .run) :
    (∃ xs, R.views g.point = .run xs ∧ xs.length = members.length ∧
      ∀ cell, (J.accOf .statements xs cell).isSome = decide (cell < cells.length)) ∧
    R.states g.point = (r.states fn i).withRow f.boundary := by
  obtain ⟨_, _, row⟩ := site.2.2.2.2
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  exact ⟨runViewAt (R := R) read site form, states g.point s fn i f b here node⟩

end

namespace ArgumentRuns.MemberBounds
open Kernel Kernel.CallProof

private def increment : FootAccess Nat :=
  { use := .opWrite 0 "add" true true, place := some 0 }

private def enabled : Nat → Option AccBy
  | 0 => some (.op "add")
  | _ => none

-- Both entries name the original binding. Only active accumulation
-- permits that comparison without a proof of separation.
example : pairOk (fun _ _ => .unproved) enabled increment increment = true := by decide
example : pairOk (fun _ _ => .unproved) (fun _ => none) increment increment = false := by decide
example : pairOk (fun _ _ => .unproved) enabled { increment with use := .write } increment = false := by decide
example : pairOk (fun _ _ => .proved) enabled { increment with use := .write } increment = true := by decide

private def oneCell : SiteView Nat := .loop { accesses := [increment] }

-- Cell zero only excludes additional images while it is active.
example : Physical.Ordinary oneCell 0 0 0 := fun _ _ _ _ _ => Nat.zero_le _
example : ¬ Physical.Ordinary oneCell 1 0 0 :=
  fun h => Nat.not_succ_le_self 0 (h increment (by simp [oneCell, SiteView.member]) rfl 0 rfl)

-- The position word can be redirected even on an active entry.
-- It must belong to the same selection as the value.
example {D : PlaceReading Nat} {r : List (CellPlaces × Place)} {x w dest : Place}
    (plain : ¬ CopyRoot x.root) (joint : D.found 0 0 x w)
    (word : Physical.Image r True w dest) :
    (Physical.reading oneCell 1 r D).found 0 0 x dest :=
  ⟨x, w, joint, .plain plain, word⟩

-- A hypothetical external write covered by this active entry cannot
-- supply the witness required for the physical comparison.
example {T : Type} [DecidableEq T] {J : Judges Nat} {r : LaunchReading SourcePt Nat T}
    {m : Machine SourcePt} {g : Frame SourcePt} {count : Nat} {cs : List Cell}
    {z : StrandId} {l : MemberKey} {d : Access} {x : Place}
    (active : (r.views g.point).acc J 0 = some (.op "add"))
    (entry : increment ∈ ((r.views g.point).member l.index).accesses)
    (selected : launchDenotes r m g l.index 0 x) (covers : x.covers d.place = true)
    (outside : ¬ OwnRoot z d.place.root) :
    ¬ WriterFacts J r m g count cs z l d := by
  intro W
  have no := W.ordinary outside entry (.inr ⟨0, x, rfl, selected, covers⟩)
    (fun _ _ _ _ _ _ sel => sel) increment.use
  simp [accumulatingPair, increment, Use.cell?, active] at no

#print axioms Kernel.CallProof.WriterFacts.ordinary
#print axioms Kernel.CallProof.RedirectInputs.writer

end ArgumentRuns.MemberBounds

namespace ArgumentRuns.MemberBounds
open Kernel Kernel.CallProof
open Probe.Calls (ent)

-- Only the length of the selected window (or a containing entry) suffices.
private def nestedWindow (s : RStep) := ent .reads "w" [.field "inner", s]

example : missingLength [ent .reads "w" [.measure "len"]] (nestedWindow (.part .last)) = some 1 := by decide
example : missingLength [ent .reads "w" [.field "inner", .measure "len"]] (nestedWindow (.page "i")) = none := by decide
example : missingLength [ent .writes "w" []] (nestedWindow (.part .next)) = none := by decide
example : missingLength [] (nestedWindow (.index "i")) = none := by decide
example : missingLength [] (nestedWindow (.range "i" "j")) = none := by decide

-- Even when argument substitution adds a prefix and renames offsets,
-- the same node contributes the length or a containing path.
example {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {f : Fn T K}
    {body : BodyView T} {i : Nat} {site : CallSite} {paths : List CodePath} {a : CodePath}
    (accepted : Accepted prog states) (node : (body.node i).callSite? = some site)
    (fn : prog.fn? site.callee = some f)
    (entry : nestedWindow (.page "i") ∈ f.boundary.row)
    (arg : f.boundary.argument site.args "w" = some (.ref paths)) (mem : a ∈ paths) :
    ∃ x ∈ nodeContributes prog body i, x.path.root = a.root ∧
      x.path.steps <+: (a.steps ++ [.field "inner", .measure "len"]) :=
  contribution_length accepted node fn entry arg mem (k := 1) (step := .page "i") rfl rfl

end ArgumentRuns.MemberBounds
