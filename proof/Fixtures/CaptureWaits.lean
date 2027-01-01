import Fixtures.ArrivalValues
import Fixtures.FrameReads
import Fixtures.OwnershipStrands
import Fixtures.OwnershipAtomic
import Fixtures.OwnershipHostTesting
import Whitefoot.OwnProofs.CaptureFinalEdge
import Whitefoot.OwnProofs.CaptureBound
import Whitefoot.OwnProofs.CaptureDelayed
import Whitefoot.OwnProofs.CaptureCut
import Whitefoot.OwnProofs.CaptureHostEdits
import Whitefoot.OwnProofs.CaptureHostNow
import Whitefoot.OwnProofs.CaptureHostTurns
import Whitefoot.OwnProofs.CaptureImmediate
import Whitefoot.OwnProofs.CaptureJoinResults
import Whitefoot.OwnProofs.CaptureLocal
import Whitefoot.OwnProofs.CaptureResume
import Whitefoot.OwnProofs.CaptureStart
import Whitefoot.OwnProofs.CaptureTail
import Whitefoot.OwnProofs.CaptureWaitBindings
import Whitefoot.OwnProofs.CaptureWaitInput
import Whitefoot.OwnProofs.CaptureWaitTurns

/-! # The turns that deliver the captured paths -/

namespace CaptureWaits

open Kernel OwnFixture

/-- The child has not run when the parent reaches the join. The join
writes the binding that already has a reference, then the parent uses it. -/
private def joined (code : Lowered) : Option (Pt × Pt × Bool × Bool) := do
  let init ← stepBy code {} (Machine.start code) []
  let bound ← stepBy code {} init []
  let started ← stepBy code {} bound []
  let waiting ← stepBy code {} started []
  let (st, f) ← rootFrame waiting
  let .joining [child] [] dest := st.mode | none
  guard (stepBy code {} waiting []).isNone
  let done ← stepBy code {} waiting child
  let (_, g) ← rootFrame done
  guard (g.act == f.act && g.point == f.point)
  let resumed ← stepBy code {} done []
  let (_, h) ← rootFrame resumed
  guard (h.act == f.act && h.point == dest)
  let r := Root.binding f.act "r"
  let x := Root.binding f.act "x"
  return (f.point, h.point, bound.store.root? r == some (.ref (Place.binding f.act "x")) &&
    resumed.store.root? r == bound.store.root? r, done.store.root? x == some (.owned (u 1)) &&
    resumed.store.root? x == some (.owned (u 3)))

#guard joined f6 == some ((0, 3), (0, 4), true, true)

-- A different successor can execute with exactly the same result write.
#guard joined (patched f6 (0, 3) fun
    | .joinOne d _ => .joinOne d (0, 5)
    | c => c) == some ((0, 3), (0, 5), true, true)

private def acquisition : Option Bool := do
  let m ← stepBy movedHandle {} (Machine.start movedHandle) []
  let waiting ← stepBy movedHandle {} m []
  let (st, f) ← rootFrame waiting
  let .atomic o _ [] dest := st.mode | none
  let n ← stepBy movedHandle {} waiting []
  let (t, g) ← rootFrame n
  let r := Root.binding f.act "v"
  return f.point == (0, 1) && dest == (0, 2) && g.point == dest && g.act == f.act &&
    t.holding.contains o && waiting.store.root? r == some (.ref ⟨.state o, []⟩) &&
    n.store.root? r == waiting.store.root? r

#guard acquisition == some true

/-- The false observation blocks until the other child claims the word.
The reset, new read and acquisition are three separate turns. -/
private def guardRetry : Option Bool := do
  let code := Probe.FrameReads.claimedByAnother
  let env := Env.unordered {}
  let entered ← Probe.ConcurrencyLemmas.afterSources code env
    (Probe.FrameReads.started ++ [.strand [1]])
  let child ← entered.strand? [1]
  let .atomic o _ [] dest := child.mode | none
  let someFrame ← child.frames.head?
  let observed ← stepAt code env entered (.strand [1])
  guard (stepAt code env observed (.strand [1])).isNone
  let changed ← stepAt code env observed (.strand [0])
  let reset ← stepAt code env changed (.strand [1])
  let again ← reset.strand? [1]
  let .atomic other _ [] saved := again.mode | none
  let waiting ← again.frames.head?
  let reread ← stepAt code env reset (.strand [1])
  let ready ← reread.strand? [1]
  let .atomic _ _ [(_, count)] point := ready.mode | none
  let acquired ← stepAt code env reread (.strand [1])
  let done ← acquired.strand? [1]
  let .run := done.mode | none
  let last ← done.frames.head?
  return other == o && saved == dest && point == dest && count == 1 &&
    waiting.act == someFrame.act && waiting.point == someFrame.point &&
    last.act == someFrame.act && last.point == dest && done.holding.contains o

#guard guardRetry == some true

private def production (code : Lowered) : Option (Bool × Bool × Bool) := do
  let m ← stepBy code OwnHost.nine (Machine.start code) []
  let m ← stepBy code OwnHost.nine m []
  let m ← stepBy code OwnHost.nine m []
  let waiting ← stepBy code OwnHost.nine m []
  let (_, f) ← rootFrame waiting
  guard (stepBy code OwnHost.nine waiting []).isNone
  let produced ← stepAt code OwnHost.nine waiting (.host [])
  let resumed ← stepBy code OwnHost.nine produced []
  let (_, g) ← rootFrame resumed
  guard (f.point == (0, 4) && g.point == f.point && g.act == f.act)
  let has := fun (m : Machine Pt) x v => m.store.root? (.binding f.act x) == some (.owned (u v))
  return (has produced "out" 9, has produced "other" 0,
    has produced "got" 0 && has resumed "got" 3)

#guard production (OwnHost.calls true) == some (true, true, true)
#guard production (OwnHost.callWith true (OwnHost.writesTo fun _ =>
  [Place.binding ([], 0) "other"])) == some (false, false, true)

private def endsHere : Option Bool := do
  let code := OwnHost.ends true
  let m ← stepBy code OwnHost.nine (Machine.start code) []
  let n ← stepBy code OwnHost.nine m []
  let (_, f) ← rootFrame m
  let (_, g) ← rootFrame n
  return m.ended.isNone && n.ended.isSome && f.point == (0, 1) &&
    g.point == f.point && g.act == f.act

#guard endsHere == some true

/-- Even a symbol unused in the current row cannot be renewed in a
continuously suspended frame. The two different proposals are those of
the first two callee turns in ArrivalValues.WaitingValues.throughCall. -/
example {own : Realized Lowered Pt T} {ms : Nat → Machine Pt} {ss : Nat → StepSource}
    {i : Nat} {a : ActId} {v w : Valuation} {entry origin : Holder T → Loc T → Prop}
    (before : a ∈ CapturePrefix.waitingActs (ms i))
    (after : a ∈ CapturePrefix.waitingActs (ms (i+1)))
    (old : v (.at 99) = 11) (changed : w (.at 99) = 18) :
    ¬ CaptureArrival.TurnLanding own ms ss i a v entry [] w origin := by
  intro land
  rw [land.waiting before after, old] at changed
  contradiction

private def reboundRange : Holder T := { name := "r", targets := [.path HeaderIdentity.range] }

/-- A terminal head with a rebound range. The witnesses for the two
antecedents need not be the same. Both conclusions use one assignment. -/
theorem finalRange (old : Valuation) (s : Store) (rt : Root → Option T) (act : ActId)
    (selected : ∃ w, holderSelected cells w s act reboundRange = true)
    (located : ∃ w, holderLocated cells w s rt act reboundRange = true) :
    ∃ v, holderSelected cells v s act reboundRange = true ∧
      holderLocated cells v s rt act reboundRange = true := by
  let a : AState T := { holders := [reboundRange] }
  have unique : ∀ x ∈ a.holders, ∀ y ∈ a.holders, x.name = y.name → x = y := by
    intro x hx y hy _
    exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm
  have named : ∀ g ∈ a.holders, g.invalid = none → g.name ∈ ["r"] →
      ∀ l ∈ g.targets, ∀ i ∈ l.known.steps.flatMap StepR.syms,
        ∃ r p e, i = .header 2 g.name r p e := by
    intro g hg _ _ l hl i hi
    have eq : g = reboundRange := List.mem_singleton.mp hg
    subst g
    have path : l = .path HeaderIdentity.range := List.mem_singleton.mp hl
    subst l
    change i ∈ [HeaderIdentity.identity 0, HeaderIdentity.identity 1] at hi
    rcases List.mem_cons.mp hi with rfl | last
    · exact ⟨.binding "xs", [.range], 0, rfl⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨.binding "xs", [.range], 1, rfl⟩
  have plain : ∀ g ∈ a.holders, ∀ l ∈ g.targets, l.handlePart = none := by
    intro g hg l hl
    have eq : g = reboundRange := List.mem_singleton.mp hg
    subst g
    have path : l = .path HeaderIdentity.range := List.mem_singleton.mp hl
    subst l
    rfl
  obtain ⟨v, carry, layout⟩ := CaptureArrival.terminal_captures cells ({} : Body T) a old s rt act 2 ["r"]
    unique plain named (by
      intro _ _ g hg fixed
      have eq : g = reboundRange := List.mem_singleton.mp hg
      subst g
      exact (fixed List.mem_cons_self).elim)
  exact ⟨v, (carry reboundRange List.mem_cons_self rfl).1 List.mem_cons_self selected,
    (layout reboundRange List.mem_cons_self rfl List.mem_cons_self).1
      (by rw [show ({} : Body T).isRef reboundRange.name = false from rfl, Bool.and_false]) located⟩

-- An empty range keeps its start, so one that starts elsewhere witnesses neither premise.
private def startsAt (n : Nat) : Bool × Bool :=
  (holderSelected cells (ArrivalValues.emptyAt n) (ArrivalValues.emptyStore 0) ArrivalValues.a reboundRange,
    holderLocated cells (ArrivalValues.emptyAt n) (ArrivalValues.emptyStore 0)
      (fun r => if r == ArrivalValues.xs.root then some "Array<u64>" else none) ArrivalValues.a reboundRange)

#guard startsAt 0 == (true, true)
#guard startsAt 1 == (false, false)

#print axioms finalRange
#print axioms Kernel.CaptureArrival.Chosen.finish
#print axioms Kernel.CaptureArrival.delivery_of_row
#print axioms Kernel.CaptureArrival.Delivery.kept
#print axioms Kernel.CaptureArrival.Delivery.bound
#print axioms Kernel.CaptureArrival.enter_wait
#print axioms Kernel.CaptureArrival.WaitingOn.join_delivery
#print axioms Kernel.CaptureArrival.WaitingOn.atomic_delivery
#print axioms Kernel.CaptureArrival.WaitingOn.accounts
#print axioms Kernel.CaptureArrival.WaitingOn.resume_stack
#print axioms Kernel.CaptureArrival.WaitingOn.keep
#print axioms Kernel.CaptureArrival.WaitingOn.keep_caller
#print axioms Kernel.CaptureArrival.WaitingOn.extend
#print axioms Kernel.CaptureArrival.Chosen.extend_turn
#print axioms Kernel.CaptureArrival.HostEdits.paths
#print axioms Kernel.CaptureArrival.HostEdits.delivery
#print axioms Kernel.CaptureArrival.host_production
#print axioms Kernel.CaptureArrival.host_resume
#print axioms Kernel.CaptureArrival.host_landings
#print axioms Kernel.CaptureArrival.host_now
#print axioms Kernel.CaptureArrival.host_frames
#print axioms Kernel.CaptureArrival.tail_frames
#print axioms Kernel.CaptureArrival.start_landings
#print axioms Kernel.CaptureArrival.input_edit
#print axioms Kernel.CaptureArrival.share_edit
#print axioms Kernel.CaptureArrival.close_edit
#print axioms Kernel.CaptureArrival.create_edit
#print axioms Kernel.CaptureArrival.LocalEdit.frames
#print axioms Kernel.CaptureArrival.Direct.landings
#print axioms Kernel.CaptureArrival.Continuing.install
#print axioms Kernel.CaptureArrival.Continuing.row
#print axioms Kernel.CaptureArrival.Continuing.waiting
#print axioms Kernel.CaptureArrival.WaitingOn.intervening
#print axioms Kernel.CaptureArrival.WaitingOn.saved_at_next
#print axioms Kernel.CaptureArrival.Chosen.advance_or_finish

end CaptureWaits
