import Whitefoot.OwnProofs.CaptureOther
import Whitefoot.OwnProofs.CapturePending
import Whitefoot.OwnProofs.CaptureRenewal
import Whitefoot.OwnProofs.Continuing
import Fixtures.OwnershipCounterexamples

/-! # A continuing path through an inner backedge (REF-1)

The outer loop has just one backedge, the earlier arm of a branch
in the inner loop. The other arm reaches it via the inner backedge.
The alias s is formed once per outer iteration. -/

namespace NestedCaptures

open Kernel OwnFixture OwnCounter

def body (early : Bool) : Body T :=
  let jump := nd [.scopeExit [["s"]]] [] (some 1)
  let bind := nd [.formRef "r" (at_ "xs" [.index "Array<u64>" 7])] [if early then 5 else 4]
  let back := nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [] (some 2)
  { locals := [("xs", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own),
      ("again", "bool", .own), ("r", "u64", .ref), ("s", "u64", .ref)]
    syms := [(7, "i")]
    nodes := [
      nd [.init "xs" (.leaf (lit (.fullArray [u 2, u 3]))), .init "y" (.leaf (lit (u 4))),
          .init "i" (.leaf (lit (u 0))), .init "again" (.leaf (lit (bool false))),
          .formRef "r" (B "y")] [1],
      nd [.formRef "s" (via "r")] [2],
      nd [.branch (B "again")] (if early then [3, 4] else [5, 3])] ++
      if early then [jump, bind, back] else [bind, back, jump] }

example (early : Bool) (order : Continuing.Ordered (body early)) :
    reboundAt (body early) 2 ⊆ reboundAt (body early) 1 :=
  Continuing.rebound order (by cases early <;> decide) (by cases early <;> decide)

def lower (early : Bool) : Lowered :=
  { prog := [body early], nodeFacts := [((0, if early then 4 else 3), .ltLen 7 (B "xs"))] }
def loop := lower true
def sym : Sym := .header 2 "r" (.binding "xs") [.index] 0
def candidate := at_ "xs" [.index "Array<u64>" sym]

#eval expectEq "rebindings" (reboundAt (body true) 1, reboundAt (body true) 2) (["s", "r"], ["r"])
#eval expectEq "ownership" (rejectionsOf loop, premisesMissed loop) ([], [])
#guard programPremisesHold loop
#guard (analyzeBody cells (loop.pr 0) (body true)).converged

def keeps (j : Nat) : Bool := Id.run do
  let some (a, rb) := entryAt cells loop 0 j | return false
  return !rb.contains "s" && a.holders.any fun s =>
    s.name == "s" && s.invalid.isNone &&
      (s.targets.flatMap Loc.syms) == [.header 1 "r" (.binding "xs") [.index] 0]

#guard [2, 4, 5].all keeps

def point (n : Nat) (k : Nat) : Bool :=
  let m := (checkRun loop n).machine
  stepsAt m (· == (0, 2)) && m.store.root? (.binding ([], 0) "r") ==
    some (.ref ((Place.binding ([], 0) "xs").below [Layout.slots, k])) &&
    m.store.root? (.binding ([], 0) "s") == some (.ref (Place.binding ([], 0) "y")) &&
    descriptor m.store (Place.binding ([], 0) "xs") == some (2, 0, 2) &&
    match entryAt cells loop 0 2 with
    | none => false
    | some (a, rb) => rb.contains "r" && a.holders.any fun r =>
      r.name == "r" && r.invalid.isNone && r.targets == [.path (B "y"), .path candidate] &&
        holderSelected cells (fun _ => k) m.store ([], 0) r

#eval expectEq "arrivals" (point 6 0, point 10 1) (true, true)
#eval expectEq "edges" ([6, 7, 8, 9, 10].map fun n =>
  (rootFrame (checkRun loop n).machine).map fun (_, f) => (f.act, f.point))
  ([2, 4, 5, 2, 2].map fun j => some (([], 0), (0, j)))
#eval expectEq "prefix" (checkRun loop 11).findings []
#guard "r" ∈ reboundAt (body false) 1
#guard programPremisesHold (lower false)
#eval expectEq "same branch with its arms numbered the other way" (checkRun (lower false) 11).findings []

def xs := Place.binding oneAct "xs"
def slot (k : Nat) := xs.below [Layout.slots, k]

/-- The array's slot forces the index independently of the fixture's
choice of valuation. -/
theorem forces {a : AState T} {rb : List String} {v w : Valuation} {s : Store}
    {r : Holder T} {k : Nat} (mem : r ∈ a.holders) (ok : r.invalid = none)
    (name : r.name = "r") (rebound : "r" ∈ rb) (paths : r.targets = [.path (B "y"), .path candidate])
    (held : s.root? (.binding oneAct "r") = some (.ref (slot k)))
    (desc : descriptor s xs = some (2, 0, 2))
    (possible : holderSelected cells (fun _ => k) s oneAct r = true)
    (edge : CapturesCarried cells rb a v w s oneAct) : w sym = k := by
  have sel := (edge r mem ok).1 (name ▸ rebound) ⟨_, possible⟩
  simp only [holderSelected, name, held, Held.targets, Held.base, paths] at sel
  obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp sel
  have yes := (Bool.and_eq_true_iff.mp hit).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · have no : locSelects cells w s oneAct (.path (B "y")) [slot k] none = false := by rfl
    rw [no] at yes
    contradiction
  · have walk : concretize cells w s oneAct candidate = some (.one (slot (w sym))) := by
      change selStep cells w s (.one xs) (.index "Array<u64>" sym) = _
      rw [selStep, desc]
      rfl
    simp only [locSelects, walk, Sel.matchesCapture, Option.isNone_none, Bool.and_true,
      beq_iff_eq, List.cons.injEq, and_true] at yes
    have eq := congrArg Place.path yes
    change [Layout.slots, k] = [Layout.slots, w sym] at eq
    exact (List.cons.inj (List.cons.inj eq).2).1.symm

theorem stays {a : AState T} {rb : List String} {v w : Valuation} {s : Store}
    {g : Holder T} (mem : g ∈ a.holders) (ok : g.invalid = none) (fixed : g.name ∉ rb)
    {l : Loc T} (path : l ∈ g.targets) (usesSym : sym ∈ l.syms)
    (edge : CapturesCarried cells rb a v w s oneAct) : w sym = v sym :=
  ((edge g mem ok).2 fixed).1 l path sym usesSym

open CaptureFresh

#guard sourceShape (body true) && sourceShape (body false)
#guard compatible (body true) 4 [(7, 0), (7, 0)]
#guard !compatible (body true) 4 [(7, 0), (7, 1)]
#guard !compatible (body true) 5 [(7, 1)]

example (early : Bool) {a : AState T} {s : Holder T}
    (ha : (analyzeBody cells ((lower early).pr 0) (body early)).pass.ins[2]? = some (some a))
    (mem : s ∈ a.holders) (name : s.name = "s") :
    Clean sym s := by
  have ok : sourceShape (body early) = true := by cases early <;> decide
  exact at_input (header_origin ok "r" (.binding "xs") [.index] 0) ha mem
    (.inr (by rw [name]; cases early <;> decide))

/-- The loop may bind r again. Supplying occurrence 7
at its head cannot change any candidate of r or its aliases on arrival. -/
example {a : AState T} {h : Holder T} {l : Loc T}
    (ha : (analyzeBody cells ((lower true).pr 0) (body true)).pass.ins[2]? = some (some a))
    (mem : h ∈ a.holders) (target : l ∈ h.targets) (old : Valuation) :
    let next := CaptureFresh.renew 2 (fun _ => (none : Option (Loc T))) [(7, 1)] old
    next (.at 7) = 1 ∧ ∀ i ∈ l.syms, next i = old i := by
  have shape : sourceShape (body true) = true := by decide
  have comp : compatible (body true) 2 [(7, 1)] = true := by decide
  exact ⟨rfl, resumed shape ha comp old mem target⟩

#print axioms Kernel.CaptureArrival.Account.after_return
#print axioms Kernel.CaptureArrival.Account.continue_row
#print axioms Kernel.CaptureArrival.callee_account
#print axioms Kernel.CaptureArrival.Account.suspended

#print axioms Kernel.CaptureArrival.tracked_prefix

#print axioms Kernel.CaptureArrival.Landing.other

#print axioms Kernel.CaptureArrival.Continued.land
#print axioms Kernel.CaptureArrival.return_landings

#print axioms Kernel.CaptureArrival.Landing.started
#print axioms Kernel.CaptureArrival.turn_landings

#print axioms Kernel.CaptureArrival.Landing.pending

#print axioms Kernel.CaptureArrival.Landing.delivery

#print axioms Kernel.CaptureArrival.pending_landings

end NestedCaptures
