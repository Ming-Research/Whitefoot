import Fixtures.OwnershipCases
import Fixtures.Provisional
import Whitefoot.Safety
import Whitefoot.OwnProofs.HandlesAtEnd

/-!
# Entries that receive arguments (PROG-3)

Programs whose entry has parameters, run from starts that bind them
(`EntryStart`): one reads a number, one reads and writes the storage of the
entry's caller, and four show where the handles of a start end or stay. Then
starts no caller establishes, each of which `EntryStart.Formed` refuses, and
the conformance case whose `main` takes two `Args`, which `lake exe runs`
reads from its source (`labelRepeatedProblems`).
-/

namespace OwnFixture.EntryArguments

open Kernel

/-- The machine a run ends at, from a start, in at most `fuel` steps. -/
def runTo {C P : Type} [Code C P] (c : C) : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m => if m.ended.isSome then m else
    match pick c {} m with
    | some m' => runTo c n m'
    | none => m

/-- The run of lowered code whose entry receives `s`. -/
def ran (L : Lowered) (s : EntryStart) : Machine Pt := runTo L 100 (startWith L s)

/-- A binding of the entry's caller. -/
def lent (x : String) : Place := ⟨.binding ([], 0) x, []⟩

/-- The arguments that pass parameter `r` a reference to `q`: the parameter's
and the binding that keeps what it was passed. -/
def passes (r : String) (q : Place) : List (String × Held) := [(r, .ref q), (entryName r, .ref q)]

/-- `s` with its reference argument selecting `q`. -/
def aimedAt (q : Place) (s : EntryStart) : EntryStart := { s with args := passes "r" q }

/-- A shared object of state type `t` with `n` handles, whose state is `v`. -/
def object (t : T) (n : Nat) (v : Owned) : StartObject := ⟨.shared, n, v, releaseWalk cells t⟩

/-! ## Reading an argument, and storage of the caller -/

/-- `main(x: u8)` returns the status `x`. -/
def readsNumber : Lowered :=
  { prog := [{ params := [("x", "u8", .own)], nodes := [nd [.ret (some (.agg false 0 [bare (B "x")])) none] []] }] }

def number (n : Nat) : EntryStart := { args := [("x", .owned (.int 8 false n))] }

#guard (startWith readsNumber (number 7)).store.root? (.binding ([], 0) "x") == some (.owned (.int 8 false 7))
#guard exitOf (ran readsNumber (number 7)) == some 7
#guard exitOf (ran readsNumber (number 3)) == some 3
-- From the start that binds nothing the same code stops at its first read.
#guard (ran readsNumber {}).ended.isNone

/-- `main(r: &u8)` copies what `r` selects, writes 9 there and returns the
status it copied. -/
def writesThrough : Lowered :=
  { prog := [{
      params := [("r", "u8", .ref)], locals := [("y", "u8", .own)], row := [rowReads "r", rowWrites "r"],
      nodes := [
        nd [.init "y" (.leaf (bare (via "r")))] [1],
        nd [.assign (via "r") (.leaf (lit (.int 8 false 9)))] [2],
        nd [.ret (some (.agg false 0 [bare (B "y")])) none] []] }] }

def oneByte : EntryStart := { args := passes "r" (lent "k"), caller := [("k", .int 8 false 4)] }

#guard oneByte.act == ([], 1)
#guard exitOf (ran writesThrough oneByte) == some 4
#guard (ran writesThrough oneByte).store.root? (lent "k").root == some (.owned (.int 8 false 9))
-- The start records the binding, so the reference is valid [REF-1].
#guard refValid (startWith writesThrough oneByte).trace (.binding ([], 1) "r")

/-! ## The handles of a start -/

/-- The clause of `ReleasedExactlyOnce` on a run's end (`endedOrKept`), over
every object, and how many handles of each of the first two objects ended. -/
def handlesOf (L : Lowered) (s : EntryStart) : Bool × List Nat :=
  let m := ran L s
  (m.ended.isSome && endedOrKept m.trace m.store (m.objects.map (·.1)) s,
    [([], 0), ([], 1)].map (handlesEnded m.trace))

/-- `main(h: Shared)` returns, which releases its handle. -/
def releasesHandle : Lowered :=
  { prog := [{ params := [("h", "Shared", .own)], nodes := [nd [retStatus 0] []] }] }

def oneHandle : EntryStart :=
  { args := [("h", .owned (.handle ([], 0)))], objects := [object "u64" 1 (u 5)] }

#guard exitOf (ran releasesHandle oneHandle) == some 0
#guard handlesOf releasesHandle oneHandle == (true, [1, 0])
#guard ((ran releasesHandle oneHandle).store.root? (.state ([], 0))).isNone

/-- `main(r: &Shared)` returns: the handle is its caller's. -/
def leavesHandle : Lowered :=
  { prog := [{ params := [("r", "Shared", .ref)], nodes := [nd [retStatus 0] []] }] }

def lentHandle : EntryStart :=
  { args := passes "r" (lent "k"), caller := [("k", .handle ([], 0))], objects := [object "u64" 1 (u 5)] }

#guard exitOf (ran leavesHandle lentHandle) == some 0
#guard handlesOf leavesHandle lentHandle == (true, [0, 0])
#guard lentHandle.callerHandles (ran leavesHandle lentHandle).store == [([], 0)]

/-- `main(r: &Shared)` stores a new handle where `r` points, which displaces
and releases the caller's. -/
def storesHandle : Lowered :=
  { prog := [{
      params := [("r", "Shared", .ref)], locals := [("n", "Shared", .own)], row := [rowWrites "r"],
      nodes := [
        nd [.share "n" (.leaf (lit (u 6))) "u64"] [1],
        nd [.assign (via "r") (.leaf (mv (B "n")))] [2],
        nd [retStatus 0] []] }] }

#guard exitOf (ran storesHandle lentHandle) == some 0
#guard handlesOf storesHandle lentHandle == (true, [1, 0])
#guard lentHandle.callerHandles (ran storesHandle lentHandle).store == [([], 1)]

-- The clause fails on a store that holds the handle outside the caller's
-- reach, and on one where no value holds it.
#guard (let m := ran leavesHandle lentHandle
        let moved := fun (r : Root) => ((m.store.setRoot (lent "k").root none).setRoot r
          (some (.owned (.handle ([], 0)))))
        let clause := fun (s : Store) => endedOrKept m.trace s [([], 0)] lentHandle
        clause m.store && !clause (moved (.binding ([], 1) "z")) &&
          !clause (m.store.setRoot (lent "k").root none))

/-! ## The start is one a caller establishes, and what is not -/

/-- Every place `lentHandle`'s argument selects is its caller's binding, and
its object's one handle is the one that binding holds. -/
theorem lentHandle_formed : lentHandle.Formed where
  args := by decide
  caller := by decide
  refs := by
    intro a mem p hp
    have eq : p = lent "k" := by
      simp only [lentHandle, passes, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> simpa [Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] using hp
    subst eq
    exact ⟨rfl, by decide⟩
  known := by
    intro o mem
    have eq : o = ([], 0) := by
      simpa [lentHandle, passes, EntryStart.handles, Held.handleList, object, u, Owned.handles] using mem
    exact ⟨0, eq, by decide⟩
  counted := by
    intro i x get
    match i, get with
    | 0, get =>
      cases get
      decide
    | i + 1, get => simp [lentHandle] at get

/-- A place a reference argument selects lies under a root it may reach. -/
theorem Refused.of_target {s : EntryStart} {r : String} {q : Place} (mem : (r, Held.ref q) ∈ s.args)
    (away : ¬ s.admits q.root) : ¬ s.Formed :=
  fun f => away (f.refs _ mem q (.inl (by simp [Held.targets])))

-- Two bindings of the caller of one name.
example : ¬ ({ lentHandle with caller := [("k", .handle ([], 0)), ("k", .unit)] } : EntryStart).Formed :=
  fun f => absurd f.caller (by decide)

-- A reference into the entry's own activation.
example : ¬ (aimedAt ⟨.binding ([], 1) "r", []⟩ lentHandle).Formed :=
  Refused.of_target List.mem_cons_self fun h => absurd h.1 (by decide)

-- A reference into the activation of a context the entry starts later.
example : ¬ (aimedAt ⟨.binding ([0], 0) "k", []⟩ lentHandle).Formed :=
  Refused.of_target List.mem_cons_self fun h => absurd h.1 (by decide)

-- A reference into a shared object's state.
example : ¬ (aimedAt ⟨.state ([], 0), []⟩ lentHandle).Formed :=
  Refused.of_target List.mem_cons_self fun h => h

-- An object no handle names, and one that counts a handle too many.
example : ¬ ({ objects := [object "u64" 0 (u 5)] } : EntryStart).Formed :=
  fun f => absurd (f.counted 0 _ rfl).2 (by decide)
example : ¬ ({ oneHandle with objects := [object "u64" 2 (u 5)] } : EntryStart).Formed :=
  fun f => absurd (f.counted 0 _ rfl).1 (by decide)

-- A handle that names no object of the start.
example : ¬ ({ args := [("h", .owned (.handle ([], 0)))] } : EntryStart).Formed := by
  intro f
  obtain ⟨_, _, lt⟩ := f.known ([], 0) (by decide)
  exact absurd lt (Nat.not_lt_zero _)

/-! ## The conformance case whose entry takes two `Args` -/

/-- Why the case `reject-sysentry-label-repeated` does not run from its
source with both parameters bound to a normal end, if it does not. The model
gives a value of the opaque type `Args` no parts. -/
def labelRepeatedProblems (text : String) : List String :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let code := Fixture.codeOf (readSource tree)
    let start : EntryStart := { args := [("args", .owned .unit), ("again", .owned .unit)] }
    let m : Machine SourcePt := startWith code start
    let bound := ["args", "again"].all fun x => m.store.root? (.binding start.act x) == some (.owned .unit)
    let status := match (runTo code 200 m).ended with
      | some (.owned (.agg _ _ (.full (.int _ _ n) .nil))) => some n
      | _ => none
    (if bound then [] else ["reject-sysentry-label-repeated: a parameter holds no value at the start"]) ++
      (if status == some 0 then [] else ["reject-sysentry-label-repeated: the run does not end with status 0"])
  | _ => ["reject-sysentry-label-repeated: part L2's syntactic stages reject its source"]

end OwnFixture.EntryArguments
