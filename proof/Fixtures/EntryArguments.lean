import Fixtures.OwnershipCases
import Fixtures.ComparedCalls
import Whitefoot.StateRows
import Fixtures.FragmentRelations
import Whitefoot.Safety
import Whitefoot.TypeProof.Segments
import Whitefoot.ViewsAgree

/-!
# Entries that receive arguments (PROG-3)

Programs whose entry has parameters, run from starts that bind them
(`EntryStart`): one reads a number, one reads and writes the storage of the
entry's caller, and four show where the handles of a start end or stay. Then
starts no caller establishes, each of which `EntryStart.Formed` or the typing
of `StartFormed` refuses, and the conformance case whose `main` takes two `Args`, which `lake exe runs`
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
and the binding that keeps what it was passed. Later value parameters
precede the saved reference. -/
def passes (r : String) (q : Place) (values : List (String × Held) := []) : List (String × Held) :=
  (r, .ref q) :: (values ++ [(entryName r, .ref q)])

/-- `s` with its reference argument selecting `q`. -/
def aimedAt (q : Place) (s : EntryStart) : EntryStart := { s with args := passes "r" q }

/-- A shared object of state type `t` with `n` handles, whose state is `v`. -/
def object (t : T) (n : Nat) (v : Owned) : StartObject := ⟨.shared, n, v, releaseWalk cells t⟩

/-! ## Reading an argument, and storage of the caller -/

/-- `main(x: u8)` returns the status `x`. -/
def readsNumber : Lowered :=
  { prog := [{ params := [("x", "u8", .own)], nodes := [nd [.ret [.agg false 0 [bare (B "x")]] none] []] }] }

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
        nd [.ret [.agg false 0 [bare (B "y")]] none] []] }] }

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
  (m.ended.isSome && endedOrKept m.trace m.store (m.objects.map (·.1)) s (returnedHandles m.ended),
    [([], 0), ([], 1)].map (handlesEnded m.trace))

/-- `main(h: Shared)` releases its handle and returns. -/
def releasesHandle : Lowered :=
  { prog := [{ params := [("h", "Shared", .own)], nodes := [nd [.scopeExit [["h"]]] [1], nd [retStatus 0] []] }] }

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
        nd [.assign (via "r") (.leaf (mv (B "n"))), .scopeExit []] [2],
        nd [retStatus 0] []] }] }

#guard exitOf (ran storesHandle lentHandle) == some 0
#guard handlesOf storesHandle lentHandle == (true, [1, 0])
#guard lentHandle.callerHandles (ran storesHandle lentHandle).store == [([], 1)]

-- The clause fails on a store that holds the handle outside the caller's
-- reach, and on one where no value holds it.
#guard (let m := ran leavesHandle lentHandle
        let moved := fun (r : Root) => ((m.store.setRoot (lent "k").root none).setRoot r
          (some (.owned (.handle ([], 0)))))
        let clause := fun (s : Store) => endedOrKept m.trace s [([], 0)] lentHandle (returnedHandles m.ended)
        clause m.store && !clause (moved (.binding ([], 1) "z")) &&
          !clause (m.store.setRoot (lent "k").root none))

/-! ## The start is one a caller establishes, and what is not -/

/-- Whether a root is one a reference argument may reach, decided. -/
def admitted (s : EntryStart) : Root → Bool
  | .binding a x => decide (a = ([], 0)) && decide (x ∈ s.caller.map (·.1))
  | .constant _ => true
  | .frozen (c, i) => decide (c = []) && (s.objects[i]?).any fun x => decide (x.kind = .frozen)
  | _ => false

/-- `EntryStart.Formed`, decided. -/
def formedCheck (s : EntryStart) : Bool :=
  decide (s.args.map (·.1)).Nodup && decide (s.caller.map (·.1)).Nodup &&
    s.args.all (fun a => (a.2.targets.getD [] ++ a.2.support.places).all fun p => admitted s p.root) &&
    s.handles.all (fun o => decide (o.1 = []) && decide (o.2 < s.objects.length)) &&
    s.objects.zipIdx.all fun x => decide (x.1.handles = s.handles.count ([], x.2)) && decide (0 < x.1.handles)

theorem formed_of_check {s : EntryStart} (check : formedCheck s = true) : s.Formed := by
  unfold formedCheck at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨args, caller⟩, refs⟩, known⟩, counted⟩ := check
  refine ⟨of_decide_eq_true args, of_decide_eq_true caller, ?_, ?_, ?_⟩
  · intro a mem p hp
    have here := List.all_eq_true.mp (List.all_eq_true.mp refs a mem) p (List.mem_append.mpr hp)
    cases root : p.root with
    | binding act x =>
      rw [root] at here
      simp only [admitted, Bool.and_eq_true, decide_eq_true_eq] at here
      exact here
    | constant => exact True.intro
    | frozen o =>
      obtain ⟨c, i⟩ := o
      rw [root] at here
      simp only [admitted, Bool.and_eq_true, decide_eq_true_eq] at here
      obtain ⟨rfl, kind⟩ := here
      obtain ⟨x, get, kind⟩ := (Option.any_eq_true _ _).mp kind
      exact ⟨i, x, rfl, get, of_decide_eq_true kind⟩
    | state => rw [root] at here; cases here
    | word => rw [root] at here; cases here
  · intro o mem
    have here := List.all_eq_true.mp known o mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at here
    obtain ⟨c, i⟩ := o
    exact ⟨i, by rw [show c = [] from here.1], here.2⟩
  · intro i x get
    have here := List.all_eq_true.mp counted (x, i) (List.mk_mem_zipIdx_iff_getElem?.mpr get)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at here
    exact here

theorem lentHandle_formed : lentHandle.Formed := formed_of_check (by decide +kernel)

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

/-! ## What the entry receives is of its types

`StartFormed` holds of a start that passes a handle of a shared object, and
refuses each start below, all of which `EntryStart.Formed` admits. -/

/-- The one parameter of `releasesHandle`. -/
theorem oneHandle_param {x : String} {t : T} {mode : BindMode}
    (param : (x, t, mode) ∈ (releasesHandle.prog.getD 0 {}).params) : x = "h" ∧ t = "Shared" ∧ mode = .own := by
  have param : (x, t, mode) ∈ [("h", ("Shared" : T), BindMode.own)] := param
  simpa using param

/-- A `u64` object, a handle of it, and a value parameter that takes it. -/
theorem oneHandle_startFormed : StartFormed cells releasesHandle.prog[0]? oneHandle where
  formed := formed_of_check (by decide +kernel)
  kept := by
    intro b body x t h param
    obtain rfl := Option.some.inj body
    exact absurd (oneHandle_param param).2.2 (by decide)
  typed := ⟨fun _ => "u64", fun _ => "u64",
    { objects := by
        intro i x get
        have get : [object "u64" 1 (u 5)][i]? = some x := get
        match i, get with
        | 0, get =>
          cases get
          exact ⟨by decide +kernel, rfl⟩
        | i + 1, get => simp at get
      caller := fun _ _ h => by cases h
      args := by
        intro b body x t param
        obtain rfl := Option.some.inj body
        have param : (x, t, BindMode.own) ∈ [("h", ("Shared" : T), BindMode.own)] := param
        have eq := List.mem_singleton.mp param
        simp only [Prod.mk.injEq, and_true] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact ⟨.handle ([], 0), List.mem_cons_self, by decide +kernel⟩
      refs := by
        intro b body x t param
        obtain rfl := Option.some.inj body
        exact absurd (oneHandle_param param).2.2 (by decide) }, trivial⟩

/-- An object whose release ends a handle its `u64` does not hold. -/
def strayWalk : EntryStart :=
  { oneHandle with objects := [{ object "u64" 1 (u 5) with walk := fun _ => [([], 0)] }] }
theorem strayWalk_formed : strayWalk.Formed := formed_of_check (by decide +kernel)
example : ¬ StartFormed cells releasesHandle.prog[0]? strayWalk := by
  intro ⟨_, _, _, objectTy, typed, _⟩
  have here := congrFun (typed.objects 0 _ rfl).2 (u 5)
  simp [releaseWalk, walkF, u] at here
-- The release of the object stops the machine.
#guard (ran releasesHandle strayWalk).ended.isNone

/-- `main(h: Shared<Outer>)` reads the second field of the state. -/
def readsState : Lowered :=
  { prog := [{
      params := [("h", "Shared<Outer>", .own)], locals := [("v", "Outer", .ref), ("x", "u64", .own)],
      nodes := [
        nd [.atomicBegin "v" (B "h") {}] [1],
        nd [.init "x" (.leaf (bare (via "v" [.field 1]))), .scopeExit []] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"]]] [4],
        nd [.scopeExit [["h", "x"]]] [5],
        nd [retStatus 0] []] }] }

/-- A handle of an object whose state is `v`, a value of type `t`. -/
def oneState (t : T) (v : Owned) : EntryStart := { oneHandle with objects := [object t 1 v] }

#guard exitOf (ran readsState (oneState "Outer" (strct [strct [u 1], u 2]))) == some 0
-- An object whose state is a number stops the machine at the read.
#guard (ran readsState (oneState "u64" (u 5))).ended.isNone

/-- The one argument of these starts. -/
theorem oneState_arg {t : T} {w v : Owned} (mem : ("h", Held.owned v) ∈ (oneState t w).args) :
    v = .handle ([], 0) := by
  have mem : ("h", Held.owned v) ∈ [("h", Held.owned (.handle ([], 0)))] := mem
  simpa using mem

theorem numberState_formed : (oneState "u64" (u 5)).Formed := formed_of_check (by decide +kernel)
-- An object whose state is of another type than its handle names.
example : ¬ StartFormed cells readsState.prog[0]? (oneState "u64" (u 5)) := by
  intro ⟨_, _, _, objectTy, typed, _⟩
  obtain ⟨v, mem, arg⟩ := typed.args _ rfl "h" "Shared<Outer>" List.mem_cons_self
  obtain rfl := oneState_arg mem
  have names := startValue_shared arg (x := object "u64" 1 (u 5)) rfl rfl
  have state : cells.state "Shared<Outer>" = some "Outer" := by decide +kernel
  have eq : objectTy 0 = "Outer" := Option.some.inj (names.symm.trans state)
  have fits : fitsTy cells (objectTy 0) (u 5) = true := startValue_fits (typed.objects 0 _ rfl).1
  rw [eq] at fits
  exact absurd fits (by decide +kernel)

theorem unitState_formed : (oneState "u64" .unit).Formed := formed_of_check (by decide +kernel)
-- The same where both types are primitive.
#guard !fitsTy cells "u64" .unit
example : ¬ StartFormed cells releasesHandle.prog[0]? (oneState "u64" .unit) := by
  intro ⟨_, _, _, objectTy, typed, _⟩
  obtain ⟨v, mem, arg⟩ := typed.args _ rfl "h" "Shared" List.mem_cons_self
  obtain rfl := oneState_arg mem
  have names := startValue_shared arg (x := object "u64" 1 .unit) rfl rfl
  have state : cells.state "Shared" = some "u64" := by decide +kernel
  have eq : objectTy 0 = "u64" := Option.some.inj (names.symm.trans state)
  have value : startValue cells (oneState "u64" .unit).objects objectTy (objectTy 0) .unit = true :=
    (typed.objects 0 _ rfl).1
  have fits := startValue_fits value
  rw [eq] at fits
  exact absurd fits (by decide +kernel)

-- A binding of the caller under a name the machine gives its own.
def machineNamed : EntryStart :=
  { args := passes "r" (lent "$k"), caller := [("$k", .int 8 false 4)] }
theorem machineNamed_formed : machineNamed.Formed := formed_of_check (by decide +kernel)
example : ¬ StartFormed cells writesThrough.prog[0]? machineNamed := by
  intro ⟨_, _, _, _, typed, _⟩
  exact absurd (typed.caller "$k" _ List.mem_cons_self).2.1 (by decide +kernel)

-- The same under the name of a temporary that no reference is formed of.
def temporaryNamed : EntryStart :=
  { args := passes "r" (lent "#result"), caller := [("#result", .int 8 false 4)] }
theorem temporaryNamed_formed : temporaryNamed.Formed := formed_of_check (by decide +kernel)
example : ¬ StartFormed cells writesThrough.prog[0]? temporaryNamed := by
  intro ⟨_, _, _, _, typed, _⟩
  exact (typed.caller "#result" _ List.mem_cons_self).2.2.apart "#result" (by decide +kernel) (List.prefix_refl _)

-- A `u64` for a `u8` parameter.
def wideNumber : EntryStart := { args := [("x", .owned (u 7))] }
theorem wideNumber_formed : wideNumber.Formed := formed_of_check (by decide +kernel)
example : ¬ StartFormed cells readsNumber.prog[0]? wideNumber := by
  intro ⟨_, _, _, _, typed, _⟩
  obtain ⟨v, mem, arg⟩ := typed.args _ rfl "x" "u8" List.mem_cons_self
  have mem : ("x", Held.owned v) ∈ [("x", Held.owned (u 7))] := mem
  obtain rfl : v = u 7 := by simpa using mem
  exact absurd (startValue_fits arg) (by decide +kernel)

/-- `main(r: Ring<u64>)` reads the ring's first element as the construct
table's rows read it, from its head and capacity. -/
def readsRing : Lowered :=
  { prog := [{ params := [("r", "Ring<u64>", .own)], nodes := [nd [.scopeExit [["r"]]] [1], nd [retStatus 0] []] }],
    patch := [((0, 0), fun _ => withSlot (subscriptOf "Ring<u64>") (Place.binding ([], 0) "r") 0 fun q =>
      .read q fun _ => .finish (.goto (0, 1)))] }

/-- A ring of capacity 2 that holds one element, with the given head. -/
def ringAt (head : Owned) : Owned :=
  .agg false 0 (.full (u 1) (.full (u 2) (.full head
    (.full (.agg false 0 (Parts.ofList [some (u 5), none])) .nil))))

def oneRing (head : Owned) : EntryStart := { args := [("r", .owned (ringAt head))] }

#guard exitOf (ran readsRing (oneRing (u 0))) == some 0
-- A head that is no `u64` is no value of the ring and stops the machine.
#guard !fitsTy cells "Ring<u64>" (ringAt (.int 8 false 0))
#guard (ran readsRing (oneRing (.int 8 false 0))).ended.isNone
theorem narrowHead_formed : (oneRing (.int 8 false 0)).Formed := formed_of_check (by decide +kernel)
example : ¬ StartFormed cells readsRing.prog[0]? (oneRing (.int 8 false 0)) := by
  intro ⟨_, _, _, _, typed, _⟩
  obtain ⟨v, mem, arg⟩ := typed.args _ rfl "r" "Ring<u64>" List.mem_cons_self
  have mem : ("r", Held.owned v) ∈ [("r", Held.owned (ringAt (.int 8 false 0)))] := mem
  obtain rfl : v = ringAt (.int 8 false 0) := by simpa using mem
  exact absurd (startValue_fits arg) (by decide +kernel)

/-- `main(s: Status)` passes `s` to a function that returns at once. -/
def passesStatus : Lowered :=
  { prog := [
      { params := [("s", "Status", .own)],
        nodes := [nd [.call 1 [.own (bare (B "s"))] [] [] false] [1], nd [retStatus 0] []] },
      { params := [("t", "Status", .own)], nodes := [nd [retUnit] []] }] }

def oneStatus (heap : Bool) : EntryStart := { args := [("s", .owned (.agg heap 0 (.full (.int 8 false 3) .nil)))] }

#guard exitOf (ran passesStatus (oneStatus false)) == some 0
-- A status that is an allocation is no value of its type, and the return of a
-- function that holds one stops the machine.
#guard !fitsTy cells "Status" (.agg true 0 (.full (.int 8 false 3) .nil))
#guard (ran passesStatus (oneStatus true)).ended.isNone

-- A handle is judged wherever a value holds it: in a field, in a window's
-- slot and in a map's entry.
/-- Whether a value of type `t` is one where object 0, of kind `k`, holds a
value of type `s`. -/
def judged (tc : TypeCells T) (k : ObjKind) (s t : T) (v : Owned) : Bool :=
  startValue tc [{ object s 1 (u 5) with kind := k }] (fun _ => s) t v

-- An allocation where the type has one, and nowhere else.
#guard judged cells .shared "u64" "Status" (.agg false 0 (.full (.int 8 false 3) .nil))
#guard !judged cells .shared "u64" "Status" (.agg true 0 (.full (.int 8 false 3) .nil))
#guard judged cells .shared "u64" "Box<u64>" (boxed (u 1))
#guard !judged cells .shared "u64" "Box<u64>" (strct [u 1])
#guard !judged cells .shared "u64" "Box<u64>" (.agg true 1 (.full (u 1) .nil))

-- A window's length, capacity and head are descriptor words, and a ring's
-- head lies below its capacity.
#guard judged cells .shared "u64" "Ring<u64>" (ringAt (u 0))
#guard !judged cells .shared "u64" "Ring<u64>" (ringAt (.int 8 false 0))
#guard !judged cells .shared "u64" "Ring<u64>" (ringAt (.int 64 false (-1)))
#guard !fitsTy cells "Ring<u64>" (ringAt (u 2)) && !judged cells .shared "u64" "Ring<u64>" (ringAt (u 2))
def slotsOf (len cap : Owned) : Owned :=
  .agg false 0 (.full len (.full cap (.full (u 0) (.full (.agg false 0 (Parts.ofList [some (u 5), none])) .nil))))
#guard judged cells .shared "u64" "Slots<u64>" (slotsOf (u 1) (u 2))
#guard !judged cells .shared "u64" "Slots<u64>" (slotsOf (.int 8 false 1) (u 2))
#guard !judged cells .shared "u64" "Slots<u64>" (slotsOf (u 1) (.int 8 false 2))

/-- The boundaries belong to Segments storage. A Run reference has no
storage value of its own [REF-4]. -/
def segmentCells : TypeCells T :=
  { cells with
    elem := fun t => if t == "Segments<u64>" then some "u64" else cells.elem t
    segmented := fun t => t == "Segments<u64>"
    segmentExtent := fun _ => L3.checkedExtent L3.segmentsLengths }

/-- One segment of two elements that ends at `last`. -/
def oneSegment (last : Owned) : Owned :=
  .agg false 0 (.full (u 1) (.full (u 2) (.full (u 0) (.full (.agg false 0 (Parts.ofList [some (u 5), some (u 6)]))
    (.full (.agg false 0 (Parts.ofList [some (u 0), some last])) .nil)))))
#guard judged segmentCells .shared "u64" "Segments<u64>" (oneSegment (u 2))
#guard !judged segmentCells .shared "u64" "Segments<u64>" (oneSegment (.int 8 false 2))

/-- The cells with a set of keys. -/
def keySetCells : TypeCells T :=
  { cells with keySet := fun t => t == "KeySet", releaseAction := fun t => t == "KeySet" || cells.releaseAction t }

/-- An empty set of keys of the given capacity. -/
def noKeys (cap : Owned) : Owned := .agg true 0 (.full (u 0) (.full (u 0) (.full cap .nil)))
#guard judged keySetCells .shared "u64" "KeySet" (noKeys (u 4))
#guard !judged keySetCells .shared "u64" "KeySet" (noKeys (.int 64 false (2 ^ 64)))

def aHandle : Owned := .handle ([], 0)

#guard judged cells .shared "u64" "RingSlots" (strct [aHandle, aHandle])
#guard !judged cells .shared "u8" "RingSlots" (strct [aHandle, aHandle])
#guard judged cells .shared "u64" "Ring<Shared>" (storage 1 2 0 [some aHandle, none])
#guard !judged cells .shared "u8" "Ring<Shared>" (storage 1 2 0 [some aHandle, none])

/-- The cells with a map whose entries are optional handles. -/
def mapCells : TypeCells T :=
  { cells with
    keyed := fun t => t == "Map"
    releaseAction := fun t => t == "Map" || cells.releaseAction t
    elem := fun t => if t == "Map" then some "Entry" else cells.elem t
    variants := fun t => if t == "Entry" then [[], ["Shared"]] else cells.variants t }

/-- A map of the given capacity that holds a handle at key 3. -/
def handleMap (cap : Owned) : Owned :=
  .agg true 0 (.full .unit (.full cap (.full .unit
    (.full (.keyed (.cell 3 (.full aHandle .nil) (.nil false))) (.full (.keyed (.nil true)) .nil)))))

#guard judged mapCells .shared "u64" "Map" (handleMap (u 8))
#guard !judged mapCells .shared "u8" "Map" (handleMap (u 8))
-- A capacity past `u64` is none of a map's.
#guard !fitsTy mapCells "Map" (handleMap (.int 64 false (2 ^ 64)))
#guard !judged mapCells .shared "u64" "Map" (handleMap (.int 64 false (2 ^ 64)))

-- A handle of a frozen object is judged by its own cell, and refused where
-- the cells give none.
def frozenCells : TypeCells T :=
  { cells with object := fun t => if t == "Shared<u8>" then some (.frozen, "u64") else none }
#guard !judged cells .frozen "u64" "Shared<u8>" aHandle
#guard judged frozenCells .frozen "u64" "Shared<u8>" aHandle
#guard !judged frozenCells .word "u64" "Shared<u8>" aHandle

/-! ## What part L4 asks of a start

`EntryRealized` holds of an entry that takes a reference, a number and a
handle, so what part L4 proves speaks of such an entry; and each of its
conjuncts refuses a start that every other condition admits. -/

/-- `main(r: &u8, x: u8, h: Shared)` writes `x` where `r` points, releases
its handle and returns. -/
def mixed : Lowered :=
  { prog := [{
      params := [("r", "u8", .ref), ("x", "u8", .own), ("h", "Shared", .own)], row := [rowWrites "r"],
      nodes := [
        nd [.assign (via "r") (.leaf (bare (B "x"))), .scopeExit [["h"]]] [1],
        nd [retStatus 0] []] }] }

def mixedStart : EntryStart :=
  { args := [("r", .ref (lent "k")), ("x", .owned (.int 8 false 7)), ("h", .owned (.handle ([], 0))),
      (entryName "r", .ref (lent "k"))],
    caller := [("k", .int 8 false 4)], objects := [object "u64" 1 (u 5)] }

#guard exitOf (ran mixed mixedStart) == some 0
#guard (ran mixed mixedStart).store.root? (lent "k").root == some (.owned (.int 8 false 7))
#guard handlesOf mixed mixedStart == (true, [1, 0])

/-- The types of the caller's bindings and of the objects of the starts here. -/
def startTypes : NodeMap Pt T where
  node := some
  caller x := if x == "k" then some "u8" else none
  object i := if i == 0 then some "u64" else none

/-- What part L4 asks of `L`'s entry where it receives `s`. -/
abbrev Realized (L : Lowered) (s : EntryStart) (formed : s.Formed) : Prop :=
  EntryRealized (P := Pt) (⟨L, s, formed⟩ : Started Lowered) cells L.prog startTypes

theorem mixedStart_formed : mixedStart.Formed := formed_of_check (by decide +kernel)

/-- The two arguments `r` names hold one reference. -/
theorem mixed_r {v : Held} (mem : ("r", v) ∈ mixedStart.args) : v = .ref (lent "k") := by
  have all : mixedStart.args.all (fun a => a.1 != "r" || decide (a.2 = .ref (lent "k"))) = true := by
    decide +kernel
  have here := List.all_eq_true.mp all _ mem
  simpa using here

theorem mixed_params {x : String} {t : T} {mode : BindMode}
    (mem : (x, t, mode) ∈ [("r", ("u8" : T), BindMode.ref), ("x", "u8", .own), ("h", "Shared", .own)]) :
    (mode = .ref ∧ x = "r" ∧ t = "u8") ∨ (mode = .own ∧ (x = "x" ∧ t = "u8" ∨ x = "h" ∧ t = "Shared")) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem mixed_ref {x : String} {t : T}
    (mem : (x, t, BindMode.ref) ∈ [("r", ("u8" : T), BindMode.ref), ("x", "u8", .own), ("h", "Shared", .own)]) :
    x = "r" ∧ t = "u8" := by
  rcases mixed_params mem with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · cases h

/-- Object 0 of `mixedStart` starts with the state type every pair listed
names. -/
theorem mixed_started {l : List (ObjId × ObjKind × T)}
    (all : l.all (fun p => decide (p = (([], 0), .shared, "u64"))) = true) {o : ObjId} {u : ObjKind × T} (mem : (o, u) ∈ l) :
    StartedWith (P := Pt) (⟨mixed, mixedStart, mixedStart_formed⟩ : Started Lowered) startTypes o u := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true (List.all_eq_true.mp all _ mem))
  exact ⟨0, _, rfl, rfl, rfl, rfl⟩

/-- The caller keeps a frozen handle beside the binding it lends.
The shared handle passed to the function still denotes object zero. -/
private def unrelated : EntryStart :=
  { mixedStart with
    caller := ("keep", .handle ([], 1)) :: mixedStart.caller
    objects := mixedStart.objects ++ [{ object "u64" 1 (u 9) with kind := .frozen }] }

example : unrelated.Formed := formed_of_check (by decide +kernel)

-- Keep the sole handle in the caller and lend the registered value itself.
-- This checks the start boundary only, without a program or typing claim.
private def lentFrozen : EntryStart :=
  { args := passes "r" ⟨.frozen ([], 0), []⟩
    caller := [("keep", .handle ([], 0))]
    objects := [{ object "u64" 1 (u 9) with kind := .frozen }] }

example : lentFrozen.Formed := formed_of_check (by decide +kernel)

/-- A body whose declared `writes(r[lo..hi])` chapter 7 keeps as `writes(r)`,
the steps before the first position. -/
private def intervalWriter : Lowered :=
  { prog := [{
      params := [("r", "Slots<u64>", .ref), ("lo", "u64", .own), ("hi", "u64", .own)],
      row := [rowWrites "r"],
      nodes := [nd [retStatus 0] []] }] }

example : staticSteps [.range "lo" "hi"] = [] := rfl

/-- The root of the first object, which is frozen. -/
private abbrev frozenWindow : Place := ⟨.frozen ([], 0), []⟩

private def endpoints (hi : Int) : List (String × Held) :=
  [("lo", .owned (.int 64 false 0)), ("hi", .owned (.int 64 false hi))]

/-- The caller keeps the handle of a frozen window with one filled slot and
lends the window itself. -/
private def lentWindowAt (hi : Int) : EntryStart :=
  { args := passes "r" frozenWindow (endpoints hi)
    caller := [("keep", .handle ([], 0))]
    objects := [{ object "Slots<u64>" 1 (slotsOf (u 1) (u 2)) with kind := .frozen }] }

private abbrev lentWindow := lentWindowAt 0

private def intervalParams : List (String × T × Bool) :=
  (intervalWriter.prog.getD 0 {}).params.map fun (x, t, mode) => (x, t, mode == .ref)

/-- The earlier order still allows lookup by name but fails reception. -/
example : ¬ Receives intervalParams (passes "r" frozenWindow ++ endpoints 0) := by
  unfold Receives
  decide +kernel

/-- Both endpoint choices bind all three formals before the saved reference. -/
theorem lentWindowReceives (hi : Int) :
    Receives intervalParams (lentWindowAt hi).args ∧
    (lentWindowAt hi).args.map Prod.fst = (intervalWriter.prog.getD 0 {}).boundNames ∧
    entriesPaired (intervalWriter.prog.getD 0 {}) (lentWindowAt hi).args = true :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

example : lentWindow.Formed := formed_of_check (by decide +kernel)

/-- The caller's handle outlives the entry although the row's kept steps
select the window. -/
example : FrozenKept (intervalWriter.prog.getD 0 {}) lentWindow := by
  intro x t h _ arg p part o root
  have all : lentWindow.args.all (fun a =>
      (a.2.targets.getD [] ++ a.2.support.places).all fun q => decide (q = frozenWindow)) = true := by
    decide +kernel
  have hp := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all _ arg) p (List.mem_append.mpr part))
  rw [hp] at root
  cases root
  refine .caller (x := "keep") (v := .handle ([], 0)) (path := []) List.mem_cons_self rfl ?_
  intro w mem
  have apart : (startWrites (intervalWriter.prog.getD 0 {}) lentWindow).all
      (fun w => !w.covers ⟨.binding ([], 0) "keep", []⟩) = true := by decide +kernel
  split at mem
  · have here := List.all_eq_true.mp apart w mem
    simpa using here
  · cases mem

/-- Compare the two readings of the same write on the borrowed window.
Only the upper endpoint changes in the positive control. -/
private def intervalWrite : Entry :=
  { cat := .writes, root := "r", steps := [.range "lo" "hi"] }

private def intervalRegion : RowRegion := { path := [], selection := .interval "lo" "hi" }

private def intervalBoundary : Boundary T Unit :=
  ⟨[⟨"r", .ref, "Slots<u64>"⟩, ⟨"lo", .owned, "u64"⟩, ⟨"hi", .owned, "u64"⟩],
    [], [intervalWrite], false, [], [], false, false⟩

private def intervalBody : BodyView T :=
  { nodes := [.other], statements := [0], entry := 0, normalExit := 2, returnSink := 1,
    vertices := 3, succ := fun i => if i == 0 then [2] else [],
    contributes := fun i => if i == 0 then
      [⟨true, ⟨.refParam "r", [.range "lo" "hi"]⟩⟩] else [] }

private def endpoint (start : EntryStart) (x : String) : Option Int :=
  match start.args.lookup x with
  | some (.owned (.int 64 false z)) => some z
  | _ => none

private def intervalSetting := ComparedCalls.windows [] [(intervalWrite.root, intervalRegion)]

private def lentParts (hi : Int) : List ObservedPart :=
  let start := lentWindowAt hi
  let store := (startWith intervalWriter start).store
  let contents := (start.args.lookup intervalWrite.root).bind (captureContents store)
  intervalRegion.parts intervalSetting (endpoint start) ComparedCalls.window contents false

/-- Test row coverage before any store update. Coverage by itself gives no
permission to mutate a frozen object. -/
private def coversAttempt (start : EntryStart) (a : Access) : Bool :=
  let store := (startWith intervalWriter start).store
  a.kind == .write && (start.args.lookup intervalWrite.root).any fun h =>
    (intervalRegion.places intervalSetting (endpoint start) ComparedCalls.window h
      (captureContents store h)).any fun ps => ps.any fun p => p.covers a.place

private def slotWrite (p : Place) (n : Nat) : Access :=
  { kind := .write, place := p.below [Layout.slots, n] }

/-- A different caller lends writable storage of the same shape. Its row
covers slot zero only there, even when the two slots hold equal values. -/
private def writableWindow : EntryStart :=
  { args := passes "r" (lent "w") (endpoints 1)
    caller := [("w", slotsOf (u 1) (u 2))] }

theorem attemptedSlot :
    coversAttempt lentWindow (slotWrite frozenWindow 0) = false ∧
    coversAttempt (lentWindowAt 1) (slotWrite frozenWindow 0) = true ∧
    coversAttempt writableWindow (slotWrite (lent "w") 0) = true ∧
    coversAttempt writableWindow (slotWrite (lent "w") 1) = false ∧
    coversAttempt writableWindow (slotWrite frozenWindow 0) = false := by
  decide +kernel

theorem lentWindowComparison :
    (eff2Check [] intervalBoundary intervalBody).isNone = true ∧
    writtenAs intervalRegion intervalWrite.steps = true ∧
    (intervalWriter.prog.getD 0 {}).row.any ((ComparedCalls.answers false).sameEntry intervalWrite) = true ∧
    (startWrites (intervalWriter.prog.getD 0 {}) lentWindow).contains frozenWindow = true ∧
    (lentParts 0).length = 1 ∧
    (lentParts 0).all (fun part => part.support && part.typed) = true ∧
    (lentParts 1).filter (fun part => !part.support) =
      [{ path := [Layout.slots, 0], value := some (u 5), typed := true }] := by
  decide +kernel

/-- The strict entry condition fails at this start for every typing of its
roots: the kept steps select the frozen window even where the interval is
empty and the states observe its support alone (`lentWindowComparison`). A
frame for this entry needs evidence that does not pass through
`EntryArguments`. -/
theorem lentWindowStrict (rt : Root → Option T) (support : String → Held → Prop) :
    ¬ EntryArguments cells (startWith intervalWriter lentWindow).store rt
      (intervalWriter.prog.getD 0 {}) lentWindow.act lentWindow.args support := by
  intro h
  have written : (writeEntryPlaces (startWith intervalWriter lentWindow).store
      (intervalWriter.prog.getD 0 {}) lentWindow.act).contains frozenWindow = true := by decide +kernel
  exact h.unfrozen _ (List.contains_iff_mem.mp written) ([], 0) rfl

example : ¬ ∀ (i : Nat) (obj : StartObject), unrelated.objects[i]? = some obj → obj.kind = .shared := by
  intro shared
  have wrong := shared 1 { object "u64" 1 (u 9) with kind := .frozen } rfl
  cases wrong

/-- What part L4 asks of an entry's start is met by one that passes a
reference, a number and a handle. -/
theorem mixed_realized : Realized mixed mixedStart mixedStart_formed where
  typed := by
    intro x t h
    have h : (if x == "k" then some "u8" else none) = some t := h
    split at h
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact ⟨_, List.mem_cons_self⟩
    · cases h
  caller := by
    intro x v mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨"u8", rfl, by decide +kernel⟩
  named := by
    intro x v mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    decide +kernel
  objects := by
    intro i x get
    have get : [object "u64" 1 (u 5)][i]? = some x := get
    match i, get with
    | 0, get =>
      cases get
      exact ⟨"u64", rfl, by decide +kernel, rfl⟩
    | i + 1, get => simp at get
  heldByCaller := by
    intro x t v type mem o u held
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    obtain rfl : "u8" = t := Option.some.inj type
    exact mixed_started (by decide +kernel) held
  heldByObjects := by
    intro i t x type get o v held
    have get : [object "u64" 1 (u 5)][i]? = some x := get
    match i, type, get with
    | 0, type, get =>
      cases get
      obtain rfl : "u64" = t := Option.some.inj type
      exact mixed_started (by decide +kernel) held
    | i + 1, _, get => simp at get
  heldByArgs := by
    intro o u held
    exact mixed_started (l := handlesPassed cells mixed.prog 0 mixedStart.args) (by decide +kernel) held
  args := by
    intro b body
    obtain rfl := Option.some.inj body
    refine ⟨⟨by decide +kernel, by decide +kernel, ?_, ⟨?_, ?_, ?_, ?_⟩, by decide +kernel⟩, ?_, ?_, ?_⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl⟩ := mixed_ref param
      obtain rfl := mixed_r arg
      exact ⟨_, rfl, by decide +kernel⟩
    · intro x t param
      rcases mixed_params param with ⟨h, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · cases h
      · exact ⟨.int 8 false 7, List.mem_cons_of_mem _ List.mem_cons_self, by decide +kernel⟩
      · exact ⟨.handle ([], 0), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by decide +kernel⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl⟩ := mixed_ref param
      obtain rfl := mixed_r arg
      exact ⟨Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl⟩ := mixed_ref param
      obtain rfl := mixed_r arg
      rfl
    · intro x t param _ q ks arg
      obtain ⟨rfl, rfl⟩ := mixed_ref param
      obtain ⟨rfl, _⟩ := Held.ref.inj (mixed_r arg)
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rintro q ⟨x, _, e, get, key⟩
      have plain : mixedStart.args.all (fun a => decide (a.2.selectors = [])) = true := by decide +kernel
      rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
      · rcases held.binding rfl with ⟨_, arg⟩ | ⟨_, _, rfl, _⟩
        · rw [of_decide_eq_true (List.all_eq_true.mp plain _ arg)] at key
          cases key
        · cases key
      · cases eq
    all_goals
      intro q mem x eq
      have all : (writeEntryPlaces (startWith mixed mixedStart).store (mixed.prog.getD 0 {}) mixedStart.act).all
          (fun q => decide (q = lent "k")) = true := by decide +kernel
      have here := of_decide_eq_true (List.all_eq_true.mp all q mem)
      rw [here] at eq
      cases eq
  frozen := by
    intro b body x t v z param arg sel inside
    obtain rfl := Option.some.inj body
    obtain ⟨rfl, rfl⟩ := mixed_ref param
    obtain rfl := mixed_r arg
    obtain rfl : z = .one (lent "k") := (Option.some.inj sel).symm
    exact absurd inside (by decide +kernel)

-- A reference into a frozen window is typed by the object it selects in: the
-- window is a `Slots<u64>`, and an entry whose start declares it a `u64` is
-- refused.
private def windowTypes (t : T) : NodeMap Pt T where
  node := some
  caller x := if x == "keep" then some "Shared<Slots<u64>>" else none
  object i := if i == 0 then some t else none

private theorem lentWindow_formed : lentWindow.Formed := formed_of_check (by decide +kernel)

example : RowEdit.selectionPlaced cells (startWith intervalWriter lentWindow).store
    (startFrozenTy (windowTypes "Slots<u64>")) "Slots<u64>" (.one frozenWindow) = true := by decide +kernel

example : ¬ EntryRealized (P := Pt) (⟨intervalWriter, lentWindow, lentWindow_formed⟩ : Started Lowered) cells
    intervalWriter.prog (windowTypes "u64") := by
  intro h
  have placed := h.frozen _ rfl "r" "Slots<u64>" (.ref frozenWindow) (.one frozenWindow) List.mem_cons_self
    List.mem_cons_self rfl rfl
  have refused : RowEdit.selectionPlaced cells (startWith intervalWriter lentWindow).store
      (startFrozenTy (windowTypes "u64")) "Slots<u64>" (.one frozenWindow) = false := by decide +kernel
  exact absurd (placed.symm.trans refused) (by decide)

-- An argument of another type than its parameter's: a record for a number.
def wrongType : EntryStart :=
  { mixedStart with args := [("r", .ref (lent "k")), ("x", .owned (.agg false 0 .nil)), ("h", .owned (.handle ([], 0))),
      (entryName "r", .ref (lent "k"))] }
theorem wrongType_formed : wrongType.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized mixed wrongType wrongType_formed := by
  intro h
  obtain ⟨v, mem, fits⟩ := (h.args _ rfl).values.owned "x" "u8" (List.mem_cons_of_mem _ List.mem_cons_self)
  have all : wrongType.args.all (fun a => a.1 != "x" || decide (a.2 = .owned (.agg false 0 .nil))) = true := by decide +kernel
  have here := List.all_eq_true.mp all _ mem
  have eq : v = .agg false 0 .nil := by simpa using here
  subst eq
  exact absurd fits (by decide +kernel)

-- A handle whose type names another state type than its object's: `Shared`
-- names a `u64`, and the object starts as a `u8`.
def otherState : EntryStart := { mixedStart with objects := [object "u8" 1 (.int 8 false 5)] }
theorem otherState_formed : otherState.Formed := formed_of_check (by decide +kernel)
example : ¬ EntryRealized (P := Pt) (⟨mixed, otherState, otherState_formed⟩ : Started Lowered) cells mixed.prog
    { startTypes with object := fun i => if i == 0 then some "u8" else none } := by
  intro h
  have passed : (([], 0), .shared, "u64") ∈ handlesPassed cells mixed.prog 0 otherState.args := by decide +kernel
  obtain ⟨i, _, _, _, _, type⟩ := h.heldByArgs _ _ passed
  have type : (if i == 0 then some "u8" else none) = some "u64" := type
  split at type <;> simp at type

-- The argument names a shared state, but the object at that index is frozen.
def frozenObject : EntryStart := { mixedStart with objects := [{ object "u64" 1 (u 5) with kind := .frozen }] }
theorem frozenObject_formed : frozenObject.Formed := formed_of_check (by decide +kernel)

example : ¬ EntryObjects (P := Pt) (⟨mixed, frozenObject, frozenObject_formed⟩ : Started Lowered)
    cells mixed.prog startTypes := by
  intro h
  have passed : (([], 0), .shared, "u64") ∈ handlesPassed cells mixed.prog 0 frozenObject.args := by decide +kernel
  obtain ⟨i, x, eq, get, kind, _⟩ := h.heldByArgs _ _ passed
  cases eq
  cases get
  cases kind

-- An object whose walk is not that of its state's type: it ends a handle a
-- `u64` does not hold.
def wrongWalk : EntryStart :=
  { mixedStart with objects := [{ object "u64" 1 (u 5) with walk := fun _ => [([], 0)] }] }
theorem wrongWalk_formed : wrongWalk.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized mixed wrongWalk wrongWalk_formed := by
  intro h
  obtain ⟨t, type, _, walk⟩ := h.objects 0 _ rfl
  obtain rfl : "u64" = t := Option.some.inj type
  exact absurd (congrFun walk (u 5)) (by decide +kernel)

-- Two references to one place, one of which the entry writes.
def twoWritten : Lowered :=
  { prog := [{
      params := [("r", "u8", .ref), ("s", "u8", .ref)], row := [rowWrites "r", rowReads "s"],
      nodes := [nd [retStatus 0] []] }] }
def twiceLent : EntryStart :=
  { args := [("r", .ref (lent "k")), ("s", .ref (lent "k")), (entryName "r", .ref (lent "k")),
      (entryName "s", .ref (lent "k"))],
    caller := [("k", .int 8 false 4)] }
theorem twiceLent_formed : twiceLent.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized twoWritten twiceLent twiceLent_formed := by
  intro h
  exact absurd (h.args _ rfl).apart (by decide +kernel)

-- A reference to a named constant, which the entry writes.
def constantWritten : Lowered :=
  { prog := writesThrough.prog, consts := [("c", .int 8 false 4)] }
def lentConstant : EntryStart := { args := passes "r" ⟨.constant "c", []⟩ }
theorem lentConstant_formed : lentConstant.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized constantWritten lentConstant lentConstant_formed := by
  intro h
  have written : (writeEntryPlaces (startWith constantWritten lentConstant).store
      (constantWritten.prog.getD 0 {}) lentConstant.act).contains ⟨.constant "c", []⟩ = true := by decide +kernel
  exact (h.args _ rfl).constants _ (List.contains_iff_mem.mp written) "c" rfl
-- The machine stops at that write.
#guard (ran constantWritten lentConstant).ended.isNone

/-! A reference to a descriptor word, which a caller passes to a parameter
the row only reads [TYPE-2]. -/

/-- `main(r: &u64, q: &u64)` copies what `r` selects to where `q` points. -/
def copiesNumber : Lowered :=
  { prog := [{
      params := [("r", "u64", .ref), ("q", "u64", .ref)], row := [rowReads "r", rowWrites "q"],
      nodes := [nd [.assign (via "q") (.leaf (bare (via "r")))] [1], nd [retStatus 0] []] }] }

/-- The caller lends two places of `w`, a storage of one element and capacity
2, and of the number `k`. -/
def copiesFrom (r q : Place) : EntryStart :=
  { args := [("r", .ref r), ("q", .ref q), (entryName "r", .ref r), (entryName "q", .ref q)],
    caller := [("w", slotsOf (u 1) (u 2)), ("k", u 9)] }

/-- The length of `w`. -/
def lentWord : Place := (lent "w").below [Layout.len]

#guard exitOf (ran copiesNumber (copiesFrom lentWord (lent "k"))) == some 0
#guard (ran copiesNumber (copiesFrom lentWord (lent "k"))).store.root? (lent "k").root == some (.owned (u 1))

/-- The types of the bindings `copiesFrom` gives the caller. -/
def wordTypes : NodeMap Pt T where
  node := some
  caller x := if x == "w" then some "Slots<u64>" else if x == "k" then some "u64" else none
  object _ := none

theorem writtenWord_formed : (copiesFrom (lent "k") lentWord).Formed := formed_of_check (by decide +kernel)

/-- The arguments of an entry that reads a word are what part L4 asks of
them. -/
theorem readWord_values :
    ArgumentValues cells (startWith copiesNumber (copiesFrom lentWord (lent "k"))).store
      (stackRootTy copiesNumber.prog wordTypes [] (startWith copiesNumber (copiesFrom lentWord (lent "k"))).store)
      (copiesNumber.prog.getD 0 {}) (copiesFrom lentWord (lent "k")).args
      (LiveSupport (fun _ => false) (startWith copiesNumber (copiesFrom lentWord (lent "k"))).store) := by
  have param : ∀ {x : String} {t : T} {mode : BindMode}, (x, t, mode) ∈ (copiesNumber.prog.getD 0 {}).params →
      mode = .ref ∧ t = "u64" ∧ (x = "r" ∨ x = "q") := by
    intro x t mode mem
    have mem : (x, t, mode) ∈ [("r", ("u64" : T), BindMode.ref), ("q", "u64", .ref)] := mem
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inr rfl⟩
  have arg : ∀ {x : String} {v : Held}, (x, v) ∈ (copiesFrom lentWord (lent "k")).args →
      (x = "r" → v = .ref lentWord) ∧ (x = "q" → v = .ref (lent "k")) := by
    intro x v mem
    have all : (copiesFrom lentWord (lent "k")).args.all (fun a =>
        (a.1 != "r" || decide (a.2 = .ref lentWord)) && (a.1 != "q" || decide (a.2 = .ref (lent "k")))) = true := by
      decide +kernel
    have here := List.all_eq_true.mp all _ mem
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at here
    exact ⟨fun eq => here.1.resolve_left (fun ne => ne eq), fun eq => here.2.resolve_left (fun ne => ne eq)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t mem
    exact nomatch (param mem).1
  · intro x t mem v held
    obtain ⟨_, rfl, rfl | rfl⟩ := param mem
    · obtain rfl := (arg held).1 rfl
      exact ⟨Or.inr ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
    · obtain rfl := (arg held).2 rfl
      exact ⟨Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
  · intro x t mem v held
    obtain ⟨_, rfl, rfl | rfl⟩ := param mem
    · obtain rfl := (arg held).1 rfl
      rfl
    · obtain rfl := (arg held).2 rfl
      rfl
  · intro x t mem written q ks held
    obtain ⟨_, rfl, rfl | rfl⟩ := param mem
    · exact absurd written (by decide +kernel)
    · obtain ⟨rfl, _⟩ := Held.ref.inj ((arg held).2 rfl)
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

-- A word where the row writes, whose place is no part of its root's type.
example : ¬ EntryRealized (P := Pt) (⟨copiesNumber, copiesFrom (lent "k") lentWord, writtenWord_formed⟩ : Started Lowered)
    cells copiesNumber.prog wordTypes := by
  intro h
  have part := (h.args _ rfl).values.parts "q" "u64" (List.mem_cons_of_mem _ List.mem_cons_self) (by decide +kernel)
    lentWord [] (List.mem_cons_of_mem _ List.mem_cons_self)
  exact absurd part.typed (by decide +kernel)

/-! ## The conformance case whose entry takes two `Args` -/

/-- The one value of an opaque type with no fields, as `Args` is
(`HasType.fieldless`). -/
def noParts : Owned := .agg false 0 .nil

/-- Why the case `reject-sysentry-label-repeated` does not run from its
source with both parameters bound to a normal end, if it does not. -/
def labelRepeatedProblems (text : String) : List String :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let code := Fixture.codeOf (readSource tree)
    let start : EntryStart := { args := [("args", .owned noParts), ("again", .owned noParts)] }
    let m : Machine SourcePt := startWith code start
    let bound := ["args", "again"].all fun x => m.store.root? (.binding start.act x) == some (.owned noParts)
    let status := match (runTo code 200 m).ended with
      | some [(.owned (.agg _ _ (.full (.int _ _ n) .nil)))] => some n
      | _ => none
    (if bound then [] else ["reject-sysentry-label-repeated: a parameter holds no value at the start"]) ++
      (if status == some 0 then [] else ["reject-sysentry-label-repeated: the run does not end with status 0"])
  | _ => ["reject-sysentry-label-repeated: part L2's syntactic stages reject its source"]

end OwnFixture.EntryArguments
