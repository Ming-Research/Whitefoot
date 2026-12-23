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
        let clause := fun (s : Store) => endedOrKept m.trace s [([], 0)] lentHandle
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
      exact ⟨rfl, "u64", rfl, by decide +kernel, rfl⟩
    | i + 1, get => simp at get
  args := by
    intro b body
    obtain rfl := Option.some.inj body
    refine ⟨by decide +kernel, by decide +kernel, ?_, ⟨?_, ?_, ?_⟩, by decide +kernel, ?_, ?_⟩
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
      exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩
    · intro x t param v arg
      obtain ⟨rfl, rfl⟩ := mixed_ref param
      obtain rfl := mixed_r arg
      rfl
    · rintro q ⟨x, _, e, get, key⟩
      have plain : mixedStart.args.all (fun a => decide (a.2.selectors = [])) = true := by decide +kernel
      rcases Machine.start_root?_some get with held | ⟨_, _, _, eq, _⟩
      · rcases held.binding rfl with ⟨_, arg⟩ | ⟨_, _, rfl, _⟩
        · rw [of_decide_eq_true (List.all_eq_true.mp plain _ arg)] at key
          cases key
        · cases key
      · cases eq
    · intro q mem x eq
      have all : (writeEntryPlaces (startWith mixed mixedStart).store (mixed.prog.getD 0 {}) mixedStart.act).all
          (fun q => decide (q = lent "k")) = true := by decide +kernel
      have here := of_decide_eq_true (List.all_eq_true.mp all q mem)
      rw [here] at eq
      cases eq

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

-- An object that is not a shared one.
def frozenObject : EntryStart := { mixedStart with objects := [{ object "u64" 1 (u 5) with kind := .frozen }] }
theorem frozenObject_formed : frozenObject.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized mixed frozenObject frozenObject_formed := by
  intro h
  exact absurd (h.objects 0 _ rfl).1 (by decide)

-- An object whose walk is not that of its state's type: it ends a handle a
-- `u64` does not hold.
def wrongWalk : EntryStart :=
  { mixedStart with objects := [{ object "u64" 1 (u 5) with walk := fun _ => [([], 0)] }] }
theorem wrongWalk_formed : wrongWalk.Formed := formed_of_check (by decide +kernel)
example : ¬ Realized mixed wrongWalk wrongWalk_formed := by
  intro h
  obtain ⟨_, t, type, _, walk⟩ := h.objects 0 _ rfl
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
