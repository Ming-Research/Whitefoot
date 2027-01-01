import Fixtures.CleanupTransfer
import Fixtures.ComparedCalls
import Fixtures.ViewsRefused
import Whitefoot.OwnProofs.CallWrites
import Whitefoot.OwnProofs.PassedFits

/-!
# What a return's clauses read, and what a call leaves alone

The proof that a return's clauses read what is there (`ReturnsReadThere`) takes
that a call writes and ends nothing the caller could name but where its row
says (`CallWrites.Spares`), that the reads were compared with the writes
(`ArgumentsApart`, `EntryReadsApart`), and that what the reference selects
keeps its type (`CallWrites.FitsAcross`). A program or a store for each shows
the conclusion where it holds and what refuses it where it does not.
-/

namespace ReturnReads

open Kernel

/-! ## The last handle of an older object

The caller makes a frozen object and passes its one handle to a callee, which
lets the handle go. The object's value is released there: a consumption of the
whole of an object older than the call, which the callee's row does not name.
No frame that waits can name the object's root, so `Ongoing.Old` leaves it out
and the event spares what was there. With the root counted as an old one the
same event does not. -/
namespace LastHandle

open Probe

/-- `CallWrites.Spares`, decided, for the old roots `old` and the places
`chosen` that the call's written paths select. -/
def spares (old : Root → Bool) (chosen : List Place) (e : Event) : Bool :=
  match e.kind with
  | .refBind r _ _ => !old r
  | .scopeEnd rs => rs.all fun r => !old r
  | .atomicEnd o => !old (.state o)
  | .window b => b.holders.all fun r => !old r
  | .access a =>
    decide (a.kind = .read) || !old a.place.root || chosen.any fun c =>
      c.covers a.place &&
        (!(decide (a.kind = .consume) && !a.updateTarget) || decide (c.path.length < a.place.path.length))
  | _ => true

/-- What it accepts is spared by any call whose kept roots are among `old` and
whose written paths select `chosen`. -/
theorem spares_sound {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {w : CallWrites.Ongoing R}
    {old : Root → Bool} {chosen : List Place} (kept : ∀ r, w.Kept r → old r = true)
    (picked : ∀ c ∈ chosen, w.chosen c) {e : Event} (h : spares old chosen e = true) : w.Spares e where
  binds r ts base kind k := by simp [spares, kind, kept r k] at h
  ends rs kind r hr k := by
    simp only [spares, kind] at h
    have at_ := List.all_eq_true.mp h r hr
    simp [kept r k] at at_
  completes o kind k := by simp [spares, kind, kept _ k] at h
  windows b kind r hr k := by
    simp only [spares, kind] at h
    have at_ := List.all_eq_true.mp h r hr
    simp [kept r k] at at_
  changes a kind ne old' := by
    simp only [spares, kind, kept _ (.inl old'), decide_eq_false ne, Bool.not_true, Bool.false_or] at h
    obtain ⟨c, hc, both⟩ := List.any_eq_true.mp h
    obtain ⟨covers, below⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨c, picked c hc, covers, fun take mark => ?_⟩
    simpa [take, mark] using below

/-- The caller makes the object and passes its handle; the callee ends the
scope of its parameter and returns. -/
def lastHandle : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .consume (v a "o") fun h => .finish (.call (1, 0) [("h", h)] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  CleanupTransfer.releases 1 ]⟩

/-- The machine after `n` steps of the root context, or the last one. -/
def after (n : Nat) : Machine Pt :=
  (List.range n).foldl (fun m _ => (stepBy lastHandle {} m []).getD m) (Machine.start lastHandle)

def depth (m : Machine Pt) : Nat := ((m.strand? []).map (·.frames.length)).getD 0

/-- The events from the machine after the call to the one after the return. -/
def called : Option (List Event) := do
  let first ← (List.range 20).find? fun n => depth (after n) == 2
  let back ← (List.range 20).find? fun n => n > first && depth (after n) == 1
  return ((after back).trace.toList.drop (after first).trace.size)

/-- The caller's activation. No statement is open and nothing is written. -/
def old : Root → Bool
  | .binding a _ => a == ([], 0)
  | _ => false

def object : Root := .frozen ([], 0)

/-- Whether the event consumes the whole of the object. -/
def takesObject (e : Event) : Bool :=
  match e.kind with
  | .access a => decide (a.kind = .consume) && a.place == ⟨object, []⟩
  | _ => false

-- The call consumes the object, made before it, and spares every old root.
#guard called.any fun es => es.any takesObject && es.all (spares old [])
-- That consumption is the one event that a judgment without the case refuses.
#guard called.any fun es =>
  (es.filter fun e => !spares (fun r => old r || r == object) [] e).map takesObject == [true]

end LastHandle

/-! ## What another argument writes

`ArgumentsApart` at a call `grow(a: .., b: .., i: 0, j: 1)` whose callee writes
the whole of what `b` refers to and whose contract reads through `a`. -/
namespace Beside

open Probe.Calls ComparedCalls

/-- `writes(b)`, with a postcondition that reads `a^`. -/
def callee : Boundary FTy Clause := { ComparedCalls.callee [ent .writes "b" []] with ensures := [⟨[⟨"a", []⟩]⟩] }

/-- The call with these paths for `a` and `b`, and the key sets that `a`'s
argument depends on. -/
def site (a b : CodePath) (keySets : List CodePath := []) : CallSite :=
  { callee := "grow", args := [.ref [a], .ref [b], .byValue false none [] "i", .byValue false none [] "j"],
    selectors := keySets.map fun p => (0, p) }

/-- The first element of the window `w`. -/
def element : CodePath := loc "w" [.index "i"]

def at_ : Machine Nat := machine (held 1 0 [some 7])

/-- The element of `w`, and the window `v` written: apart. -/
theorem beside : ArgumentsApart (realization true 0 1) at_ frame "main" 0 (site element (loc "v")) callee (args 0 1) :=
  argumentsApart_of (by decide +kernel)

/-- The window written holds the element the contract reads. -/
theorem above : ¬ ArgumentsApart (realization true 0 1) at_ frame "main" 0 (site element (loc "w")) callee (args 0 1) :=
  fun h => absurd (around_decided h) (by decide +kernel)

/-- What is written is a set the reference passed for `a` depends on. -/
theorem keySet :
    ¬ ArgumentsApart (realization true 0 1) at_ frame "main" 0 (site element (loc "v") [loc "v"]) callee (args 0 1) :=
  fun h => absurd (around_decided h) (by decide +kernel)

end Beside

/-! ## What the entry receives

No call in the program passes the entry its arguments, so
`DescribePremises.entryReads` says of the start what EFF-5 says of a call. Its
row is chapter 7's, cut before the first position. -/
namespace Entry

open RelProbe

/-- `ReadsKeptApart`, decided. -/
def readsKept {T K : Type} [TypeSys T] [ContractReads K] (callee : Boundary T K) (b : Body T)
    (args : List (String × Held)) (store : Store) (act : ActId) : Bool :=
  callee.contractReads.all fun rd => rd.read.isCapturedLength callee.params || args.all fun x =>
    !(x.1 == entryName rd.read.param) || match x.2.targets with
      | none => true
      | some ts => (writeEntryPlaces store b act).all fun c =>
        ts.all (fun q => !machineRel.properPrefix c q) && x.2.support.places.all fun q => !c.covers q

theorem readsKept_iff {T K : Type} [TypeSys T] [ContractReads K] {callee : Boundary T K} {b : Body T}
    {args : List (String × Held)} {store : Store} {act : ActId} :
    readsKept callee b args store act = true ↔ ReadsKeptApart callee b args store act := by
  constructor
  · intro h rd hrd physical u ts given targets c hc
    have all := List.all_eq_true.mp h rd hrd
    rw [physical, Bool.false_or] at all
    have here := List.all_eq_true.mp all _ given
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, targets] at here
    obtain ⟨above, covers⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp here c hc)
    exact ⟨fun q hq => by simpa using List.all_eq_true.mp above q hq,
      fun q hq => by simpa using List.all_eq_true.mp covers q hq⟩
  · intro h
    refine List.all_eq_true.mpr fun rd hrd => ?_
    cases physical : rd.read.isCapturedLength callee.params
    case true => rfl
    rw [Bool.false_or]
    refine List.all_eq_true.mpr fun x hx => ?_
    by_cases same : x.1 = entryName rd.read.param
    · cases targets : x.2.targets with
      | none => simp
      | some ts =>
        rw [Bool.or_eq_true]
        refine .inr (List.all_eq_true.mpr fun c hc => ?_)
        obtain ⟨above, covers⟩ := h rd hrd physical x.2 ts (by rw [← same]; exact hx) targets c hc
        exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun q hq => by rw [above q hq]; rfl,
          List.all_eq_true.mpr fun q hq => by rw [covers q hq]; rfl⟩
    · simp [same]

/-- An entry that receives nothing meets the condition, as `main` of the two
whole programs does. -/
theorem of_nothing {R : Reader} (w : Witness R) (src : SourceProgram) (received : ({} : EntryStart).Formed) :
    EntryReadsApart w src {} received := by
  intro b _ callee _ rd _ _ v ts given
  cases given

/-- `f(x: &u64, v: &Array<u64>, i: u64) writes(v[i])` as an entry, whose
contract reads `x^` (`ViewsFixture.elementNamed`), and what it is called with: `x` at `x`,
`v` at the array `a` and 0 for `i`. -/
def start (x : Place) : EntryStart :=
  { args := [("x", .ref x), ("v", .ref ⟨.binding ([], 0) "a", []⟩), ("i", .owned (u 0)), (entryName "x", .ref x),
      (entryName "v", .ref ⟨.binding ([], 0) "a", []⟩)],
    caller := [("a", projV [2, 5, 6]), ("k", u 5)] }

/-- `a[1]`, whose slot follows the length and `a[0]`. -/
def second : Place := ⟨.binding ([], 0) "a", [2]⟩

/-- Another binding of the caller. -/
def other : Place := ⟨.binding ([], 0) "k", []⟩

def storeAt (x : Place) : Store := (Machine.startAt ((0, 0) : Nat × Nat) [] (start x)).store

/-- Whether the entry `f` keeps its contract's reads apart from its cut row's
writes at this start. -/
def kept (x : Place) : Option Bool := do
  let f ← (ViewsFixture.elementNamed ViewsFixture.readsX).prog[1]?
  let b ← (ViewsFixture.elementNamed ViewsFixture.readsX).low.prog[1]?
  return readsKept f.boundary b (start x).args (storeAt x) (start x).act

/-- The states' setting of `f`, its row with the position. -/
def entrySetting (row : RowRegion) : StateSetting :=
  { StateCounter.IndexSupport.layout with rowPaths := fun _ _ => [], rowWrites := fun _ => [("v", row)] }

/-- `f`'s signature, with `ensures x^ == 5`. -/
def sig (row : RowRegion) : EntrySig (entrySetting row) :=
  { fn := "f", params := [("x", T.ref u64, true), ("v", T.ref (T.arr u64), true), ("i", u64, false)],
    ctx := { params := [("x", T.ref u64), ("v", T.ref (T.arr u64)), ("i", u64)] },
    contract := { params := ["x", "v", "i"], result := "out", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .eq (deref "x") (lit 5)) }] } }

/-- `comparedApart` of the start, which chapter 9 asks of what an entry
receives (`EntryMeets`). -/
def compared (row : RowRegion) (x : Place) : Bool :=
  comparedApart (entrySetting row) (sig row) (storeAt x)
    (((start x).args.zip (sig row).params).map fun ((name, held), (_, ty, _)) =>
      { name, root := .binding (start x).act name, held, ty })

def atIndex : RowRegion := { path := [.index "i"] }

-- `a[1]` and `a`: the position keeps `a[0]` apart from `a[1]`, and the cut row
-- writes `a`, above it (#2018).
#guard compared atIndex second
#guard kept second == some false
-- Each parameter at a place of its own.
#guard compared atIndex other
#guard kept other == some true
-- A row that writes the whole of `a` is apart in neither view.
#guard !compared { path := [] } second

end Entry

/-! ## What a reference selects keeps its type

The conclusions of `CallWrites.passed_fits` on the store a callee returns from
(`FitsAcross.atEnd`), for a `Pair` and a range of `u64`: they fail of a store
in which the part the callee changed has another type or is missing. -/
namespace Typed

open OwnFixture

def place : Place := ⟨.binding ([], 0) "p", []⟩

/-- A store whose binding `p` holds these parts. -/
def store (parts : List (Option Owned)) : Store :=
  { roots := [(.binding ([], 0) "p", .owned (.agg false 0 (Parts.ofList parts)))], acts := [([], 0)] }

def pairFits (parts : List (Option Owned)) : Bool :=
  selFitsExcept cells (store parts) [] "Pair" (Held.ref place []).sel?

#guard pairFits [some (u 1), some (u 2)]
#guard !pairFits [some (.int 8 false 1), some (u 2)]
#guard !pairFits [none, some (u 2)]

/-- The elements of `p`'s slots `is`, passed as a range. -/
def rangeFits (parts : List (Option Owned)) (is : List Nat) : Bool :=
  selFitsExcept cells (store parts) [] "Range<u64>" (Held.range place.run (is.map fun i => place.below [i]) []).sel?

#guard rangeFits [some (u 1), some (u 2)] [0, 1]
#guard !rangeFits [some (u 1), some (.int 8 false 2)] [0, 1]
#guard !rangeFits [some (u 1), none] [0, 1]
-- An empty range selects no element, and what lies beside it is not judged.
#guard rangeFits [some (u 1), none] []

end Typed

end ReturnReads
