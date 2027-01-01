module

public import Whitefoot.ArgumentPaths
public import Whitefoot.OwnStatements
public import Whitefoot.Realize

/-!
# What EFF-5 gives of a call's arguments in the store (parts L6 and L8)

Acceptance judges the compared pairs of a call on the paths of the caller's
code. The states ask at the callee's entry that the places its signature names
are apart (`comparedApart`). `ArgumentsApart` is what chapter 9 gives of the
store at the step that passes the arguments: the compared places are apart,
and each row position has the value passed for it.
`StateProof/ComparedCalls.lean` proves `comparedApart` from it.

It speaks of what a path selects during the call (`Loc.WalksTo`): each subscript
within its base's length and each step of its base's shape. A position past the
length names no place the callee reads, and through a ring's slot map
`(head + i) mod cap` it is the slot of another offset. Two offsets of a ring
of two slots, 0 and 2, are proved distinct and are one slot
(`Fixtures/ComparedCalls.lean`).

A range a callee names in its row need not stand at the call: the callee forms
it, and EFF-5 asks nothing of its ends. Of a range whose upper end is past the
length, the judgment speaks of the elements below the length
(`Sel.rangeBelow`), which are what the states observe of it. Ends in the
other order leave none (`Fixtures/EntryRanges.lean`).

A path that goes on below a window's `last` or `next` selects, during the call, in
any slot the call's removals or appends reach by it, and one that ends there may
be read as `filled` or `free` (`LocReached`) [WIN-2].
-/

@[expose] public section


namespace Kernel

section

variable {T K P : Type}

/-- A location without its last step: of a loop-header summary, without the
last step of its suffix. -/
def Loc.front : Loc T → Loc T
  | .path p => .path { p with steps := p.steps.dropLast }
  | .cover a t suffix measured => .cover a t suffix.dropLast measured

/-- What a location that ends in a range selects below the present length
(`Sel.rangeBelow`), where the location the range is taken of meets its bounds
and shapes and, of a loop-header summary, its target is one. The range's own
ends are not asked of. `RPlace.StandsBelow` says it of a path. -/
def Loc.belowLength [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (l : Loc T) : Option Sel :=
  match l.last? with
  | some (.range t lo hi) =>
    if l.front.heldAt tc val st act targets && l.front.targetHeld tc val st act targets then
      (l.front.select tc val st act targets).bind fun z => z.rangeBelow tc st t (val lo) (val hi)
    else none
  | _ => none

/-- What a location selects during a whole call, listed. -/
def Loc.walks [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (more : Bool) : Loc T → List Sel
  | .path p =>
    if p.steps.contains .deref then [] else
      (rootSel st act p.root).toList.flatMap fun u => walksAt tc val st true more u p.steps
  | .cover a t suffix measured =>
    if a.heldAt tc val st act && a.steps.all (fun s => !s.isNamed) &&
        (Loc.cover a t suffix measured).targetHeld tc val st act targets && !suffix.contains .deref then
      (targets t).toList.flatMap fun u => walksAt tc val st true more u suffix
    else []

/-- The list holds what the location selects. -/
theorem Loc.mem_walks [DecidableEq T] {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {more : Bool} {l : Loc T} {x : Sel} :
    x ∈ l.walks tc val st act targets more ↔ l.WalksTo tc val st act targets more x := by
  have listed : ∀ (o : Option Sel) (ts : List (StepR T)),
      x ∈ o.toList.flatMap (fun u => walksAt tc val st true more u ts) ↔
        ∃ u, o = some u ∧ WalkNow tc val st more u ts x := by
    intro o ts
    constructor
    · intro h
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp h
      exact ⟨u, Option.mem_toList.mp hu, mem_walksAt.mp hx⟩
    · intro ⟨u, hu, hx⟩
      exact List.mem_flatMap.mpr ⟨u, Option.mem_toList.mpr hu, mem_walksAt.mpr hx⟩
  cases l with
  | path p =>
    unfold Loc.walks
    dsimp only
    by_cases d : p.steps.contains .deref = true
    · rw [ite_eq_left d]
      exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd (List.contains_iff_mem.mp d) h.1⟩
    · rw [ite_eq_right d]
      exact (listed _ _).trans ⟨fun h => ⟨fun m => d (List.contains_iff_mem.mpr m), h⟩, fun h => h.2⟩
  | cover a t suffix measured =>
    have facts : (a.heldAt tc val st act && a.steps.all (fun s => !s.isNamed) &&
        (Loc.cover a t suffix measured).targetHeld tc val st act targets && !suffix.contains .deref) = true ↔
          a.heldAt tc val st act = true ∧ PlainSteps a.steps ∧
            (Loc.cover a t suffix measured).targetHeld tc val st act targets = true ∧ .deref ∉ suffix := by
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      constructor
      · intro ⟨⟨⟨held, plain⟩, target⟩, nd⟩
        exact ⟨held, fun s hs => (Bool.not_eq_true' _).mp (plain s hs), target,
          fun m => Bool.false_ne_true (nd.symm.trans (List.contains_iff_mem.mpr m))⟩
      · intro ⟨held, plain, target, nd⟩
        exact ⟨⟨⟨held, fun s hs => (Bool.not_eq_true' _).mpr (plain s hs)⟩, target⟩,
          Bool.eq_false_iff.mpr fun c => nd (List.contains_iff_mem.mp c)⟩
    unfold Loc.walks
    dsimp only
    by_cases c : (a.heldAt tc val st act && a.steps.all (fun s => !s.isNamed) &&
        (Loc.cover a t suffix measured).targetHeld tc val st act targets && !suffix.contains .deref) = true
    · rw [ite_eq_left c]
      obtain ⟨held, plain, target, nd⟩ := facts.mp c
      exact (listed _ _).trans ⟨fun h => ⟨held, plain, target, nd, h⟩, fun h => h.2.2.2.2⟩
    · rw [ite_eq_right c]
      exact ⟨fun h => absurd h List.not_mem_nil,
        fun ⟨held, plain, target, nd, _⟩ => absurd (facts.mpr ⟨held, plain, target, nd⟩) c⟩

/-- The beginnings of a location, each with whether the location goes on after it. -/
def Loc.cuts : Loc T → List (Loc T × Bool)
  | .path p => (List.range (p.steps.length + 1)).map fun k => (.path (p.take k), decide (k < p.steps.length))
  | .cover a t suffix measured => (List.range (suffix.length + 1)).map fun k =>
      (.cover a t (suffix.take k) measured, decide (k < suffix.length))

theorem Loc.mem_cuts {l c : Loc T} {more : Bool} :
    (c, more) ∈ l.cuts ↔ ∃ tail, l = c.extend tail ∧ more = !tail.isEmpty := by
  have rest : ∀ (ss : List (StepR T)) (k : Nat), ∃ tail, ss = ss.take k ++ tail ∧
      decide (k < ss.length) = !tail.isEmpty := by
    intro ss k
    refine ⟨ss.drop k, (List.take_append_drop k ss).symm, ?_⟩
    cases d : ss.drop k with
    | nil => exact decide_eq_false (Nat.not_lt.mpr (List.drop_eq_nil_iff.mp d))
    | cons a as =>
      refine decide_eq_true (Nat.lt_of_not_le fun le => ?_)
      rw [List.drop_eq_nil_iff.mpr le] at d
      cases d
  have back : ∀ as tail : List (StepR T), as.length ∈ List.range ((as ++ tail).length + 1) ∧
      (as ++ tail).take as.length = as ∧ decide (as.length < (as ++ tail).length) = !tail.isEmpty := by
    intro as tail
    refine ⟨List.mem_range.mpr (by rw [List.length_append]; omega), List.take_left, ?_⟩
    cases tail with
    | nil => exact decide_eq_false (by rw [List.append_nil]; exact Nat.lt_irrefl _)
    | cons b bs => exact decide_eq_true (by rw [List.length_append, List.length_cons]; omega)
  cases l with
  | path p =>
    constructor
    · intro h
      obtain ⟨k, _, eq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨tail, same, flag⟩ := rest p.steps k
      exact ⟨tail, congrArg (fun ss => Loc.path ⟨p.root, ss⟩) same, flag⟩
    · intro ⟨tail, eq, flag⟩
      cases c with
      | path q =>
        obtain rfl := Loc.path.inj eq
        obtain ⟨mem, cut, long⟩ := back q.steps tail
        exact List.mem_map.mpr ⟨q.steps.length, mem,
          Prod.ext (congrArg (fun ss => Loc.path ⟨q.root, ss⟩) cut) (long.trans flag.symm)⟩
      | cover => cases eq
  | cover a t suffix measured =>
    constructor
    · intro h
      obtain ⟨k, _, eq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨tail, same, flag⟩ := rest suffix k
      exact ⟨tail, congrArg (fun ss => Loc.cover a t ss measured) same, flag⟩
    · intro ⟨tail, eq, flag⟩
      cases c with
      | path => cases eq
      | cover a' t' s' measured' =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Loc.cover.inj eq
        obtain ⟨mem, cut, long⟩ := back s' tail
        exact List.mem_map.mpr ⟨s'.length, mem,
          Prod.ext (by
          show Loc.cover _ _ (List.take _ _) _ = Loc.cover _ _ _ _
          rw [cut]) (long.trans flag.symm)⟩

/-- EFF-5's judgment of one call, in the store of the machine that makes it:
`site` is the call at node `i` of `fn`, `callee` its boundary. The path comparison also applies
when the host takes the arguments without entering a new activation.

- `apart`: what two compared effects of which one writes name during the call is
  apart, and a write covers no storage a beginning of the other's path ends at: its
  one place, or the base of its range (`Loc.WalksApart`). A lookup that fails shows
  the value it was made in and nothing of its element, so the element's path need
  not select anything. Each of the two may be read as the call reaches it
  (`LocReached`).
- `plain`: the location of a reference the call passes has no step that names a
  window's part, a number or a count, since a reference is to none of them. -/
structure ComparedPathsApart [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (site : CallSite) (callee : Boundary T K) : Prop where
  apart : ∀ x y, ((x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args)
        (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site)) →
    (x.access.write || y.access.write) = true →
    ∀ lx ly, (r.states fn i).resolve x.access.path = some lx → (r.states fn i).resolve y.access.path = some ly →
    ∀ lx' ly', LocReached lx lx' → LocReached ly ly' →
      Loc.WalksApart (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) lx' ly'
  plain : ∀ paths a l, CallArg.ref paths ∈ site.args → a ∈ paths → (r.states fn i).resolve a = some l →
    PlainSteps l.allSteps

/-- For a call or start that passes bindings to a new activation, a position
of a compared path that is a by-value argument is the integer passed for it. -/
structure ArgumentsApart [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (site : CallSite) (callee : Boundary T K) (args : List (String × Held)) : Prop
    extends ComparedPathsApart r m fr fn i site callee where
  positions : ∀ (k : Nat) (move : Bool) (place : Option CodePath) (offsets : List CodePath) (v : String)
      (bits : Nat) (signed : Bool) (z : Int),
    site.args[k]? = some (.byValue move place offsets v) →
    (args.map (·.2))[k]? = some (.owned (.int bits signed z)) →
    ∀ e ∈ callAccesses callee site.args ++ footprint callee site.args, ∀ n s l t,
      (e.access.path.upTo n).steps.getLast? = some s →
      (r.states fn i).resolve (e.access.path.upTo n) = some l → l.last? = some t →
      PositionIs (r.val m fr) v z s t

end

end Kernel
