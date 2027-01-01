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

It speaks of a selection only where it stands (`Realization.standsAt`): each
subscript and range within its base's length and each step of its base's shape. A position past the
length names no place the callee reads, and through a ring's slot map
`(head + i) mod cap` it is the slot of another offset. Two offsets of a ring
of two slots, 0 and 2, are proved distinct and are one slot
(`Fixtures/ComparedCalls.lean`).

A range a callee names in its row need not stand at the call: the callee forms
it, and EFF-5 asks nothing of its ends. Of a range whose upper end is past the
length, the judgment speaks of the elements below the length
(`Realization.belowAt`), which are what the states observe of it. Ends in the
other order leave none (`Fixtures/EntryRanges.lean`).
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

/-- What path `a` selects below the present length, at frame `fr` of machine
`m` and node `i` of function `fn`, where it ends in a range
(`Loc.belowLength`). -/
def Realization.belowAt [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (a : CodePath) : Option Sel :=
  ((r.states fn i).resolve a).bind fun l =>
    l.belowLength (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr)

/-- EFF-5's judgment of one call, in the store of the machine that makes it:
`site` is the call at node `i` of `fn`, `callee` its boundary. The path comparison also applies
when the host takes the arguments without entering a new activation.

- `apart`: two compared effects of which one writes name places that do not
  overlap, where both stand.
- `around`: a write that stands covers no storage a standing part of a path it
  is compared with ends at: its one place, or the base of its range
  (`Sel.clears`). A lookup that fails shows the value it was made in and
  nothing of its element, so the element's path need not stand. The elements
  of a range that a part ends at are not asked of: one range passed for two
  parameters may be read at one element and written at another.
- `below`: what a compared range holds below the present length is apart from
  what the other effect of its pair selects, that one a range past the length
  or not, and lies around no storage a standing part of the other's path ends
  at. -/
structure ComparedPathsApart [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (site : CallSite) (callee : Boundary T K) : Prop where
  apart : ∀ x y, (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
    (x.access.write || y.access.write) = true →
    r.standsAt m fr fn i x.access.path = true → r.standsAt m fr fn i y.access.path = true →
    ∀ p ∈ r.placesAt m fr fn i x.access.path, ∀ q ∈ r.placesAt m fr fn i y.access.path, p.overlaps q = false
  around : ∀ x y, ((x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args)
        (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site)) →
    y.access.write = true → r.standsAt m fr fn i y.access.path = true →
    ∀ n z, r.standsAt m fr fn i (x.access.path.upTo n) = true →
    r.selectedAt m fr fn i (x.access.path.upTo n) = some z → ∀ q ∈ r.placesAt m fr fn i y.access.path,
      q.covers z.storage = false
  below : ∀ x y, ((x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args)
        (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site)) →
    (x.access.write || y.access.write) = true → ∀ X, r.belowAt m fr fn i x.access.path = some X → ∀ p ∈ X.places,
    (∀ Y, ((r.standsAt m fr fn i y.access.path = true ∧ r.selectedAt m fr fn i y.access.path = some Y) ∨
      r.belowAt m fr fn i y.access.path = some Y) → ∀ q ∈ Y.places, p.overlaps q = false) ∧
    ∀ n z, r.standsAt m fr fn i (y.access.path.upTo n) = true →
      r.selectedAt m fr fn i (y.access.path.upTo n) = some z → p.covers z.storage = false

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
