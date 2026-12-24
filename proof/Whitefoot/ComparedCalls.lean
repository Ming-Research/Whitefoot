import Whitefoot.OwnStatements
import Whitefoot.Realize

/-!
# What EFF-5 gives of a call's arguments in the store (parts L6 and L8)

Acceptance judges the compared pairs of a call on the paths of the caller's
code. The states ask at the callee's entry that the places its signature names
are apart (`comparedApart`). `ArgumentsApart` is what chapter 9 gives of the
store at the step that passes the arguments: the compared places are apart,
and each row position has the value passed for it.
`StateProof/ComparedCalls.lean` proves `comparedApart` from it.

It speaks of a selection only where it stands: each subscript and range within
its base's length and each step of its base's shape. A position past the
length names no place the callee reads, and through a ring's slot map
`(head + i) mod cap` it is the slot of another offset. Two offsets of a ring
of two slots, 0 and 2, are proved distinct and are one slot
(`Fixtures/ComparedCalls.lean`).
-/

namespace Kernel

section

variable {T K P : Type}

/-- Whether path `a` meets, at frame `fr` of machine `m` and node `i` of
function `fn`, the conditions under which OWN-7's judgment speaks of its
places (`OverlapSound`): it resolves, and its subscripts, ranges and shapes
are within bounds in the machine's store. -/
def Realization.standsAt [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String)
    (i : Nat) (a : CodePath) : Bool :=
  ((r.states fn i).resolve a).any fun p =>
    boundsHold (r.states fn i).tc (r.val m fr) m.store fr.act p &&
      shapedAlong (r.states fn i).tc (r.val m fr) m.store fr.act p

/-- The path that ends after `n` steps of this one. -/
def CodePath.upTo (p : CodePath) (n : Nat) : CodePath := { p with steps := p.steps.take n }

/-- Where a step's position is the value the call names `v`, the resolved
step's symbol stands for `z` [EFF-2]. -/
def PositionIs (val : Valuation) (v : String) (z : Int) : RStep → StepR T → Prop
  | .index p, .index _ s | .index p, .segment _ s | .page p, .page _ s => p = v → (val s : Int) = z
  | .range a b, .range _ lo hi => (a = v → (val lo : Int) = z) ∧ (b = v → (val hi : Int) = z)
  | _, _ => True

/-- EFF-5's judgment of one call, in the store of the machine that makes it:
`site` is the call at node `i` of `fn`, `callee` its boundary and `args` what
the step passes.

- `apart`: two compared effects of which one writes name places that do not
  overlap, where both stand.
- `around`: a write that stands covers no place above one it is compared with.
  A lookup that fails shows the value it was made in and nothing of its
  element, so the element's path need not stand.
- `positions`: a position of a compared path that is a by-value argument is
  the integer passed for it. -/
structure ArgumentsApart [DecidableEq T] [ContractReads K] (r : Realization T P) (m : Machine P) (fr : Frame P)
    (fn : String) (i : Nat) (site : CallSite) (callee : Boundary T K) (args : List (String × Held)) : Prop where
  apart : ∀ x y, (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
    (x.access.write || y.access.write) = true →
    r.standsAt m fr fn i x.access.path = true → r.standsAt m fr fn i y.access.path = true →
    ∀ p ∈ r.placesAt m fr fn i x.access.path, ∀ q ∈ r.placesAt m fr fn i y.access.path, p.overlaps q = false
  around : ∀ x y, ((x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args)
        (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site)) →
    y.access.write = true → r.standsAt m fr fn i y.access.path = true →
    ∀ n, r.standsAt m fr fn i (x.access.path.upTo n) = true →
    ∀ p ∈ r.placesAt m fr fn i (x.access.path.upTo n), ∀ q ∈ r.placesAt m fr fn i y.access.path,
      q.covers p = false
  positions : ∀ (k : Nat) (move : Bool) (place : Option CodePath) (offsets : List CodePath) (v : String)
      (bits : Nat) (signed : Bool) (z : Int),
    site.args[k]? = some (.byValue move place offsets v) →
    (args.map (·.2))[k]? = some (.owned (.int bits signed z)) →
    ∀ e ∈ callAccesses callee site.args ++ footprint callee site.args, ∀ n s p t,
      (e.access.path.upTo n).steps.getLast? = some s →
      (r.states fn i).resolve (e.access.path.upTo n) = some p → p.steps.getLast? = some t →
      PositionIs (r.val m fr) v z s t

end

end Kernel
