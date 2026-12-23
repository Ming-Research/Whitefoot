import Whitefoot.RelStatements
import Fixtures.Relations

/-!
# Instances the statements of part L7 did not hold of as first written

Each section builds a setting and frames in which every hypothesis of one
statement of `Whitefoot/RelStatements.lean`, as part L7 first wrote it, held
and its conclusion did not. The `#guard`s check the decidable hypotheses;
a comment gives each remaining hypothesis and why it holds. Each section
then checks what the corrected model or statement gives on its instance: a
hypothesis the corrected statement adds fails, or the conclusion holds.
`research/investigations/spec-redesign/LEAN-L7.md` names each correction.
-/

namespace RelCounter

open Kernel RelProbe

/-! ## InstanceIsSubstitution: a measure of an integer value

A relation reads an integer as its mathematical value [REL-2], so the
hypothesis that the read gives the root's value fixes only the integer, not
the width. A setting whose `measure` reads the width of an integer value then
tells the root apart from the read. -/

/-- The probes' setting, with a measure `bits` of every integer value. -/
def bitsSetting : RelSetting where
  Ty := T
  sameTy a b := a == b
  named := tNamed
  int := T.int
  isInteger := isInt
  unsigned
    | .int _ false => true
    | _ => false
  isEquality := tEquality
  variants := tVariants
  field := tField
  payloadField := tPayloadField
  accessible := tAccessible
  referent := tReferent
  element := tElement
  slotsPath := tSlotsPath
  slot := tSlot
  hasMeasure ty m := m == "bits" || tHasMeasure ty m
  measure ty m w :=
    match w with
    | .int b _ _ => some (b : Int)
    | _ => tMeasure ty m w
  History := List Root
  refValid h r := h.contains r
  rowType := tRowType
  rowTotal := tRowTotal
  rowQuery := tRowQuery
  rowValue := tRowValue
  constant := tConstant
  Carried := String
  carries := tCarries

/-- A frame whose root `y` holds the 16-bit integer 0. -/
def yFrame : RelFrame bitsSetting :=
  { entry := {}, now := {}, history := [],
    roots := [{ name := "y", root := rootOf "y", held := .owned (.int 16 false 0), ty := u64 }] }

/-- The root `x` bound to the 8-bit integer 0. -/
def xEntry : RootEntry bitsSetting :=
  { name := "x", root := rootOf "x", held := .owned (.int 8 false 0), ty := u64 }

/-- Whether a type of the setting is `u64`. -/
def isU64 (t : T) : Bool := t == u64

def bitsOf (x : String) : Term := .measure (.name x) "bits"

def xIsByte : Rel := .cmp .eq (bitsOf "x") (.lit 64 false 8)

-- The hypotheses: the read `y` is a read whose value is x's value, 0, and
-- whose type is x's; no read of the relation has an entry former; x is no
-- bound variable.
#guard (Term.name "y").isRead
#guard match evalVal bitsSetting yFrame (.name "y"), Val.ofOwned (.int 8 false 0) with
  | some (.int a), .int b => a == b
  | _, _ => false
#guard match typeOf bitsSetting yFrame.tyOf (.name "y") with
  | some t => isU64 t
  | none => false
#guard xIsByte.reads.all (·.hasEntry == false)
#guard (List.lookup "x" yFrame.bound).isNone
-- Bound to x, the relation holds; with the read in place of the root, it
-- does not.
#guard evalRel bitsSetting { yFrame with roots := xEntry :: yFrame.roots } xIsByte == some true
#guard evalRel bitsSetting yFrame (xIsByte.substMany [("x", .name "y")]) == some false
-- The statement now requires a setting in which no integer value has a
-- measure, and this setting gives one.
example : ¬ RelSetting.IntsHaveNoMeasure bitsSetting := fun h => nomatch h u64 "bits" 8 false 0

/-! ## OwedInstancesHold: the same measure at a call

A call `f(y)` to `fn f(x: u64) requires bits(x) == 16`: the caller's
argument is the 16-bit 0 and the callee's parameter the 8-bit 0. -/

def callCtx : PlaceCtx bitsSetting := { params := [("x", u64)] }

def bitsSixteen : Stated := .rel (.cmp .eq (bitsOf "x") (.lit 64 false 16))

def cxCallee : Contract := { params := ["x"], result := "r", requires := [bitsSixteen], ensures := [] }

def calleeFrame : RelFrame bitsSetting :=
  { entry := {}, now := {}, history := [], roots := [xEntry] }

-- The requirement is formed at the requirement place over the parameters.
#guard (statedFailure bitsSetting callCtx .requirement bitsSixteen).isNone
-- What the call owes is one obligation, which holds in the caller's frame,
-- so a derivation that derives exactly the obligations holding in the
-- caller's frame (`derives _ o` true where `o` is a `holds` of a relation
-- `evalRel` makes true there, `models _ g` where `g` is the caller's frame)
-- is sound and derives it. ArgsBind holds: one parameter and one argument,
-- no bound variable, all four stores empty, the callee's one root is the
-- parameter, no root takes a const's name, and the argument `y` is a read of
-- the caller's type `u64` whose value is the parameter's integer, 0.
#guard match owedAtCall cxCallee [.name "y"] with
  | [.holds .requirement 0 (.rel r) none] => evalRel bitsSetting yFrame r == some true
  | _ => false
#guard match typeOf bitsSetting yFrame.tyOf (.name "y") with
  | some t => isU64 t
  | none => false
-- The requirement does not hold in the callee's frame; the statement now
-- requires a setting in which no integer value has a measure, as in the
-- section above.
#guard evalRel bitsSetting calleeFrame (.cmp .eq (bitsOf "x") (.lit 64 false 16)) == some false

/-! ## FormalBindingRefines: `unchanged` of an integer read

`KeepsUnwritten` fixes the integer a kept read gives at entry and at the
point, while `unchanged` compared the machine values, width included; it now
compares integers by their mathematical values [REL-2]. -/

def cell : Place := ⟨rootOf "cell", []⟩

def widened : RelFrame setting :=
  { entry := { roots := [(rootOf "cell", .owned (.int 8 false 5))] },
    now := { roots := [(rootOf "cell", .owned (.int 64 false 5))] },
    history := [rootOf "p"],
    roots := [{ name := "p", root := rootOf "p", held := .ref cell, ty := .ref u64 }] }

def kept : Term := .deref (.name "p")

def keepsFormal : Contract :=
  { params := ["p"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.unchanged kept) }] }

def quiet : Contract := { params := ["q"], result := "out", requires := [], ensures := [] }

-- The binding owes nothing, so every derivation derives what it owes, and
-- one that derives nothing is sound.
#guard (bindingOwed keepsFormal quiet fun t => t.beq kept).isEmpty
-- KeepsUnwritten: the one kept read gives 5 at the point and at entry.
#guard match evalVal setting widened kept, evalVal setting widened (.entry kept) with
  | some (.int 5), some (.int 5) => true
  | _, _ => false
-- The formal's postcondition holds.
#guard evalRel setting widened (.unchanged kept) == some true

/-! ## FormalBindingRefines: a kept read through a route's field binder

`bindingOwed` judged a postcondition kept on its written body, while the
goal reads each field binder as the result's payload. A frame with a root of
the binder's name made the written read a kept one, and the goal reads a
referent of a payload, which is no reference. It now judges the goal, whose
read is not kept, so the postcondition is owed. -/

def routedKeepsFormal : Contract :=
  { params := ["p"], result := "res", requires := [],
    ensures := [{ route := some { result := none, variant := "Branch",
                                  binds := [{ field := "c", bound := "cc" }] },
                  body := .rel (.cmp .eq (.deref (.name "cc")) (.entry (.deref (.name "cc")))) }] }

def binderFrame : RelFrame setting :=
  { entry := { roots := [(rootOf "cell", .owned (u 5))] },
    now := { roots := [(rootOf "cell", .owned (u 5))] },
    history := [rootOf "cc"],
    roots := [{ name := "cc", root := rootOf "cc", held := .ref cell, ty := .ref u64 },
              { name := "res", root := rootOf "res", held := .owned (branch 7 9), ty := .insn }] }

def keptThroughBinder : Term := .deref (.name "cc")

#guard !(bindingOwed routedKeepsFormal quiet fun t => t.beq keptThroughBinder).isEmpty
#guard match evalVal setting binderFrame keptThroughBinder,
    evalVal setting binderFrame (.entry keptThroughBinder) with
  | some (.int 5), some (.int 5) => true
  | _, _ => false
-- The result holds `Branch`, and the goal there has no truth value, so
-- only a derivation can give it.
#guard evalRel setting binderFrame (.isV (.name "res") false "Branch") == some true
#guard match routedKeepsFormal.ensures with
  | [e] =>
    match e.atResult "res" with
    | (.rel g, some "Branch") => evalRel setting binderFrame g == none
    | _ => false
  | _ => false

/-! ## FormalBindingRefines: an entry former inside an entry former

`framed` sees through every former (`dropEntry`) and `normAt` collapses a
nested one, while `evalVal` read `entry(entry(P.len))` through its general
arm, which forms no read of a measure. It now reads a nested former as one
[MSR-3]. -/

def keptLen : Term := .measure (.deref (.name "keep")) "len"

def nestedFormal : Contract :=
  { params := ["keep"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.cmp .eq keptLen (.entry (.entry keptLen))) }] }

#guard (bindingOwed nestedFormal quiet fun t => t.beq keptLen).isEmpty
#guard match evalVal setting fr keptLen, evalVal setting fr (.entry keptLen) with
  | some (.int 1), some (.int 1) => true
  | _, _ => false
#guard evalRel setting fr (.cmp .eq keptLen (.entry (.entry keptLen))) == some true

/-! ## FormalBindingRefines: `unchanged` of a bare name

A const with no place in the store at the point folds to its integer, so
`KeepsUnwritten` holds of it, while `unchanged` reads its place. `bindingOwed`
now keeps an `unchanged` only of a read of a referent, which is what REL-5
condition 2 forms, so this postcondition is owed. -/

def constOnlyAtEntry : RelFrame setting :=
  { entry := { roots := [(.constant "N", .owned (u 8))] }, now := {}, history := [], roots := [] }

def unchangedConstFormal : Contract :=
  { params := ["p"], result := "res", requires := [],
    ensures := [{ route := none, body := .rel (.unchanged (.name "N")) }] }

#guard !(bindingOwed unchangedConstFormal quiet fun t => t.beq (.name "N")).isEmpty
#guard match evalVal setting constOnlyAtEntry (.name "N"),
    evalVal setting constOnlyAtEntry (.entry (.name "N")) with
  | some (.int 8), some (.int 8) => true
  | _, _ => false
#guard evalRel setting constOnlyAtEntry (.unchanged (.name "N")) == none

/-! ## InstanceIsSubstitution: a step from a bound variable

`readAt` of a name ignored the frame's bound variables, so a read that
began at a bound variable read a root of the same name. A bound variable is
an integer and now starts no read [REL-3], so both sides have no truth
value. -/

/-- Whether two of the probes' types are one. -/
def sameT (a b : T) : Bool := a == b

def shadowFrame : RelFrame setting :=
  { entry := {}, now := {}, history := [], bound := [("y", 0)],
    roots := [{ name := "y", root := rootOf "y", held := .owned (pairV 0 0 0), ty := .pair }] }

def signedX : RootEntry setting :=
  { name := "x", root := rootOf "x", held := .owned (.int 64 true 0), ty := .int 64 true }

def loOfX : Rel := .cmp .eq (.field (.name "x") "lo") (.lit 64 false 0)

#guard match evalVal setting shadowFrame (.name "y") with
  | some (.int 0) => true
  | _ => false
#guard match typeOf setting shadowFrame.tyOf (.name "y") with
  | some t => sameT t (.int 64 true)
  | none => false
#guard loOfX.reads.all (·.hasEntry == false)
#guard (List.lookup "x" shadowFrame.bound).isNone
#guard evalRel setting { shadowFrame with roots := signedX :: shadowFrame.roots } loOfX == none
#guard evalRel setting shadowFrame (loOfX.substMany [("x", .name "y")]) == none

/-! ## OwedInstancesHold: a bound variable named as a parameter

A setting in which every type has a measure `len`, so that the bound
variable's `len` is formed; it gives no integer value a measure. -/

def lenSetting : RelSetting where
  Ty := T
  sameTy a b := a == b
  named := tNamed
  int := T.int
  isInteger := isInt
  unsigned
    | .int _ false => true
    | _ => false
  isEquality := tEquality
  variants := tVariants
  field := tField
  payloadField := tPayloadField
  accessible := tAccessible
  referent := tReferent
  element := tElement
  slotsPath := tSlotsPath
  slot := tSlot
  hasMeasure _ m := m == "len"
  measure := tMeasure
  History := List Root
  refValid h r := h.contains r
  rowType := tRowType
  rowTotal := tRowTotal
  rowQuery := tRowQuery
  rowValue := tRowValue
  constant := tConstant
  Carried := String
  carries := tCarries

def shadowingRequirement : Stated :=
  .range { name := "R", binders := [{ var := "p", lo := .lit 64 false 0, hi := .lit 64 false 1 }],
           guards := [], concl := [.cmp .eq (.measure (.name "p") "len") (.lit 64 false 0)] }

def shadowCallee : Contract :=
  { params := ["p"], result := "r", requires := [shadowingRequirement], ensures := [] }

def shadowCalleeFrame : RelFrame lenSetting :=
  { entry := {}, now := {}, history := [],
    roots := [{ name := "p", root := rootOf "p", held := .owned (arrV [1]), ty := .arr u64 }] }

def shadowCallerFrame : RelFrame lenSetting :=
  { entry := {}, now := {}, history := [],
    roots := [{ name := "a", root := rootOf "a", held := .owned (arrV [1]), ty := .arr u64 }] }

-- The requirement is formed at the requirement place over the parameter.
#guard (statedFailure lenSetting { params := [("p", .arr u64)] } .requirement shadowingRequirement).isNone
-- What the call owes holds in the caller: the renamed bound variable's
-- `len` is not defined there, so the conclusion is owed nowhere.
#guard match owedAtCall shadowCallee [.name "a"] with
  | [.holds .requirement 0 s none] => decideStated lenSetting shadowCallerFrame s
  | _ => false
-- In the callee the bound variable now starts no read, so its `len` is not
-- defined there either, and the requirement holds.
#guard decideStated lenSetting shadowCalleeFrame shadowingRequirement

end RelCounter
