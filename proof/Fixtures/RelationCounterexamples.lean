import Fixtures.Relations

/-!
# Instances that the statements of part L7 do not hold of, as written

Each section builds a setting and frames in which every hypothesis of one
statement of `Whitefoot/RelStatements.lean` holds and its conclusion does
not. The `#guard`s check the decidable hypotheses and the failed conclusion;
a comment gives each remaining hypothesis and why it holds. The proofs of
part L7 (item #509) correct each statement, and these instances then fail
the corrected statement's hypotheses or satisfy its conclusion.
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
  isEquality := tEquality
  variants := tVariants
  field := tField
  payloadField := tPayloadField
  accessible := tAccessible
  referent := tReferent
  element := tElement
  slot := tSlot
  hasMeasure ty m := m == "bits" || tHasMeasure ty m
  measure ty m w :=
    match m, w with
    | "bits", .int b _ _ => some (b : Int)
    | _, _ => tMeasure ty m w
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
-- The conclusion fails: bound to x, the relation holds; with the read in
-- place of the root, it does not.
#guard evalRel bitsSetting { yFrame with roots := xEntry :: yFrame.roots } xIsByte == some true
#guard evalRel bitsSetting yFrame (xIsByte.substMany [("x", .name "y")]) == some false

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
-- The conclusion fails: the requirement does not hold in the callee's frame.
#guard evalRel bitsSetting calleeFrame (.cmp .eq (bitsOf "x") (.lit 64 false 16)) == some false

/-! ## FormalBindingRefines: `unchanged` of an integer read

`KeepsUnwritten` fixes the integer a kept read gives at entry and at the
point, while `unchanged` compares the machine values, width included. -/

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
-- The conclusion fails: the formal's postcondition does not hold.
#guard evalRel setting widened (.unchanged kept) == some false

/-! ## FormalBindingRefines: a kept read through a route's field binder

`bindingOwed` judges a postcondition kept on its written body, while the
goal reads each field binder as the result's payload. A frame with a root of
the binder's name makes the written read a kept one, and the goal reads a
referent of a payload, which is no reference. -/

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

#guard (bindingOwed routedKeepsFormal quiet fun t => t.beq keptThroughBinder).isEmpty
#guard match evalVal setting binderFrame keptThroughBinder,
    evalVal setting binderFrame (.entry keptThroughBinder) with
  | some (.int 5), some (.int 5) => true
  | _, _ => false
-- The result holds `Branch`, and the goal there has no truth value.
#guard evalRel setting binderFrame (.isV (.name "res") false "Branch") == some true
#guard match routedKeepsFormal.ensures with
  | [e] =>
    match e.atResult "res" with
    | (.rel g, some "Branch") => evalRel setting binderFrame g == none
    | _ => false
  | _ => false

end RelCounter
