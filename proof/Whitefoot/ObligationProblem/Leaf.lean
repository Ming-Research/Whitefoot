module

public import Whitefoot.StateCode
public import Whitefoot.Derivation

/-!
# The integers a value holds along part L9's paths (parts L8 and L9)

A problem of part L9 gives each version an integer along each concrete path
(`Der.Interp.mem`). `leaf` is that integer for a value of the machine: the
integer at a path of fields, payload fields and offsets, a measure, or a
tag, and 0 where the path reaches none of them. The labels of a path are
numbers; `Labels` says which selection each is.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal)

/-- What a label of a path selects: a field, a payload field of a variant, a
measure, or the number of the variant held; and two questions a read's
definedness asks, whether the path reaches a value in its type's range, and
whether that value has a measure. The answers are 1 and 0, so a write and a
join carry them from version to version as they do any other integer. -/
inductive Label where
  | field (f : String)
  | payload (v f : String)
  | measure (m : String)
  | tag
  | present
  | floatAt (width : Nat)
  | measured (m : String)
  deriving DecidableEq, Repr

/-- The labels of a problem's paths, each by its place. -/
abbrev Labels := List Label

/-- The step into a value a step of a path makes; a measure and a tag make
none. -/
def partStep (L : Labels) : PathVal → Option ObservationStep
  | .sub z => some (.index z)
  | .sel n =>
    match L[n]? with
    | some (.field f) => some (.field f)
    | some (.payload v f) => some (.payload v f)
    | _ => none

/-- The integer an owned value is, the bits of a float, or 0. -/
def intLeaf : Owned → Int
  | .int _ _ z => z
  | .float _ b => b
  | _ => 0

/-- A partially observed part need not have the whole base's type. Check
the representation of the operand at the part itself. -/
def floatAt (n : Nat) : Owned → Int
  | .float k _ => if k = n then 1 else 0
  | _ => 0

/-- The integer a measure, a tag or a question gives at the end of a path, or
0. -/
def endLeaf (σ : StateSetting) (L : Labels) (w : Owned) (ty : σ.Ty) : PathVal → Int
  | .sub _ => 0
  | .sel n =>
    match L[n]? with
    | some (.measure m) => (σ.measure ty m w).getD 0
    | some .tag => ((w.tag?.getD 0 : Nat) : Int)
    | some .present => if inTypeRange σ (.owned w) ty then 1 else 0
    | some (.floatAt k) => floatAt k w
    | some (.measured m) => if (σ.measure ty m w).isSome then 1 else 0
    | _ => 0

/-- The integer a value of a type holds along a path, or 0. -/
def leaf (σ : StateSetting) (L : Labels) : List PathVal → Owned → σ.Ty → Int
  | [], w, _ => intLeaf w
  | s :: q, w, ty =>
    match partStep L s with
    | some o =>
      match o.part σ w ty with
      | some (t, el) =>
        match w.at? t with
        | some w' => leaf σ L q w' el
        | none => 0
      | none => 0
    | none => if q.isEmpty then endLeaf σ L w ty s else 0

/-- The machine path a path of steps into parts takes in a value, and the
type it reaches; the last part may hold no value. -/
def reach (σ : StateSetting) (L : Labels) : List PathVal → Owned → σ.Ty → Option (Path × σ.Ty)
  | [], _, ty => some ([], ty)
  | s :: q, w, ty =>
    match partStep L s with
    | some o =>
      match o.part σ w ty with
      | some (t, el) =>
        if q.isEmpty then some (t, el)
        else
          match w.at? t with
          | some w' => (reach σ L q w' el).map fun r => (t ++ r.1, r.2)
          | none => none
      | none => none
    | none => none

/-- The integer a held content has along a path: that of the value it owns,
or 0. -/
def leafHeld (σ : StateSetting) (L : Labels) (h : Option Held) (ty : σ.Ty) (q : List PathVal) : Int :=
  match h with
  | some (.owned w) => leaf σ L q w ty
  | _ => 0

/-- The place of a label among the labels. -/
def labelAt (L : Labels) (l : Label) : Option Nat :=
  match L with
  | [] => none
  | x :: xs => if x = l then some 0 else (labelAt xs l).map (· + 1)

/-- The label a step of a symbolic path selects, where it is no subscript. -/
def Label.ofStep : SStep → Option Label
  | .field f => some (.field f)
  | .payload v f => some (.payload v f)
  | .index _ => none

/-- A symbolic path as a concrete one, its subscripts having the integers
`idx` gives. -/
def concrete (L : Labels) (idx : String → Int) : SPath → Option (List PathVal)
  | [] => some []
  | .index x :: rest => (concrete L idx rest).map (.sub (idx x) :: ·)
  | s :: rest =>
    match (Label.ofStep s).bind (labelAt L), concrete L idx rest with
    | some n, some q => some (.sel n :: q)
    | _, _ => none

end Kernel.ObligationProblem
