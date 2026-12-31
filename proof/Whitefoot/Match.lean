module

public import Whitefoot.Boundary

/-!
# Failures as values and match coverage (ERR-1, ERR-2)

A recoverable failure is an ordinary value, dispatched by a match, and a
match selects each value of its scrutinee's type by exactly one arm. An
integer type's values are counted, never listed.
-/

@[expose] public section


namespace Kernel

-- spec ERR-1 61e9892486730e92
-- spec ERR-2 0fdea8a8c7e35bbd
/-- Whether a labeled arm selects a value: it selects the values its labels
name [GRAM-12], a variant by its name and an integer by its decoded value.
A recoverable failure is an ordinary value of the prelude's failure or
absence enum [PRE-1], selected by an arm like any other: the machine has no
exception, unwinding or panic. -/
def Label.selects (l : Label) (variant : Option String) (int : Option Int) : Bool :=
  match l, variant, int with
  | .variant n, some v, _ => n == v
  | .int k, _, some i => k == i
  | _, _, _ => false

/-- What no arm of a match selects, two arms select, or an else arm fails to
select. -/
inductive Err2Why where
  /-- The variants no arm selects. -/
  | unselectedVariants (vs : List String)
  /-- An integer value no arm selects, the least. -/
  | unselectedInt (v : Int)
  /-- A value two arms select. -/
  | twice (l : Label)
  /-- The else arm selects nothing. -/
  | uselessElse
  deriving DecidableEq, Repr

-- spec ERR-2 3ed5ce7d8a0f80c7
/-- An ERR-2 rejection, at the match, with a repair [DIAG-5]. -/
structure Err2Fail where
  why : Err2Why
  deriving DecidableEq, Repr

/-- The first label that appears twice. -/
def firstRepeat : List Label → Option Label
  | [] => none
  | l :: rest => if rest.contains l then some l else firstRepeat rest

/-- The least integer from `lo` that a sorted list of distinct integers does
not hold. -/
def firstGap (lo : Int) : List Int → Int
  | [] => lo
  | k :: rest => if k == lo then firstGap (lo + 1) rest else lo

/-- Insert an integer into a sorted list. -/
def insertSortedInt (k : Int) : List Int → List Int
  | [] => [k]
  | x :: rest => if k ≤ x then k :: x :: rest else x :: insertSortedInt k rest

/-- The integers a list of labels names in a range. -/
def labelsIn (lo hi : Int) (labels : List Label) : List Int :=
  labels.filterMap fun
    | .int k => if decide (lo ≤ k) && decide (k ≤ hi) then some k else none
    | _ => none

-- spec ERR-2 587a2adbc729761c
-- spec ERR-2 acf2aacb5092969d
/-- ERR-2's judgment of a match over a scrutinee of type `t`, after
[GRAM-12]'s arm judgments: each value of the type is selected by exactly one
arm. Labeled arms select the values they name, and an else arm, at most one
and the last, every value no labeled arm names, and at least one. An enum's
values are its variants. An integer type's values are its decoded values,
max(T) − min(T) + 1 of them counted as an integer: a match with no else arm
over an 8-bit type names 256 values and one over a 64-bit type
18446744073709551616, so the judgment counts the distinct labels in range
and never lists the values. -/
def err2Check {T : Type} [TypeSys T] (t : T) (arms : List (List Label)) (hasElse : Bool) :
    Option Err2Fail :=
  let labels := arms.flatten
  match firstRepeat labels with
  | some l => some ⟨.twice l⟩
  | none =>
    match TypeSys.variants t, TypeSys.intRange t with
    | some vs, _ =>
      let missing := vs.filter fun v => !labels.contains (.variant v)
      if hasElse then (if missing.isEmpty then some ⟨.uselessElse⟩ else none)
      else if missing.isEmpty then none else some ⟨.unselectedVariants missing⟩
    | none, some (lo, hi) =>
      let ints := labelsIn lo hi labels
      let named : Int := ints.length
      let all : Int := hi - lo + 1
      if hasElse then (if named == all then some ⟨.uselessElse⟩ else none)
      else if named == all then none
      else some ⟨.unselectedInt (firstGap lo (ints.foldr insertSortedInt []))⟩
    | none, none => if hasElse then none else some ⟨.unselectedVariants []⟩

-- spec ERR-2 2aaccffad49c6110
/-- Coverage of a match in a generic function: it holds for every concrete
type the type parameter's bound permits [FN-2], each instance checked as
concrete code. -/
def err2ForBound {T : Type} [TypeSys T] (permitted : List T) (arms : List (List Label))
    (hasElse : Bool) : Option Err2Fail :=
  (permitted.map fun t => err2Check t arms hasElse).findSome? id

end Kernel
