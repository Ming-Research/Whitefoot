import Whitefoot.Modules.View

/-! # A place whose offsets are atoms (#1918, a probe of the types alone) -/

namespace OffsetFormProbe

open Kernel Kernel.Modules

namespace ByList
mutual
inductive Step where
  | field (name : String)
  | payload (variant field : String)
  | index (i : Atom)
  | range (lo hi : Atom)
  | referent
  deriving Repr, BEq, DecidableEq, Inhabited
inductive Place where
  | mk (base : String) (steps : List Step) (site : Site)
  deriving Repr, BEq, DecidableEq, Inhabited
inductive Atom where
  | lit (text : String) (suffix : TyW) (site : Site)
  | read (p : Place)
  | move (p : Place)
  | borrow (p : Place)
  deriving Repr, BEq, DecidableEq, Inhabited
end
end ByList

namespace ByStructure
mutual
inductive Step where
  | field (name : String)
  | index (i : Atom)
  | referent
structure Place where
  base : String
  steps : List Step := []
  site : Site
inductive Atom where
  | lit (text : String) (suffix : TyW) (site : Site)
  | read (p : Place)
end
def one (s : Site) : Place := { base := "x", site := s }
#guard (one default).steps.length == 0
end ByStructure

/-! A step that carries its offset's atom in a type of its own, the steps a
`List` only of the outer place. -/
namespace ByParameter
inductive StepOf (α : Type) where
  | field (name : String)
  | payload (variant field : String)
  | index (i : α)
  | range (lo hi : α)
  | referent
  deriving Repr, BEq, DecidableEq, Inhabited
inductive Atom where
  | lit (text : String) (suffix : TyW) (site : Site)
  | read (base : String) (steps : List (StepOf Atom)) (site : Site)
  | borrow (base : String) (steps : List (StepOf Atom)) (site : Site)
  deriving Repr, Inhabited
end ByParameter

/-! A decision written by hand, and a structural walk that types each nested
offset before the place that has it. -/
namespace ByHand
mutual
inductive Step where
  | field (name : String)
  | index (i : Atom)
  | range (lo hi : Atom)
  | referent
  deriving Repr, Inhabited
inductive Atom where
  | lit (text : String) (suffix : TyW) (site : Site)
  | read (p : Place)
  | borrow (p : Place)
  deriving Repr, Inhabited
structure Place where
  base : String
  steps : List Step := []
  site : Site
  deriving Repr, Inhabited
end

mutual
def Step.same : (a b : Step) → Decidable (a = b)
  | .field a, .field b => if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .index a, .index b => match a.same b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .range a c, .range b d => match a.same b, c.same d with
    | isTrue h, isTrue k => isTrue (by rw [h, k])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse k => isFalse (by simp [k])
  | .referent, .referent => isTrue rfl
  | .field _, .index _ | .field _, .range .. | .field _, .referent | .index _, .field _ | .index _, .range ..
  | .index _, .referent | .range .., .field _ | .range .., .index _ | .range .., .referent
  | .referent, .field _ | .referent, .index _ | .referent, .range .. => isFalse nofun
def stepsSame : (a b : List Step) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs => match a.same b, stepsSame as bs with
    | isTrue h, isTrue k => isTrue (by rw [h, k])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse k => isFalse (by simp [k])
  | [], _ :: _ | _ :: _, [] => isFalse nofun
def Place.same : (a b : Place) → Decidable (a = b)
  | ⟨a, as, s⟩, ⟨b, bs, t⟩ => match stepsSame as bs with
    | isTrue k => if h : a = b ∧ s = t then isTrue (by rw [h.1, h.2, k]) else isFalse (by simp; intro x _ y; exact h ⟨x, y⟩)
    | isFalse k => isFalse (by simp [k])
def Atom.same : (a b : Atom) → Decidable (a = b)
  | .lit a t s, .lit b u r => if h : a = b ∧ t = u ∧ s = r then isTrue (by rw [h.1, h.2.1, h.2.2]) else isFalse (by simpa using h)
  | .read a, .read b => match a.same b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .borrow a, .borrow b => match a.same b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .lit .., .read _ | .lit .., .borrow _ | .read _, .lit .. | .read _, .borrow _ | .borrow _, .lit ..
  | .borrow _, .read _ => isFalse nofun
end
instance : DecidableEq Atom := Atom.same
#guard decide (Atom.read { base := "x", steps := [.index (.read { base := "p", steps := [.referent], site := default })], site := default } =
  Atom.read { base := "x", steps := [.index (.read { base := "p", steps := [.referent], site := default })], site := default })

mutual
def Atom.depth : Atom → Nat
  | .lit .. => 0
  | .read p | .borrow p => p.depth + 1
def Place.depth : Place → Nat
  | ⟨_, ss, _⟩ => stepsDepth ss
def stepsDepth : List Step → Nat
  | [] => 0
  | s :: ss => s.depth + stepsDepth ss
def Step.depth : Step → Nat
  | .index a => a.depth
  | .range a b => a.depth + b.depth
  | _ => 0
end
#guard (Atom.read { base := "x", steps := [.index (.read { base := "p", steps := [.referent], site := default })], site := default }).depth == 2
example : (Atom.read ⟨"x", [.index (.lit "0" [] default)], default⟩).depth = 1 := by decide
end ByHand

end OffsetFormProbe
