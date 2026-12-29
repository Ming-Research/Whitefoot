import Whitefoot.ConcurrencyProof.VariedStore

namespace SiblingRead
open Kernel

def count : Place := ⟨.binding ([], 0) "s", [0]⟩
def other : Place := ⟨count.root, [1]⟩
def parent : Place := ⟨count.root, []⟩

def observed (p : Place) : Machine Unit :=
  { trace := #[{ strand := [], origin := [], kind := .access { kind := .read, place := p } }] }

def quiet (p : Place) : Prop :=
  Varied.QuietAt (· = count) 0 (observed p)

example : quiet other := by
  simp [quiet, Varied.QuietAt, Place.overlaps, Place.covers, observed, other, count]
  decide

example : ¬ quiet parent ∧ ¬ quiet count := by
  simp [quiet, Varied.QuietAt, Place.overlaps, Place.covers, observed, parent, count]

end SiblingRead
