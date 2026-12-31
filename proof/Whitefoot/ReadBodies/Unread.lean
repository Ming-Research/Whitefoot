module

public import Whitefoot.ReadBodies.Body
public import Whitefoot.ReadRecords.Core

/-!
# What the bodies of a program leave unread

`unreadBodies` and the bodies are two sides of one reading: a program has
bodies exactly where the list is empty (`bodies_iff_none_unread`), so no form
is passed over without an entry. A program with an entry gets no verdict of
chapter 7. An entry is no rejection, and it covers what the entry of a function
reaches: a statement that nothing reaches is refused by [FN-11].
-/

@[expose] public section


namespace Kernel.ReadBodies

variable {Ty : Type} [DecidableEq Ty]

/-- The points of a program's functions that have no reading, each with why. -/
def unreadBodies (inp : Inputs Ty) (place : Placing Ty := fun _ ds => .ok ds) : List UnreadPoint :=
  match readBodies inp place with
  | .ok _ => []
  | .error us => us

private theorem listed_nonempty {inp : Inputs Ty} {place : Placing Ty} {us : List UnreadPoint}
    (h : readBodies inp place = .error us) : us ≠ [] := by
  unfold readBodies at h
  dsimp only at h
  split at h
  · cases h
  · rename_i some_
    injection h with h
    intro none_
    exact some_ (List.isEmpty_iff.mpr (h.trans none_))

/-- A program has bodies exactly where nothing of it is unread. -/
theorem bodies_iff_none_unread (inp : Inputs Ty) (place : Placing Ty) :
    unreadBodies inp place = [] ↔ ∃ r, readBodies inp place = .ok r := by
  unfold unreadBodies
  cases h : readBodies inp place with
  | ok r => simp
  | error us => simp [listed_nonempty h]

/-- A form of a program that its bodies have no reading for: the function
that holds it, the text of its statement, and the form. -/
structure UnreadForm where
  fn : String
  site : Option Modules.Site
  form : Unread
  deriving Repr, DecidableEq, Inhabited

/-- The statement an unread point is of, at the span the trees of the source
give it. A function with no signature has no point, and none. -/
def UnreadPoint.span (src : Source) (u : UnreadPoint) : Option (Nat × Nat) :=
  (src.fn? u.fn).bind fun f => (stmtAt f.body u.pos).map fun s =>
    let at_ := ReadRecords.nodeSpan ([], "") s
    (at_.start, at_.stop)

/-- The unread forms of a program at the sites they are written at, where
`origin` gives the site of a function's span in the source. -/
def unreadForms (inp : Inputs Ty) (origin : String → Nat → Nat → Option Modules.Site)
    (place : Placing Ty := fun _ ds => .ok ds) : List UnreadForm :=
  ((unreadBodies inp place).map fun u =>
    { fn := u.fn, site := (u.span inp.src).bind fun (a, b) => origin u.fn a b, form := u.why }).eraseDups

end Kernel.ReadBodies
