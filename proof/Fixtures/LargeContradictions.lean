import Fixtures.Relations
import Whitefoot.ObligationProblem.TheoryProof

/-!
# Probes of contradiction among many inequalities

`#guard`s over `contra`, the question a join asks of its facts. What each set
holds is known from a point of it or from the sum of a few of its members. The
large sets bound the difference of every two of ten names. An elimination that
keeps each row it derives forms one for each path among the names and does not
end in the time of a build, so these also show that the compiled question drops
the rows that a parallel one implies (`theoryCanon_eq_quick`).
-/

namespace LargeContradictions

open Kernel

def contra : List Rel → Bool := ObligationProblem.contra RelProbe.setting

def name (i : Nat) : Term := .name s!"x{i}"

/-- The name `i` plus `a` is at most the name `j` plus `b`. -/
def atMost (i a j b : Nat) : Rel := .cmp .le (.add (name i) (.lit 64 false a)) (.add (name j) (.lit 64 false b))

/-- A value for each name. -/
def point (i : Nat) : Nat := i * i * 31 % 97

/-- What the bound on the names `i` and `j` leaves beyond `point`. -/
def slack (i j : Nat) : Nat := (i * 3701 + j * 1013 + i * j * 977) % 9973

/-- A bound on the difference of every two names, which `point` meets. -/
def bounds : List Rel :=
  (List.range 10).flatMap fun i => (List.range 10).filterMap fun j =>
    if i == j then none else some (atMost i (point j) j (point i + slack i j))

/-- Three bounds around the names 2, 5 and 8 that leave one less than
nothing. Every two of them can hold together. -/
def round : List Rel :=
  [atMost 2 (point 5) 5 (point 2), atMost 5 (point 8) 8 (point 5), atMost 8 (point 2 + 1) 2 (point 8)]

#guard !contra bounds
#guard contra (bounds ++ round)
#guard contra (round ++ bounds)
#guard (List.range 3).all fun k => !contra (round.eraseIdx k)

-- Of parallel bounds the least decides, wherever it stands.
#guard contra [atMost 0 0 1 9, atMost 0 0 1 2, atMost 0 0 1 5, atMost 1 3 0 0]
#guard !contra [atMost 0 0 1 9, atMost 0 0 1 3, atMost 0 0 1 5, atMost 1 3 0 0]
#guard !contra [atMost 0 0 1 2, atMost 1 2 0 0]

-- Over the square [-100,100]² the greatest sum is 200. A diagonal
-- cuts it at zero or at an interior bound. Each bound is attained.
private def square : List Rel :=
  [name 0, name 1].flatMap fun x =>
    [Rel.cmp .le (.lit 64 true (-100)) x, .cmp .le x (.lit 64 true 100)]

private def sum : Term := .add (name 0) (name 1)

private def upper (extra : List Rel) : Option Int :=
  ObligationProblem.sup RelProbe.setting (square ++ extra) sum

#guard upper [] == some 200
#guard upper [.cmp .le sum (.lit 64 true 0)] == some 0
#guard upper [.cmp .le sum (.lit 64 true (-7))] == some (-7)
#guard upper [.cmp .le sum (.lit 64 true (-201))] == none

end LargeContradictions
