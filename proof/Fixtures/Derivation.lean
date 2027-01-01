import Whitefoot.Derivation

/-!
# Problems of the one derivation, written out

Each problem is written by hand as the state at its obligation's point
would give it (parts L7 and L8 will form such problems from a program), and
each `#guard` fails the build when the derivation of part L9 gives another
outcome than the one stated. They are DER-1 step 3's arithmetic, the
exclusion gaps, the rows of chapter 11 in
`research/investigations/spec-redesign/CHAPTER-11.md`, conformance cases
whose verdict an obligation's outcome decides, the ceilings of DER-2 and
the levels and order of trials. `research/investigations/spec-redesign/LEAN-L9.md` says
which case each problem stands in for.
-/

namespace DerProbe

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

def k (c : Int) : Affine := Affine.ofConst c

def sc (c : Int) (e : Affine) : Affine := Affine.scale c e

/-- The range of `u64`. -/
def u64 : Int := 18446744073709551615

/-- One less than a multiple of every number up to 30, so the last element of
a list of up to 30 elements. -/
def lastOf30 : Nat := 2329089562799

/-- Three strategies: the first of each choice, the last, and one that mixes
them, for the equality or read pair solved next, the atom solved for, the
atom eliminated, and what a set of literals is settled by next. -/
def sFirst : Strategy := Strategy.canon

def sLast : Strategy := ⟨TheoryChoice.last, fun _ => lastOf30⟩

def sMid : Strategy :=
  ⟨⟨fun l => l.length / 2, fun l => l.length / 2, fun l => l.length / 2⟩, fun ls => 7 * ls.length + 3⟩

def strategies : List Strategy := [sFirst, sLast, sMid]

/-- The outcome under every strategy, when they agree. -/
def outcome (p : Problem) : Option Outcome :=
  match strategies.map (fun s => derive s p) with
  | o :: rest => if rest.all (· == o) then some o else none
  | [] => none

/-! ## DER-1 step 3 -/

-- `x != 2` proves `2x != 4`: the negation `2x - 4 == 0` is solved to
-- `x == 2`, where the two sides of `x - 2 != 0` agree.
def twoX : Problem :=
  { facts := [([], .ne (v 0 - 2))], goal := .rel (.ne (sc 2 (v 0) - 4)), next := 1 }

#guard outcome twoX == some .proved
#guard basis TheoryChoice.first twoX

-- The kernel evaluates the derivation, so a proof can decide an outcome.
theorem twoX_proved : deriveCanon twoX = .proved := by decide +kernel

-- `x == 3z, x == -2y, x == 3` (x = 0, y = 1, z = 2) has no integer
-- solution, solved in either order.
def chainEqs : List Lit :=
  [.eq (v 0 - sc 3 (v 2)), .eq (v 0 + sc 2 (v 1)), .eq (v 0 - 3)]

#guard theory TheoryChoice.first [] chainEqs
#guard theory TheoryChoice.last [] chainEqs

-- `i == 2k, j == 2m + 1, i == j` (i = 0, k = 1, j = 2, m = 3): no integer
-- solution, though a rational one.
def parity : List Lit :=
  [.eq (v 0 - sc 2 (v 1)), .eq (v 2 - sc 2 (v 3) - 1), .eq (v 0 - v 2)]

#guard theory TheoryChoice.first [] parity
#guard theory TheoryChoice.last [] parity

-- `2y + 1 <= x <= 2y + 1, 2z <= x <= 2z` (x = 0, y = 1, z = 2) as
-- inequalities: eliminating `x` derives `2(y - z) + 1 <= 0` and its mirror,
-- which are not tightened again, so the set has a rational solution and is
-- not contradictory.
def oddEven : List Lit :=
  [.le (sc 2 (v 1) + 1 - v 0), .le (v 0 - sc 2 (v 1) - 1), .le (sc 2 (v 2) - v 0), .le (v 0 - sc 2 (v 2))]

#guard !theory TheoryChoice.first [] oddEven
#guard !theory TheoryChoice.last [] oddEven

-- `2x <= 1, 2x >= 1`: tightened, `x <= 0` and `x >= 1`.
def half : List Lit := [.le (sc 2 (v 0) - 1), .le (1 - sc 2 (v 0))]

#guard theory TheoryChoice.first [] half

-- `x <= 1` with `2x != 2` is `x <= 0`, against `x >= 1`; `2x != 3` holds of
-- every integer and makes no bound strict. `2x <= 3` is `x <= 1` first, and
-- an excluded set takes its bound past each member in turn.
def strictSets : List (List Lit) :=
  [[.le (v 0 - 1), .ne (sc 2 (v 0) - 2), .le (1 - v 0)],
   [.le (sc 2 (v 0) - 3), .ne (1 - v 0), .le (1 - v 0)],
   [.le (v 0 - 2), .excl (v 0) [1, 2], .le (1 - v 0)],
   [.eq (v 0 - v 1 - v 2), .le (v 1 + v 2 - 1), .ne (v 0 - 1), .le (1 - v 0)]]

def looseSets : List (List Lit) :=
  [[.le (v 0 - 1), .ne (sc 2 (v 0) - 3), .le (1 - v 0)],
   [.le (v 0 - 2), .excl (v 0) [2], .le (1 - v 0)],
   [.le (v 0 - 2), .excl (v 0) [1], .le (1 - v 0)]]

#guard strictSets.all (theory TheoryChoice.first []) && strictSets.all (theory TheoryChoice.last [])
#guard !looseSets.any (theory TheoryChoice.first []) && !looseSets.any (theory TheoryChoice.last [])

-- A domain atom in both polarities, with components that are one value.
#guard theory TheoryChoice.first [] [.dom 3 [v 0, v 1] true, .dom 3 [v 0, v 1] false]
#guard !theory TheoryChoice.first [] [.dom 3 [v 0, v 1] true, .dom 3 [v 0, v 2] false]
#guard theory TheoryChoice.first [] [.dom 3 [v 0, v 1] true, .dom 3 [v 0, v 2] false, .eq (v 1 - v 2)]

-- A range fact whose conclusion is a truth row over a domain atom of its
-- bound variable, `forall (k in 0..n): P(k) xor k == 0`, read at `a[0]` and
-- `a[1]`. Its instances say that `P(0)` is false and `P(1)` true, which is no
-- contradiction, as the components are the values 0 and 1. Atoms: 0 `n`, 1
-- `a[0]`, 2 `a[1]`, 3 `x`; placeholders 10 `k` and 11 `a[k]`. The goal
-- `x == 1` is about a value nothing constrains, so it is open.
def domXor : Problem :=
  { facts := [([], .eq (v 0 - 2))],
    schemas := [{ vars := [⟨10, 0, some (v 0)⟩],
                  concls := [(.bxor (.dom 5 [v 10] true) (.eq (v 10)), [])],
                  reads := [⟨11, 0, [.sub (v 10)]⟩] }],
    reads := [⟨1, 0, [.sub 0]⟩, ⟨2, 0, [.sub 1]⟩],
    goal := .rel (.eq (v 3 - 1)), next := 12 }

#guard outcome domXor == some (.undecided [])

-- An unchanged atom [MSR-3]: after a call whose postcondition is `buf
-- unchanged`, version 2 of `buf` equals version 1 as a whole, so its element
-- at `i` is the one read before. Atoms: 0 `i`, 1 `buf[i]` of version 1, 2
-- `buf[i]` of version 2.
def sameRead : Problem :=
  { facts := [([], .same 2 [] 1 [] true)],
    reads := [⟨1, 1, [.sub (v 0)]⟩, ⟨2, 2, [.sub (v 0)]⟩],
    goal := .rel (.eq (v 2 - v 1)), next := 3 }

#guard outcome sameRead == some .proved

-- The obligation `buf unchanged` where a fact states it the other way round,
-- which the basis decides, and over one version, which holds of itself.
def sameGoal : Problem :=
  { facts := [([], .same 2 [] 1 [] true)], goal := .rel (.same 1 [] 2 [] true), next := 0 }

#guard outcome sameGoal == some .proved
#guard basis TheoryChoice.first sameGoal
#guard outcome { facts := [], goal := .rel (.same 1 [.sel 0] 1 [.sel 0] true), next := 0 } == some .proved
#guard outcome { facts := [], goal := .rel (.same 1 [] 2 [] true), next := 0 } == some (.undecided [])

-- What an unchanged atom that a fact states gives below its place [DER-1].
-- `kept new old` is `forall (k in 0..n): xs[k] unchanged` between two
-- versions, and `seven ver` is `forall (k in 0..n): xs[k].0 == 7`. Atoms: 0
-- `n`, 1 `i`, 2 the read the goal names; placeholders 10 `k` and 11
-- `xs[k].0`.
def kept (new old : Nat) : Schema :=
  { vars := [⟨10, 0, some (v 0)⟩],
    concls := [(.same new [.sub (v 10)] old [.sub (v 10)] true, [])], reads := [] }

def seven (ver : Nat) : Schema :=
  { vars := [⟨10, 0, some (v 0)⟩], concls := [(.eq (v 11 - 7), [])],
    reads := [⟨11, ver, [.sub (v 10), .sel 0]⟩] }

def inRange : List (List Lit × Lit) := [([], ofCmp .le 0 (v 1)), ([], ofCmp .lt (v 1) (v 0))]

-- The goal reads the field after the call alone. The first round instantiates
-- `kept` there and adds the field before the call, at which the second round
-- instantiates `seven`.
def keptField : Problem :=
  { facts := inRange, schemas := [kept 2 1, seven 1], reads := [⟨2, 2, [.sub (v 1), .sel 0]⟩],
    goal := .rel (.eq (v 2 - 7)), next := 12 }

#guard outcome keptField == some .proved
-- Without the atom nothing relates the two versions.
#guard outcome { keptField with schemas := [seven 1] } == some (.undecided [])
-- The same through a fact with no bound variable, over the whole of `xs`.
#guard outcome { keptField with facts := inRange ++ [([], .same 2 [] 1 [] true)], schemas := [seven 1] } ==
  some .proved

-- Two calls, each keeping the elements: the second round reaches the version
-- between them, and no third round instantiates `seven` before both.
def keptTwice : Problem :=
  { keptField with schemas := [kept 3 2, kept 2 1, seven 1], reads := [⟨2, 3, [.sub (v 1), .sel 0]⟩] }

#guard outcome keptTwice == some (.undecided [])
#guard outcome { keptTwice with schemas := [kept 3 2, seven 2] } == some .proved

-- An unchanged atom that is to be derived is not opened: that a field is
-- equal in both versions proves no element unchanged, and a negated atom
-- states nothing of a field. Atoms 3 and 4: the field in each version.
def sameField : Problem :=
  { facts := [([], .eq (v 3 - v 4))], reads := [⟨3, 1, [.sel 0]⟩, ⟨4, 2, [.sel 0]⟩],
    goal := .rel (.same 2 [] 1 [] true), next := 5 }

#guard outcome sameField == some (.undecided [])
#guard outcome { sameField with facts := [([], .same 2 [] 1 [] false)], goal := .rel (.eq (v 3 - v 4)) } ==
  some (.undecided [])

/-! ## Exclusions -/

-- The gaps of `{1, 2, 4}`: below 1, between 2 and 4, above 4; the gap
-- between 1 and 2 holds no integer and is absent.
#guard (gaps (v 0) [1, 2, 4]).length == 3
#guard gaps (v 0) [1, 3] == [[.le (v 0 - 1 + 1)], [.le (k 1 - v 0 + 1), .le (v 0 - 3 + 1)], [.le (k 3 - v 0 + 1)]]
-- An empty excluded set has the one unrestricted gap.
#guard gaps (v 0) [] == [[]]

-- `x` excluded from `{1, 2, 4}` within `1..=4` is 3.
def gapThree : Problem :=
  { facts := [([], .excl (v 0) [1, 2, 4]), ([], .le (1 - v 0)), ([], .le (v 0 - 4))],
    goal := .rel (.eq (v 0 - 3)), next := 1 }

#guard outcome gapThree == some .proved

-- An exclusion counts its expression atom and one atom for each distinct
-- member of its set [DER-2]: `x` and the exclusion's four.
def exclCount : Problem :=
  { facts := [([], .excl (v 0) [1, 2, 4])], goal := .rel Lit.top, next := 1 }

#guard (elaborate exclCount .absent).atomCount == 5

/-! ## The rows of chapter 11 -/

-- `range2-neg-ordinary-disjunction`, the call `need(x: x)` in `probe`.
-- Atoms: 0 `xs^.len`, 1 `x`, the read `xs^[0]`; the range requirement
-- `forall different(k in 0..xs^.len): xs^[k] != 2` with its placeholders
-- 10 `k` and 11 `xs^[k]`. The branch gives `0 < xs^.len`; the obligation is
-- `bor(x < 2, x > 2)`. Step 1 instantiates the requirement at 0, which the
-- read of `x` selects, and splitting `x != 2` proves the obligation. Rejected
-- today at FN-8, accepted in the specification.
def range2 : Problem :=
  { facts := [([], ofCmp .lt 0 (v 0))],
    ranges := [(0, 0, u64), (1, 0, u64)],
    schemas := [{ vars := [⟨10, 0, some (v 0)⟩],
                  concls := [(.ne (v 11 - 2), [ofCmp .le 0 (v 10), ofCmp .lt (v 10) (v 0)])],
                  reads := [⟨11, 0, [.sub (v 10)]⟩] }],
    reads := [⟨0, 0, [.sel 0]⟩, ⟨1, 0, [.sub 0]⟩],
    goal := .rel (.bor (ofCmp .lt (v 1) 2) (ofCmp .gt (v 1) 2)),
    next := 12 }

#guard outcome range2 == some .proved

-- #216: `rows^[a][k] = 0` is written, and a fact about `rows^[b][j]` before
-- the write, with `j == l` and `k < l`, still holds of `rows^[b][l]` after
-- it. Atoms: 0 `a`, 1 `k`, 2 `b`, 3 `l`, 4 `j`, 5 `rows^[b][j]` of version
-- 0, 6 `rows^[b][l]` of version 1, 7 the written value. Opening the read of
-- version 1 gives the written value where `b == a` and `l == k`, which
-- `k < l` contradicts, and otherwise the read of version 0 at `[b][l]`, one
-- value with `rows^[b][j]` since `j == l`.
def rows216 : Problem :=
  { facts := [([], ofCmp .lt (v 1) (v 3)), ([], .eq (v 4 - v 3)), ([], ofCmp .ge (v 5) 5), ([], .eq (v 7))],
    reads := [⟨5, 0, [.sub (v 2), .sub (v 4)]⟩, ⟨6, 1, [.sub (v 2), .sub (v 3)]⟩],
    vers := [(1, .write 0 [.sub (v 0), .sub (v 1)] (.atom 7))],
    goal := .rel (ofCmp .ge (v 6) 5),
    next := 8 }

#guard outcome rows216 == some .proved

-- `state3-pos-a-write-under-another-outer-subscript-keeps-the-fact` and its
-- control `state3-neg-a-write-at-an-equal-inner-subscript-reaches-the-fact`,
-- in `probe`, `set rows^[a][k] = 255_u8`,
-- then `after + 100_u8`, owed in the branch where `before < 100`. Atoms: 0
-- `a`, 1 `b`, 2 `k`, 3 `l`, 4 `before`, the read of version 0 at `[b][l]`,
-- 5 `after`, the read of version 1 at `[b][l]`, 6 the stored 255. With
-- `k < l` the read after the write is the old version's, which is `before`,
-- so the addition's domain `after + 100 <= 255` is proved; with `k <= l` the
-- two places can be one, `after` can be 255, and it is open.
def writeUnder (kl : Lit) : Problem :=
  { facts := [([], ofCmp .lt (v 0) 4), ([], ofCmp .lt (v 1) 4), ([], kl), ([], ofCmp .lt (v 3) 4),
              ([], ofCmp .lt (v 4) 100), ([], .eq (v 6 - 255))],
    ranges := [(0, 0, u64), (1, 0, u64), (2, 0, u64), (3, 0, u64), (4, 0, 255), (5, 0, 255)],
    reads := [⟨4, 0, [.sub (v 1), .sub (v 3)]⟩, ⟨5, 1, [.sub (v 1), .sub (v 3)]⟩],
    vers := [(1, .write 0 [.sub (v 0), .sub (v 2)] (.atom 6))],
    goal := .rel (ofCmp .le (v 5 + 100) 255),
    next := 7 }

#guard outcome (writeUnder (ofCmp .lt (v 2) (v 3))) == some .proved
#guard outcome (writeUnder (ofCmp .le (v 2) (v 3))) == some (.undecided [])

-- `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot`: `take_back`
-- reads the value `place_back` put in. Version 1 writes the element at the
-- old length, version 2 the length. Atoms: 0 the old length (the read of
-- version 0 along the measure, label 0), 1 the placed value, 2 the new
-- length, equal to the old plus one, 3 the read of version 2's length, 4 the
-- value taken back, the read of version 2 at that length minus one. Proved
-- by opening the definitions; the basis, which opens none, does not decide
-- it, so a test of it is not redundant [DER-3].
def msr3 : Problem :=
  { facts := [([], .eq (v 2 - v 0 - 1))],
    reads := [⟨0, 0, [.sel 0]⟩, ⟨3, 2, [.sel 0]⟩, ⟨4, 2, [.sub (v 3 - 1)]⟩],
    vers := [(1, .write 0 [.sub (v 0)] (.atom 1)), (2, .write 1 [.sel 0] (.atom 2))],
    goal := .rel (.eq (v 4 - v 1)),
    next := 5 }

#guard outcome msr3 == some .proved
#guard !redundant TheoryChoice.first msr3

-- A loop header's version 1, kept from version 0 but at `changed`, read along
-- `path`, where version 0 holds 6 [STATE-5]. Atoms: 0 the read of version 0, 1
-- that of version 1, 2 and 3 two subscripts.
def headerRead (changed : List ChangedShape) (path : List Step) : Problem :=
  { facts := [([], .eq (v 0 - 6))], reads := [⟨0, 0, path⟩, ⟨1, 1, path⟩], vers := [(1, .kept 0 changed)],
    goal := .rel (.eq (v 1 - 6)), next := 4 }
def headerKeeps (changed : List ChangedShape) (path : List Step) : Bool :=
  outcome (headerRead changed path) == some .proved

#guard headerKeeps [] [.sel 0]
#guard headerKeeps [{ path := [some 1] }] [.sel 0, .sel 1]
#guard !headerKeeps [{ path := [some 1] }, { path := [some 0] }] [.sel 0, .sel 1]
-- A subscript covers every offset, and what is above a changed place is kept.
#guard !headerKeeps [{ path := [none] }] [.sub (v 2)]
#guard headerKeeps [{ path := [none, some 0] }] [.sub (v 2), .sel 1]
#guard headerKeeps [{ path := [some 0, some 1] }] [.sel 0]
-- Below an unknown tail: from any step at or below the known path on.
#guard [[Step.sel 0, .sel 1], [.sel 0, .sub (v 2), .sel 1, .sel 3]].all fun p =>
  !headerKeeps [{ above := some [some 0], path := [some 1] }] p
#guard [[Step.sel 1], [.sel 0], [.sel 0, .sel 2], [.sel 2, .sel 1]].all fun p =>
  headerKeeps [{ above := some [some 0], path := [some 1] }] p
#guard !headerKeeps [{ above := some [], path := [] }] []

-- A version kept but at the subscripts in a range, as a write through a range
-- leaves one, read where `facts` place the subscript, atom 2; atom 3 is a
-- bound of the range.
def rangeKeeps (changed : List ChangedShape) (facts : List Lit) (path : List Step := [.sub (v 2)]) : Bool :=
  let p := headerRead changed path
  outcome { p with facts := p.facts ++ facts.map ([], ·) } == some .proved
def changedIn (lo : Affine) (hi : Option Affine) : ChangedShape :=
  { path := [none], ranges := [{ position := 0, lo := lo, hi := hi }] }

-- Below the range, at its end and above; not at its first or its last.
#guard rangeKeeps [changedIn 2 (some 5)] [ofCmp .lt (v 2) 2]
#guard rangeKeeps [changedIn 2 (some 5)] [ofCmp .eq (v 2) 5]
#guard rangeKeeps [changedIn 2 (some 5)] [ofCmp .gt (v 2) 5]
#guard !rangeKeeps [changedIn 2 (some 5)] [ofCmp .eq (v 2) 2]
#guard !rangeKeeps [changedIn 2 (some 5)] [ofCmp .eq (v 2) 4]
#guard !rangeKeeps [changedIn 2 (some 5)] []
-- An empty range changes nothing, wherever the subscript is.
#guard rangeKeeps [changedIn (v 3) (some (v 3))] []
-- Two ranges: between them, and in the second.
#guard rangeKeeps [changedIn 0 (some 2), changedIn 5 (some 7)] [ofCmp .ge (v 2) 2, ofCmp .lt (v 2) 5]
#guard !rangeKeeps [changedIn 0 (some 2), changedIn 5 (some 7)] [ofCmp .eq (v 2) 6]
-- From a bound up: below it, at it and past it.
#guard rangeKeeps [changedIn (v 3) none] [ofCmp .lt (v 2) (v 3)]
#guard !rangeKeeps [changedIn (v 3) none] [ofCmp .eq (v 2) (v 3)]
#guard !rangeKeeps [changedIn (v 3) none] [ofCmp .gt (v 2) (v 3)]
-- A place no range bounds changes the read whatever else covers it, and a
-- measure of the root is no element.
#guard !rangeKeeps [changedIn 2 (some 5), { path := [none] }] [ofCmp .eq (v 2) 5]
#guard rangeKeeps [changedIn 0 none] [] [.sel 0]
-- A range below an outer subscript bounds the inner one alone.
#guard rangeKeeps [{ path := [none, none], ranges := [{ position := 1, lo := 2, hi := some 5 }] }]
  [ofCmp .lt (v 2) 2] [.sub (v 3), .sub (v 2)]
#guard !rangeKeeps [{ path := [none, none], ranges := [{ position := 1, lo := 2, hi := some 5 }] }]
  [ofCmp .lt (v 3) 2] [.sub (v 3), .sub (v 2)]

-- Version 2, atom 4 its read, holds 1 and is put at one of the places 2 to 4:
-- an integer there is 1 or the 6 it was, and one elsewhere is 6.
def putKeeps (hi : Int) (facts : List Lit) : Bool :=
  let p := headerRead [] [.sub (v 2)]
  let one : Problem :=
    { p with
      facts := p.facts ++ ([], .eq (v 4 - 1)) :: facts.map ([], ·)
      reads := p.reads ++ [⟨4, 2, []⟩]
      vers := [(1, .kept 0 [changedIn 2 (some 5)] (some ⟨2, [], 1⟩))]
      goal := .rel (.le (v 1 - Affine.ofConst hi))
      next := 5 }
  outcome one == some .proved
#guard putKeeps 6 []
#guard !putKeeps 5 []
#guard !putKeeps 1 [ofCmp .eq (v 2) 3]

-- Another integer of that place is the old one, 5 beside the read, so the place
-- holds what it held, and not the 1 put.
def putWhole (depth : Nat) : Problem :=
  let p := headerRead [] [.sub (v 2)]
  { p with
    facts := p.facts ++ [([], .eq (v 4 - 1)), ([], .eq (v 5 - 1)), ([], .eq (v 6 - 5))]
    reads := p.reads ++ [⟨4, 2, []⟩, ⟨5, 2, [.sel 0]⟩, ⟨6, 1, [.sub (v 2), .sel 0]⟩]
    vers := [(1, .kept 0 [changedIn 2 (some 5)] (some ⟨2, [], depth⟩))]
    goal := .rel (.eq (v 1 - 6))
    next := 7 }
#guard outcome (putWhole 1) == some .proved
-- Where the value is put a step lower the other integer is of another place.
#guard outcome (putWhole 2) != some .proved

/-! ## Computed truth values -/

/-- The truth value with the tag `t` is `True`, whose number is 0. -/
def isTrue (t : Atom) : Lit := variantLit t 0 true

-- `let test = x < 9_u64; if x < 8_u64 { need(test); }`, `need` requiring that
-- its parameter is `True`. Atoms: 0 `x`, 1 the tag of `test`, 2 what `x`
-- holds after a write of it, which the branch then reads. The case where
-- `test` is `False` states `x >= 9`, against the branch's bound on `x`.
def computed (truths : List TruthDef) (bounded : Atom) : Problem :=
  { facts := [([], ofCmp .lt (v bounded) 8)], ranges := [(0, 0, u64), (1, 0, 1), (2, 0, u64)],
    truths := truths, goal := .rel (isTrue 1), next := 3 }

def test9 : TruthDef := { tag := 1, stated := ofCmp .lt (v 0) 9 }

#guard outcome (computed [test9] 0) == some .proved

-- With no definition `test` is a value nothing constrains, and a bound on
-- what `x` holds after the write says nothing about the value it was
-- computed from.
#guard outcome (computed [] 0) == some (.undecided [])
#guard outcome (computed [test9] 2) == some (.undecided [])

-- The basis opens no definition, so the test is not redundant [DER-3].
#guard !redundant TheoryChoice.first (computed [test9] 0)

-- A combination among the facts and in what is asked is one truth value, whose
-- variant the basis reads [DER-3]: `band(bor(x <= 10, y <= 11), z <= 12)` and
-- `bxor(x <= 10, y <= 11)` are each decided by themselves. The basis also
-- decides the first from `x <= 10` and `z <= 12`, by its members, and not from
-- `x <= 10` alone. `bxor` of `x <= 10` and `y <= 12` does not decide the
-- second.
def eitherAnd : Lit := .band (.bor (ofCmp .le (v 0) 10) (ofCmp .le (v 1) 11)) (ofCmp .le (v 2) 12)

def oddOf (bound : Affine) : Lit := .bxor (ofCmp .le (v 0) 10) (ofCmp .le (v 1) bound)

def asked (facts : List Lit) (goal : Lit) : Problem :=
  { facts := facts.map (fun l => ([], l)), goal := .rel goal, next := 3 }

#guard redundant TheoryChoice.first (asked [eitherAnd] eitherAnd)
#guard redundant TheoryChoice.first (asked [oddOf 11] (oddOf 11))
#guard outcome (asked [ofCmp .le (v 0) 10, ofCmp .le (v 2) 12] eitherAnd) == some .proved
#guard redundant TheoryChoice.first (asked [ofCmp .le (v 0) 10, ofCmp .le (v 2) 12] eitherAnd)
#guard !redundant TheoryChoice.first (asked [ofCmp .le (v 0) 10] eitherAnd)
#guard !redundant TheoryChoice.first (asked [oddOf 12] (oddOf 11))

-- `let low = x < 9_u64; let high = x >= least;` and the obligation
-- `bxor(low, high)`, with no fact about `x`: with `least` 9 each case of
-- `low` proves it with one case of `high`, and with `least` 8 both hold at
-- `x == 8`. Atoms: 0 `x`, 1 the tag of `low`, 2 the tag of `high`.
def oneOf (least : Affine) : Problem :=
  { facts := [], ranges := [(0, 0, u64), (1, 0, 1), (2, 0, 1)],
    truths := [test9, { tag := 2, stated := ofCmp .ge (v 0) least }],
    goal := .rel (.bxor (isTrue 1) (isTrue 2)), next := 3 }

#guard outcome (oneOf 9) == some .proved
#guard outcome (oneOf 8) == some (.undecided [])

-- The other case: where `x >= 9` the saved comparison `x < 9` is `False`, so
-- the requirement that it is `True` is refuted and that it is `False` proved.
def notComputed (value : Nat) : Problem :=
  { computed [test9] 0 with
    facts := [([], ofCmp .ge (v 0) 9)], goal := .rel (variantLit 1 value true) }

#guard outcome (notComputed 1) == some .proved
#guard outcome (notComputed 0) == some .refuted

-- `let low = x < 9_u64; let small = y < 4_u64; let both = band(low, small);`
-- and the obligation that `both` is `True`: the definition of `both` names
-- the other two tags, whose definitions step 2 then opens. Atoms: 0 `x`, 1
-- the tag of `low`, 2 `y`, 3 the tag of `small`, 4 the tag of `both`.
def nested (bound : Affine) : Problem :=
  { facts := [([], ofCmp .lt (v 0) 8), ([], ofCmp .lt (v 2) bound)],
    ranges := [(0, 0, u64), (1, 0, 1), (2, 0, u64), (3, 0, 1), (4, 0, 1)],
    truths := [test9, { tag := 3, stated := ofCmp .lt (v 2) 4 },
      { tag := 4, stated := .band (isTrue 1) (isTrue 3) }],
    goal := .rel (isTrue 4), next := 5 }

#guard outcome (nested 4) == some .proved
#guard outcome (nested 5) == some (.undecided [])

/-! ## Reads behind a row's result

The instances of a round name what a row's result is computed from [DER-1]. The versions 0, 1
and 2 are storage, `a`, `b` and `c`, and the version 3 the row
`fge(_, 0.0)`, whose result is read along its operands' values and, label 9,
its tag. `A(k)` is `a[k] <= 4` and `B(k)` and `C(k)` are
`fge(b[k], 0.0) is True` and `fge(c[k], 0.0) is True`, for `k` in `[0, 1)`.
Atoms: 0 `a[0]`; placeholders 10 `k`, 11 the element of `a` and 12 to 15 the
elements of `b` and `c`, each followed by its row's result. -/

def notNegative (elem result : Atom) : Read := ⟨result, 3, [.sub (v elem), .sub 0, .sel 9]⟩

/-- The element of `b` or `c` at `k`, and the row's result of it. -/
def ofElement (ver : Nat) : List Read :=
  [⟨10 + 2 * ver, ver, [.sub (v 10)]⟩, notNegative (10 + 2 * ver) (11 + 2 * ver)]

def unit : BVar := ⟨10, 0, some 1⟩

/-- `B(k) -> A(k)`. -/
def bThenA : Schema :=
  { vars := [unit], reads := ⟨11, 0, [.sub (v 10)]⟩ :: ofElement 1, guards := [isTrue 13],
    concls := [(ofCmp .le (v 11) 4, [])] }

/-- `B(k)`, or `C(k)`. -/
def rowHolds (ver : Nat) : Schema :=
  { vars := [unit], reads := ofElement ver, concls := [(isTrue (11 + 2 * ver), [])] }

/-- `C(k) -> B(k)`. -/
def cThenB : Schema :=
  { vars := [unit], reads := ofElement 2 ++ ofElement 1, guards := [isTrue 15], concls := [(isTrue 13, [])] }

def behindRow (schemas : List Schema) : Problem :=
  { facts := [], schemas := schemas, reads := [⟨0, 0, [.sub 0]⟩], rows := [3],
    goal := .rel (ofCmp .le (v 0) 4), next := 20 }

/-- The instances formed by the end of the first round and by the end of the
second, each by the number of its fact and its tuple. -/
def formedBy (p : Problem) : List (Nat × List Affine) × List (Nat × List Affine) :=
  let (st0, schemas) := St.init p .negated
  let st1 := openAll p st0
  ((instRound schemas st1 (p.storage st1.reads) st1.allLits).1.formed, (complete p .negated).1.formed)

/-- The reads the first round's instances name by an atom of their own, by
version, and those the second round selects at. -/
def readAfterFirst (p : Problem) : List Nat × List Nat :=
  let (st0, schemas) := St.init p .negated
  let st1 := openAll p st0
  let (st2, made) := instRound schemas st1 (p.storage st1.reads) st1.allLits
  let st3 := openAll p st2
  let named := implAtoms (made.map (·.2))
  ((st3.reads.filter fun r => named.contains r.atom).map (·.ver), (secondReads p st3 named).map (·.ver))

def twoRounds : Problem := behindRow [bThenA, rowHolds 1]

def threeRounds : Problem := behindRow [bThenA, cThenB, rowHolds 2]

-- Only `a[0]` is there at first, so the first round forms the first fact
-- alone. Its instance names `a[0]` and the row's result, and `b[0]` only
-- behind that result; there the second round forms the second fact.
#guard twoRounds.reads.map (·.ver) == [0]
#guard formedBy twoRounds == ([(0, [0])], [(0, [0]), (1, [0])])
#guard readAfterFirst twoRounds == ([0, 3], [0, 1])
#guard outcome twoRounds == some .proved

-- The second round's instance reaches `c[0]` the same way, and no third
-- round forms the last fact there.
#guard formedBy threeRounds == ([(0, [0])], [(0, [0]), (1, [0])])
#guard readAfterFirst threeRounds == ([0, 3], [0, 1])
#guard outcome threeRounds == some (.undecided [])
-- Where the problem reads `b[0]` itself the second fact is the first round's
-- and the last one the second's.
def seeded : Problem := { threeRounds with reads := threeRounds.reads ++ [⟨1, 1, [.sub 0]⟩] }
#guard formedBy seeded == ([(0, [0]), (1, [0])], [(0, [0]), (1, [0]), (2, [0])])
#guard outcome seeded == some .proved

-- Where the row's result is taken as a value of its own, which names no
-- operand, nothing leads to `b[0]`.
#guard formedBy { twoRounds with rows := [] } == ([(0, [0])], [(0, [0])])
#guard outcome { twoRounds with rows := [] } == some (.undecided [])

-- Without the fact, and where the fact is about `c` in place of `b`.
#guard outcome (behindRow [bThenA]) == some (.undecided [])
#guard outcome (behindRow [bThenA, rowHolds 2]) == some (.undecided [])
-- Where the fact holds from 1 on alone.
#guard outcome (behindRow [bThenA, { rowHolds 1 with vars := [⟨10, 1, some 2⟩] }]) == some (.undecided [])

/-- A row of the row 4 of an element: `fge(g(b[k]), 0.0)`. Placeholder 16 is
the inner result. -/
def ofRow : List Read := [⟨12, 1, [.sub (v 10)]⟩, ⟨16, 4, [.sub (v 12)]⟩, notNegative 16 13]

def nestedRow : Problem :=
  { behindRow [{ bThenA with reads := ⟨11, 0, [.sub (v 10)]⟩ :: ofRow }, { rowHolds 1 with reads := ofRow }] with
    rows := [3, 4] }

-- The operand of a row that is itself a row's result is reached through both.
#guard readAfterFirst nestedRow == ([0, 3], [0, 1])
#guard outcome nestedRow == some .proved

/-! ## A domain atom whose operands the state fixes [OP-17]

The predicate 5 says that its one operand is not zero and the predicate 6 that
the question has a truth value, which it has at every integer. Atoms: 0 the
divisor `c`, 1 `x`, 2 the element read at 0; placeholders 10 `k` and 11 the
element at `k`. -/

def nonzero : Nat → List Int → Option Bool
  | 5, [z] => some (z != 0)
  | 6, [_] => some true
  | _, _ => none

/-- `c %defined` implies `x <= 4`. -/
def implied : Lit := .bor (.dom 5 [v 0] false) (ofCmp .le (v 1) 4)

def queried (facts : List Lit) (goal : Lit := ofCmp .le (v 1) 4) : Problem :=
  { facts := facts.map ([], ·), ranges := [(0, 0, u64), (1, 0, u64)], goal := .rel goal, next := 3, domains := (List.range 7).map nonzero }

-- The divisor is 2 by an equality, by two bounds, or by its type's range and
-- an excluded end, and the order of the facts is no matter.
#guard outcome (queried [.eq (v 0 - 2), implied]) == some .proved
#guard outcome (queried [implied, .eq (v 0 - 2)]) == some .proved
#guard outcome (queried [.band (.eq (v 0 - 2)) implied]) == some .proved
#guard outcome (queried [implied, ofCmp .le (v 0) 2, ofCmp .ge (v 0) 2]) == some .proved
#guard outcome (queried [implied, ofCmp .le (v 0) 1, .ne (v 0)]) == some .proved
#guard outcome (queried [implied, ofCmp .le (v 0) 3, .excl (v 0) [0, 1, 3]]) == some .proved
-- At 0 the query is false, and with nothing known of the divisor, or 0 among
-- what is left, it is open.
#guard outcome (queried [.eq (v 0), implied]) == some (.undecided [])
#guard outcome (queried [implied]) == some (.undecided [])
#guard outcome (queried [implied, ofCmp .le (v 0) 2]) == some (.undecided [])
-- The query itself, in both polarities, which the basis decides too.
#guard outcome (queried [.eq (v 0 - 2)] (.dom 5 [v 0] true)) == some .proved
#guard redundant TheoryChoice.first (queried [.eq (v 0 - 2)] (.dom 5 [v 0] true))
#guard outcome (queried [.eq (v 0)] (.dom 5 [v 0] true)) == some .refuted
#guard outcome (queried [.eq (v 0)] (.dom 5 [v 0] false)) == some .proved
#guard redundant TheoryChoice.first (queried [.eq (v 0)] (.dom 5 [v 0] false))
#guard outcome (queried [] (.dom 5 [v 0] true)) == some (.undecided [])
#guard !redundant TheoryChoice.first (queried [] (.dom 5 [v 0] true))
-- That a query at 0 has a truth value is another atom, which holds there.
#guard outcome (queried [.eq (v 0)] (.dom 6 [v 0] true)) == some .proved
-- A divisor that only the obligation's negation, or only a case tried, gives a
-- value is not fixed by the state.
#guard outcome (queried [implied, ofCmp .ge (v 1) 5] (.ne (v 0 - 2))) == some (.undecided [])
#guard outcome (queried [implied, .bor (.eq (v 0 - 2)) (.eq (v 0 - 3))]) == some (.undecided [])
-- Nor is one a fact gives under a condition the state leaves open.
#guard outcome { queried [implied] with
  facts := [([], implied), ([.eq (v 2)], .eq (v 0 - 2))], ranges := [(2, 0, 1)] } == some (.undecided [])

/-- `forall (k in 0..1): 5 %defined a[k]` implies `x <= 4`, the query among the
fact's conclusions or its guards: its operand is the element at 0 only once the
instance is formed. -/
def queriedAt (guarded : Bool) (facts : List Lit) : Problem :=
  { facts := facts.map ([], ·), ranges := [(1, 0, u64), (2, 0, u64)],
    schemas := [{ vars := [⟨10, 0, some 1⟩], reads := [⟨11, 0, [.sub (v 10)]⟩],
                  guards := if guarded then [.dom 5 [v 11] true] else [],
                  concls := [(if guarded then ofCmp .le (v 1) 4
                    else .bor (.dom 5 [v 11] false) (ofCmp .le (v 1) 4), [])] }],
    reads := [⟨2, 0, [.sub 0]⟩], goal := .rel (ofCmp .le (v 1) 4), next := 12, domains := (List.range 7).map nonzero }

#guard [true, false].all fun g => outcome (queriedAt g [.eq (v 2 - 2)]) == some .proved
#guard [true, false].all fun g => outcome (queriedAt g [.eq (v 2)]) == some (.undecided [])
#guard [true, false].all fun g => outcome (queriedAt g [ofCmp .le (v 2) 2]) == some (.undecided [])

/-! ## Conformance cases decided by an obligation -/

-- `op5-neg-redundant-literal` (reject OP-5): `if True()`. The
-- construction states that its tag, atom 0, is 0, the number of `True`; the
-- true edge publishes the variant atom `tag == 0`, which the basis decides,
-- so the condition is redundant.
def op5 : Problem :=
  { facts := [([], isTrue 0)], ranges := [(0, 0, 1)],
    goal := .rel (isTrue 0), next := 1 }

#guard redundant TheoryChoice.first op5

-- Combinations of two flags, atoms 0 and 1, and a third, atom 2. The basis
-- decides one by its members [DER-3]: `band(p, q)` where both hold, and that
-- `bor(p, q)` is false where neither does, but neither where one member is
-- not known.
def flag (a : Atom) (on : Bool) : Lit := variantLit a 1 on

def flags (facts : List (List Lit × Lit)) (goal : Lit) : Problem :=
  { facts := facts, ranges := [(0, 0, 1), (1, 0, 1), (2, 0, 1)], goal := .rel goal, next := 3 }

def bothOn : Lit := .band (flag 0 true) (flag 1 true)
def eitherOn : Lit := .bor (flag 0 true) (flag 1 true)

#guard redundant TheoryChoice.first (flags [([], flag 0 true), ([], flag 1 true)] bothOn)
#guard redundant TheoryChoice.first (flags [([], flag 0 false), ([], flag 1 false)] eitherOn.neg)
#guard redundant TheoryChoice.first (flags [([], flag 1 true)] eitherOn)
#guard !redundant TheoryChoice.first (flags [([], flag 0 true)] bothOn)
#guard !redundant TheoryChoice.first (flags [([], flag 0 false)] eitherOn.neg)

-- Its members decide a combination however deep they nest: more rows here than
-- the derivation nests trials, each a conjunction in a disjunction with one
-- known member, `flag 0 true`, and one that is not, `flag 1 true`.
def rowsDeep : Nat → Lit
  | 0 => flag 0 true
  | n + 1 => .bor (flag 1 true) (.band (flag 0 true) (rowsDeep n))

#guard redundant TheoryChoice.first (flags [([], flag 0 true)] (rowsDeep 4))
#guard outcome (flags [([], flag 0 true)] (rowsDeep 4)) == some .proved
#guard !redundant TheoryChoice.first (flags [([], flag 2 true)] (rowsDeep 4))
#guard redundant TheoryChoice.first (flags [([], flag 0 false), ([], flag 1 false)] (rowsDeep 4).neg)

-- A fact that states the combination decides it where neither member is
-- known, and one that states it under a condition, here the third flag, does
-- not.
#guard redundant TheoryChoice.first (flags [([], eitherOn)] eitherOn)
#guard redundant TheoryChoice.first (flags [([], bothOn.neg)] bothOn.neg)
#guard !redundant TheoryChoice.first (flags [([flag 2 true], eitherOn)] eitherOn)

-- An exclusive disjunction is no conjunction and no disjunction: its members
-- do not decide it, and a fact that states it does.
def oneOn : Lit := .bxor (flag 0 true) (flag 1 true)
#guard !redundant TheoryChoice.first (flags [([], flag 0 true), ([], flag 1 false)] oneOn)
#guard redundant TheoryChoice.first (flags [([], oneOn)] oneOn)

-- The derivation proves what a fact states of a combination nested in an
-- exclusive disjunction, whose negation negates that combination twice.
def nestedOne : Lit := .bxor (.band (.bnot (flag 0 true)) (flag 1 true)) (flag 2 true)
#guard outcome (flags [([], nestedOne)] nestedOne) == some .proved
#guard redundant TheoryChoice.first (flags [([], nestedOne)] nestedOne)

-- `fn8-pos-offset-range-lengths-are-equal` (run, exit 0): the
-- requirement `first^.len == second^.len` at the call. Atoms: 0 `low`, 1
-- `high`, 2 `first^.len`, 3 `second^.len`; each formation's length is
-- `high - low` [REF-4].
def fn8 : Problem :=
  { facts := [([], ofCmp .le (v 0) (v 1)), ([], ofCmp .le (v 1) 16),
              ([], .eq (v 2 - (v 1 - v 0))), ([], .eq (v 3 - (v 1 - v 0)))],
    reads := [⟨2, 10, [.sel 0]⟩, ⟨3, 11, [.sel 0]⟩],
    ranges := [(0, 0, u64), (1, 0, u64), (2, 0, u64), (3, 0, u64)],
    goal := .rel (.eq (v 2 - v 3)), next := 4 }

#guard outcome fn8 == some .proved

-- The postcondition of `fill` in the pair `share1-pos-frozen-range-read` and
-- `share1-neg-frozen-range-wrong-value`, owed at its exit:
-- `forall filled(k in 0..out^.len): out^[k] == value^.inner[k]`. Version 0
-- is `out`'s referent at entry, version 1 after `set out^[0] = ...`, version
-- 5 `value`'s frozen referent; label 0 is the measure `len` and label 1 the
-- field `inner`. Atoms: 0 `out^.len` at entry, 1 the stored value, 2
-- `value^.inner.len`; placeholders 10 `k`, 11 `out^.len`, 12 `out^[k]`, 13
-- `value^.inner[k]`, 14 `value^.inner.len`. Each conclusion carries the
-- definedness of its reads: `k` selects a slot of `out^` and of
-- `value^.inner`.
def fillClause : Schema :=
  { vars := [⟨10, 0, some (v 11)⟩],
    concls := [(.eq (v 12 - v 13), [ofCmp .le 0 (v 10), ofCmp .lt (v 10) (v 11), ofCmp .lt (v 10) (v 14)])],
    reads := [⟨11, 1, [.sel 0]⟩, ⟨12, 1, [.sub (v 10)]⟩, ⟨13, 5, [.sel 1, .sub (v 10)]⟩, ⟨14, 5, [.sel 1, .sel 0]⟩] }

-- `share1-pos-frozen-range-read` (run, exit 7): the body
-- stores `value^.inner[0]`, atom 1. Proved.
def sharePos : Problem :=
  { facts := [([], .eq (v 0 - 1)), ([], .eq (v 2 - 1))],
    ranges := [(1, 0, 255)],
    reads := [⟨0, 0, [.sel 0]⟩, ⟨1, 5, [.sel 1, .sub 0]⟩, ⟨2, 5, [.sel 1, .sel 0]⟩],
    vers := [(1, .write 0 [.sub 0] (.atom 1))],
    goal := .clause fillClause, next := 20 }

#guard outcome sharePos == some .proved

-- `share1-neg-frozen-range-wrong-value` (reject DER-1): the
-- body stores `seen +wrap 1`, atom 1, where `seen` is `value^.inner[0]`,
-- atom 3; the wrapping addition's result is `seen + 1` or `seen - 255`. Not
-- proved, and refuted: with the clause as a range fact, its instance at the
-- subscript 0 that `value^.inner[0]` selects makes `out^[0]`, the stored
-- value, equal `seen`, which both results of the addition contradict.
def shareNeg : Problem :=
  { facts := [([], .eq (v 0 - 1)), ([], .eq (v 2 - 1)),
              ([], .bor (.eq (v 1 - v 3 - 1)) (.eq (v 1 - v 3 + 255)))],
    ranges := [(1, 0, 255), (3, 0, 255)],
    reads := [⟨0, 0, [.sel 0]⟩, ⟨3, 5, [.sel 1, .sub 0]⟩, ⟨2, 5, [.sel 1, .sel 0]⟩],
    vers := [(1, .write 0 [.sub 0] (.atom 1))],
    goal := .clause fillClause, next := 20 }

#guard outcome shareNeg == some .refuted

-- A clause whose range is strictly inside its read's definedness: from
-- `n <= m`, `m <= a.len` and the range fact `forall (k in 0..m): a[k] == 0`,
-- the goal `forall (k in 0..n): a[k] == 0`. Atoms: 0 `n`, 1 `m`, 2 `a.len`;
-- the fact's placeholders 10 `k` and 11 `a[k]`, the goal's 20 and 21. The
-- fresh `k` of the negation lies below `n`, so below `m`, and the fact's
-- instance at it gives `a[k] == 0`. Without the range in the negation, `k`
-- is bounded only by `k < a.len`, and the instance's premise `k < m` is not
-- entailed.
def innerRange : Problem :=
  { facts := [([], ofCmp .le (v 0) (v 1)), ([], ofCmp .le (v 1) (v 2))],
    schemas := [{ vars := [⟨10, 0, some (v 1)⟩],
                  concls := [(.eq (v 11), [ofCmp .le 0 (v 10), ofCmp .lt (v 10) (v 2)])],
                  reads := [⟨11, 0, [.sub (v 10)]⟩] }],
    reads := [⟨2, 0, [.sel 0]⟩],
    goal := .clause { vars := [⟨20, 0, some (v 0)⟩],
                      concls := [(.eq (v 21), [ofCmp .le 0 (v 20), ofCmp .lt (v 20) (v 2)])],
                      reads := [⟨21, 0, [.sub (v 20)]⟩] },
    next := 30 }

#guard outcome innerRange == some .proved

/-! ## Ceilings [DER-2] -/

-- 4097 atoms.
def manyAtoms : Problem :=
  { facts := (List.range 4097).map (fun i => ([], Lit.le (v i))), goal := .rel Lit.top, next := 4097 }

#guard deriveCanon manyAtoms == .over .atoms

-- 257 instances of one fact: `forall (j in 0..): a[j] >= 0`, read at 0 to
-- 256.
def manyReads : List Read := (List.range 257).map (fun i => ⟨i, 0, [.sub (k i)]⟩)

def nonneg : Schema :=
  { vars := [⟨300, 0, none⟩], concls := [(ofCmp .ge (v 301) 0, [])], reads := [⟨301, 0, [.sub (v 300)]⟩] }

def manyInstances : Problem :=
  { facts := [], schemas := [nonneg], reads := manyReads, goal := .rel (ofCmp .ge (v 0) 0), next := 302 }

#guard deriveCanon manyInstances == .over .instances

-- Both: the atoms' ceiling is named.
def bothCeilings : Problem :=
  { facts := (List.range 4097).map (fun i => ([], Lit.le (v (i + 400)))), schemas := [nonneg],
    reads := manyReads, goal := .rel (ofCmp .ge (v 0) 0), next := 4497 }

#guard deriveCanon bothCeilings == .over .atoms

/-! ## Joins -/

-- A joined value `w` (atom 1) is `a` (atom 2) on one input and `b` (atom 3)
-- on the other, its join's selector atom 0. Nothing bounds `a` or `b`, so
-- probing drops neither case of the join's choice and the outcome is open,
-- naming join 7.
def joined (facts : List (List Lit × Lit)) : Problem :=
  { facts := facts,
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 2), some (v 3)])] }],
    goal := .rel (ofCmp .ge (v 1) 0), next := 4 }

#guard outcome (joined []) == some (.undecided [7])

-- With `a >= 0` and `b >= 0`, probing drops both cases against the negation
-- `w < 0`, and the obligation is proved with no split.
#guard outcome (joined [([], ofCmp .ge (v 2) 0), ([], ofCmp .ge (v 3) 0)]) == some .proved

-- A joined value named only by a case of a definition still open at the
-- root is near, so the root's probing decides its join [DER-1 step 4].
-- Version 1 writes the joined value `w`, atom 5, at `buf[0]`; the read
-- `buf[i]` of version 1, atom 4, `i` atom 6, is open at the root, and one of
-- its cases names `w`. The join 7, selector atom 8, has a case whose
-- condition `1 <= 0` is false, so probing drops it and adds the other,
-- `w == b`. The obligation `buf[i] >= 0` stays open, and no join is
-- undecided.
def nearByDef : Problem :=
  { facts := [],
    reads := [⟨4, 1, [.sub (v 6)]⟩],
    vers := [(1, .write 0 [.sub 0] (.atom 5))],
    joins := [{ id := 7, sel := 8, cases := [[Lit.bot], []], values := [(5, [some (v 2), some (v 3)])] }],
    goal := .rel (ofCmp .ge (v 4) 0), next := 9 }

#guard outcome nearByDef == some (.undecided [])

-- The same join where the definition that names `w` is a computed truth
-- value's, `w >= 0` with the tag atom 4, and the obligation is that it holds
-- `True`: the root's probing decides the join here too.
def nearByTruth : Problem :=
  { nearByDef with
    reads := [], vers := [], ranges := [(4, 0, 1)],
    truths := [{ tag := 4, stated := ofCmp .ge (v 5) 0 }],
    goal := .rel (isTrue 4) }

#guard outcome nearByTruth == some (.undecided [])

-- A join's input condition names `c`, the read of version 9 at `m`, which
-- the theory step makes one value with `e`, the read at `n`, as `m == n`;
-- `e` is 3 or 4, and the two inputs' conditions `c <= 0` and `c >= 10` both
-- fail, so the state has no valuation. The choice is the old version's read
-- `o` that the read `r` of the written version 2 opens to where `i != p`.
-- Split first, the definition of `r` has its case `i == p` among the
-- literals; the choice stays near there because a definition names the
-- values its cases name whether or not it is open, and every order proves
-- the obligation. Atoms: 0 the join's
-- selector, 1 `c`, 2 `e`, 3 `m`, 4 `n`, 5 `r`, 6 `i`, 7 `p`, 8 the written
-- `w`, 9 an unconstrained `g`.
def nearOrder : Problem :=
  { facts := [([], .eq (v 3 - v 4)), ([], .bor (.eq (v 2 - 3)) (.eq (v 2 - 4))), ([], ofCmp .le (v 5) 1000)],
    reads := [⟨1, 9, [.sub (v 3)]⟩, ⟨2, 9, [.sub (v 4)]⟩, ⟨5, 2, [.sub (v 6)]⟩],
    vers := [(2, .write 3 [.sub (v 7)] (.atom 8)), (3, .joined 7 [some 4, some 5])],
    joins := [{ id := 7, sel := 0, cases := [[.le (v 1)], [.le (10 - v 1)]] }],
    goal := .rel (ofCmp .le (v 9) 0), next := 10 }

#guard outcome nearOrder == some .proved
#guard strategies.all (fun s => contradictoryState s nearOrder)

-- The problem of `nearOrder` with a fact `s == g` about the join's selector
-- `s`, atom 0, in place of the reads `c` and `e`. A selector is no value but
-- the form of a condition over the branches taken (reading (b)), and no
-- state's fact names it, so the problem is not well formed: the statements
-- speak of no such problem. Probing reaches the choice only through the
-- selector, which names no value, so the outcome would depend on the order
-- of trials. Atoms: 1 `g`, 5 `r`, 6 `i`, 7 `p`, 8 `w`, 9 an unconstrained
-- `h`.
def nearSelector : Problem :=
  { facts := [([], .eq (v 0 - v 1)), ([], .bor (.eq (v 1 - 5)) (.eq (v 1 - 6))), ([], ofCmp .le (v 5) 1000)],
    reads := [⟨5, 2, [.sub (v 6)]⟩],
    vers := [(2, .write 3 [.sub (v 7)] (.atom 8)), (3, .joined 7 [some 4, some 5])],
    joins := [{ id := 7, sel := 0, cases := [[], []] }],
    goal := .rel (ofCmp .le (v 9) 0), next := 10 }

#guard !decide nearSelector.WellFormed

-- The problem of `nearSelector` with the facts about join 7's selector `s`
-- moved into the cases of a second join 8, selector `t`, atom 1, whose value
-- `wB`, atom 2, is 1 or 2. Each case of join 8 holds a condition `c0` or `c1`
-- over `s`. Under `s >= 2` and `s <= -1` each case of join 8 excludes both
-- cases of join 7 at once, which no selector equality can: a condition over
-- the branches taken selects one case of each join it names (reading (b)).
-- With such conditions probing reaches join 7 only through its own selector,
-- and the outcome would depend on the order of splits. That problem is not
-- well formed, nor is the one whose conditions are `s == 2`, a case join 7
-- does not have; the one whose conditions select join 7's two cases is
-- (`problems` below). Atoms: 5 `r`, 6 `i`, 7 `p`, 8 `w`, 9 `h`.
def twoJoins (c0 c1 : Lit) : Problem :=
  { facts := [([], .bor (.eq (v 2 - 1)) (.eq (v 2 - 2))), ([], ofCmp .le (v 5) 1000)],
    reads := [⟨5, 2, [.sub (v 6)]⟩],
    vers := [(2, .write 3 [.sub (v 7)] (.atom 8)), (3, .joined 7 [some 4, some 5])],
    joins := [{ id := 7, sel := 0, cases := [[], []] },
              { id := 8, sel := 1, cases := [[c0], [c1]], values := [(2, [some (k 1), some (k 2)])] }],
    goal := .rel (ofCmp .le (v 9) 0), next := 10 }

def nearTwoJoins : Problem := twoJoins (.le (2 - v 0)) (.le (v 0 + 1))

#guard !decide nearTwoJoins.WellFormed
#guard !decide (twoJoins (.eq (v 0 - 2)) (.eq (v 0 - 2))).WellFormed

-- The range fact `forall (k in 0..): a[k] <= bound` holds where join 8 took
-- its first case. The obligation `u <= 0` names the value `u` of join 8, whose
-- choice probing decides for that case where `other`, the condition of its
-- second case, is false. Atoms: 0 the selector of join 8, 1 `u`, 2 and 3 what
-- its cases pass, 4 `a[0]`; placeholders 20 `k`, 21 `a[k]`.
def underJoin (other bound : Affine) (joins : List Join) (goal : Lit) : Problem :=
  { facts := [([], .le (v 1 - 9))],
    schemas := [{ vars := [⟨20, 0, none⟩], concls := [(.le (v 21 - bound), [])],
                  reads := [⟨21, 0, [.sub (v 20)]⟩], cond := [.eq (v 0)] }],
    reads := [⟨4, 0, [.sub 0]⟩],
    joins := { id := 8, sel := 0, cases := [[], [.le other]], values := [(1, [some (v 2), some (v 3)])] } :: joins,
    goal := .rel goal, next := 22 }

-- An instance of the fact is used once the literals entail its condition,
-- and says nothing before that: the condition is not assumed.
#guard outcome (underJoin 1 0 [] (.le (v 4))) == some .proved
#guard outcome (underJoin 0 0 [] (.le (v 4))) == some (.undecided [8])

-- The value `w` of join 7, atom 6, is named by the fact alone, as the bound.
-- Probing would decide join 7, whose first case has the condition `1 <= 0`:
-- it is near once the instance takes part and undecided before that. Atoms:
-- 5 the selector of join 7, 7 and 8 what its cases pass.
def nearUnderJoin (other : Affine) : Problem :=
  underJoin other (v 6)
    [{ id := 7, sel := 5, cases := [[Lit.bot], []], values := [(6, [some (v 7), some (v 8)])] }] (.le (v 1))

#guard outcome (nearUnderJoin 1) == some (.undecided [])
#guard outcome (nearUnderJoin 0) == some (.undecided [7, 8])

/-! ## Families -/

-- A family is instantiated at a value that only a fact with a condition
-- compares its value with [DER-1 step 1]: `a`, atom 0, is 5 where `x == 1`,
-- and `x`, atom 1, is 1; the family `for each integer j >= 0: a != j`, its
-- bound variable 20, instantiated at 5 makes the state contradictory.
def famCond : Problem :=
  { facts := [([], .eq (v 1 - 1)), ([.eq (v 1 - 1)], .le (5 - v 0)), ([.eq (v 1 - 1)], .le (v 0 - 5))],
    schemas := [{ vars := [⟨20, 0, none⟩], concls := [(.ne (v 0 - v 20), [])], family := some 0 }],
    goal := .rel Lit.top, next := 21 }

#guard strategies.all (fun s => contradictoryState s famCond)

-- An exclusion compares its expression with each member: `a`, atom 0, is
-- not 5, and the family `for each integer j >= 0: 2a + j != 9` instantiated
-- at 5 says `a != 2`. The negation `a == 2` alone instantiates it at 2 only,
-- where it says `2a != 7`, which compares no value with `a` alone.
def famExcl : Problem :=
  { facts := [([], .excl (v 0) [5])],
    schemas := [{ vars := [⟨20, 0, none⟩], concls := [(.ne (sc 2 (v 0) + v 20 - 9), [])], family := some 0 }],
    goal := .rel (.ne (v 0 - 2)), next := 21 }

#guard outcome famExcl == some .proved

/-! ## Reads in a range fact's subscripts -/

-- `forall (k in 0..2): a[b[k]] == k`, read at `b[0]` and `b[1]`: its two
-- instances are about the two reads `a[b[0]]` and `a[b[1]]`, which `b = [0,
-- 1]`, `a = [0, 1]` make true while `b[0] == 5` fails, so the goal is open
-- and the state is not contradictory. Atoms: 0 `b[0]`, 1 `b[1]`;
-- placeholders 10 `k`, 11 `b[k]`, 12 `a[b[k]]`.
def nestedRead : Problem :=
  { facts := [],
    schemas := [{ vars := [⟨10, 0, some (k 2)⟩], concls := [(.eq (v 12 - v 10), [])],
                  reads := [⟨11, 1, [.sub (v 10)]⟩, ⟨12, 0, [.sub (v 11)]⟩] }],
    reads := [⟨0, 1, [.sub 0]⟩, ⟨1, 1, [.sub 1]⟩],
    goal := .rel (.eq (v 0 - 5)), next := 13 }

#guard outcome nestedRead == some (.undecided [])
#guard strategies.all (fun s => !contradictoryState s nestedRead)

/-! ## The order of trials -/

-- Three items, a combination, a disequality and an exclusion: `x` is 1
-- or 2, `y != 0` within `0..=1`, `z` excluded from `{5}` within `4..=6`
-- (x = 0, y = 1, z = 2). Every order gives one outcome.
def threeItems (bound : Int) : Problem :=
  { facts := [([], .bor (.eq (v 0 - 1)) (.eq (v 0 - 2))),
              ([], .ne (v 1)), ([], .le (0 - v 1)), ([], .le (v 1 - 1)),
              ([], .excl (v 2) [5]), ([], .le (4 - v 2)), ([], .le (v 2 - 6))],
    goal := .rel (ofCmp .ge (v 0 + v 1 + v 2) (k bound)), next := 3 }

#guard outcome (threeItems 6) == some .proved
#guard outcome (threeItems 7) == some (.undecided [])

/-- Twelve strategies, each looking first at another of what may settle a set
of literals. -/
def twelveOrders : List Strategy := (List.range 12).map (fun i => ⟨TheoryChoice.first, fun _ => i⟩)

#guard twelveOrders.all (fun s => derive s (threeItems 6) == .proved)
#guard twelveOrders.all (fun s => derive s (threeItems 7) == .undecided [])

/-! ## The levels of trials -/

/-- `count` integers within `1..=values`, pairwise unequal. -/
def pigeons (count : Nat) (values : Int) : Problem :=
  { facts := (List.range count).flatMap (fun i =>
      [([], .le (1 - v i)), ([], .le (v i - k values))] ++
        (List.range i).map (fun j => ([], .ne (v j - v i)))),
    goal := .rel Lit.top, next := count }

/-- Whether the state of `p` is refuted at a level. -/
def refutedAt (n : Nat) (p : Problem) : Bool :=
  let e := elaborate p .absent
  (e.ctx sFirst).refutes n e.st.lits

-- Three integers over two values are contradictory once two of their
-- comparisons are assumed, and one assumed leaves the third integer both of
-- its orders with each of the two; four over three values take three.
#guard !refutedAt 1 (pigeons 3 2) && refutedAt 2 (pigeons 3 2)
#guard !refutedAt 2 (pigeons 4 3) && refutedAt 3 (pigeons 4 3)
#guard !refutedAt 2 (pigeons 3 3)
#guard strategies.all (fun s => contradictoryState s (pigeons 3 2) && !contradictoryState s (pigeons 4 3))

/-! ## What settling adds -/

/-- `forall (k in 0..) when guard: a[k] <= 0`, its placeholders `base` and
`base + 1`. -/
def nonposWhen (base : Atom) (guard : Lit) : Schema :=
  { vars := [⟨base, 0, none⟩], guards := [guard], concls := [(.le (v (base + 1)), [])],
    reads := [⟨base + 1, 0, [.sub (v base)]⟩] }

-- `x + y <= 1` and `x <= y` give `x <= 1/2` by elimination, which refutes
-- `x >= 1` and is not `x <= 0`; `u + w <= 1` and `u <= w` do the same for
-- `u`; and `x + u >= 1` has the rational solution `1/2, 1/2` alone. The
-- instance `x <= 0 => a[0] <= 0` has its premise entailed, and with the
-- premise a literal the set is contradictory with no trial. The mirror has
-- an instance whose premise `x >= 1` is contradictory, so that `x <= 0` is
-- its negation. Atoms: 0 `x`, 1 `y`, 2 `u`, 3 `w`, 4 `a[0]`.
def halves (schemas : List Schema) : Problem :=
  { facts := [([], .le (v 0 + v 1 - 1)), ([], .le (v 0 - v 1)), ([], .le (v 2 + v 3 - 1)), ([], .le (v 2 - v 3)),
              ([], .le (1 - v 0 - v 2))],
    schemas := schemas, reads := [⟨4, 0, [.sub 0]⟩], goal := .rel Lit.top, next := 12 }

#guard !refutedAt 2 (halves [])
#guard refutedAt 0 (halves [nonposWhen 10 (.le (v 0))])
#guard refutedAt 0 (halves [nonposWhen 10 (.le (1 - v 0))])

/-! ## Combinations as truth values -/

/-- Each of `n` comparisons `x_i <= 0` differs from the next, and the last
from the first. -/
def ring (n : Nat) : Problem :=
  { facts := (List.range n).map (fun i => ([], .bxor (.le (v i)) (.le (v ((i + 1) % n))))),
    goal := .rel Lit.top, next := n }

-- Around a ring of an odd number they cannot all differ: the sum of the
-- parities says so with no trial. Around one of an even number they can.
#guard [3, 5, 9].all (fun n => refutedAt 0 (ring n))
#guard [2, 4].all (fun n => !refutedAt 2 (ring n))

-- The disjunction of three comparisons proves the one of the same three in
-- another order and nesting with no trial, as both are one truth value; and
-- its denial is the denial of each.
def orThree (goal : Lit) : Problem :=
  { facts := [([], .bor (.bor (.le (v 0)) (.le (v 1))) (.le (v 2)))], goal := .rel goal, next := 3 }

#guard outcome (orThree (.bor (.le (v 2)) (.bor (.le (v 1)) (.le (v 0))))) == some .proved
#guard outcome (orThree (.bor (.le (v 0)) (.le (v 1)))) == some (.undecided [])
#guard outcome (orThree (.band (.bnot (.le (v 0))) (.band (.bnot (.le (v 1))) (.bnot (.le (v 2)))))) == some .refuted

-- `Bool`s 0 to `n - 1` combined by one row in two associations, every step a
-- computed truth value: from the front in `n` to `2 n - 2` and from the back
-- in `2 n - 1` to `3 n - 3`. The two results are said to differ.
def chained (n : Nat) (row : Atom → Atom → Lit) : Problem :=
  { facts := [([], isTrue (2 * n - 2)), ([], variantLit (3 * n - 3) 0 false)],
    ranges := (List.range (3 * n - 2)).map (fun a => (a, 0, 1)),
    truths := (List.range (n - 1)).flatMap (fun i =>
      ([{ tag := n + i, stated := row (if i == 0 then 0 else n + i - 1) (i + 1) },
       { tag := 2 * n - 1 + i, stated := row (n - 2 - i) (if i == 0 then n - 1 else 2 * n - 2 + i) }] : List TruthDef)),
    goal := .rel Lit.top, next := 3 * n - 2 }

def oddRow (a b : Atom) : Lit := .bxor (isTrue a) (isTrue b)

-- An exclusive or, its negation, and an equality of two truth values and its
-- complement are each one value in both, with no trial.
#guard [oddRow, fun a b => .bnot (oddRow a b), fun a b => .eq (v a - v b), fun a b => .ne (v a - v b)].all
  (fun row => refutedAt 0 (chained 3 row))
-- An implication depends on its association.
#guard !refutedAt 1 (chained 3 (fun a b => .bor (isTrue a) (.bnot (isTrue b))))

-- `let other = bnot(flag);` where `flag` is `True`. Atoms: 0 the tag of
-- `flag`, 1 the tag of `other`.
def negated (goal : Lit) : Problem :=
  { facts := [([], isTrue 0)], ranges := [(0, 0, 1), (1, 0, 1)],
    truths := [{ tag := 1, stated := .bnot (isTrue 0) }], goal := .rel goal, next := 2 }

#guard outcome (negated (.ne (v 0 - v 1))) == some .proved
#guard outcome (negated (isTrue 1)) == some .refuted

-- The exclusive or of `a != b` over the pairs of a ring of four `Bool`s is
-- the same whichever way the ring is cut into pairs.
def pairings : Problem :=
  { facts := [([], .bxor (.ne (v 0 - v 1)) (.ne (v 2 - v 3)))], ranges := (List.range 4).map (fun a => (a, 0, 1)),
    goal := .rel (.bnot (.bxor (.ne (v 1 - v 2)) (.eq (v 3 - v 0)))), next := 4 }

#guard outcome pairings == some .proved

/-! ## The problems are well formed -/

/-- Every problem above but `nearSelector` and the two `twoJoins` that are not
well formed, by name. -/
def problems : List (String × Problem) :=
  [("twoX", twoX), ("domXor", domXor), ("sameRead", sameRead), ("sameGoal", sameGoal),
   ("gapThree", gapThree), ("exclCount", exclCount), ("range2", range2), ("rows216", rows216),
   ("writeUnder k < l", writeUnder (ofCmp .lt (v 2) (v 3))),
   ("writeUnder k <= l", writeUnder (ofCmp .le (v 2) (v 3))), ("msr3", msr3), ("op5", op5),
   ("eitherAnd", asked [eitherAnd] eitherAnd), ("oddOf", asked [oddOf 11] (oddOf 11)),
   ("fn8", fn8), ("sharePos", sharePos), ("shareNeg", shareNeg), ("innerRange", innerRange),
   ("manyAtoms", manyAtoms), ("manyInstances", manyInstances), ("bothCeilings", bothCeilings),
   ("joined", joined []), ("underJoin", underJoin 1 0 [] (.le (v 4))), ("nearUnderJoin", nearUnderJoin 0),
   ("nearByDef", nearByDef), ("nearOrder", nearOrder), ("famCond", famCond),
   ("twoJoins s == 0, s == 1", twoJoins (.eq (v 0)) (.eq (v 0 - 1))), ("famExcl", famExcl),
   ("nestedRead", nestedRead), ("threeItems", threeItems 6),
   ("pigeons", pigeons 4 3), ("halves", halves [nonposWhen 10 (.le (v 0))]), ("ring", ring 5),
   ("orThree", orThree (.le (v 0))), ("chained", chained 3 oddRow), ("negated", negated (isTrue 1)),
   ("pairings", pairings)]

-- Each is well formed, so each is a problem the statements of
-- `DerivationStatements.lean` speak of; the list names any that is not.
/-- info: [] -/
#guard_msgs in
#eval (problems.filter (fun np => !decide np.2.WellFormed)).map (·.1)

/-! ## The parts of an equality [REL-1, DER-2] -/

/-- The equality of two values of a type, the left value's reads the atoms
below 100000 and the right's the ones above. -/
def equal (s : EqShape) (l r : Nat) : Lit :=
  let key := fun (path : List Step) => path.foldl (fun n st => match st with
    | .sel m => n * 10 + m + 1
    | .sub e => n * 1000 + e.const.toNat) 1
  valueEq (s.parts 7 (fun p => l + key p) (fun p => r + key p) [])

/-- An array of integers. -/
def ints (n : Nat) : EqShape := .array (some n) .int

-- 512 parts are compared one by one, and one more, or a length the instance
-- does not fix, as one atom, which is the same atom in either order.
#guard (ints 512).listed == 512 && (ints 513).listed == 1 && (EqShape.array none .int).listed == 1
#guard equal (ints 513) 0 100000 == .dom 7 [v 1, v 100001] true
#guard equal (ints 513) 100000 0 == equal (ints 513) 0 100000
#guard equal (ints 513) 5 5 == .le 0
-- An array whose elements have no parts states nothing.
#guard (EqShape.array none .empty).listed == 0 && equal (.array none .empty) 0 100000 == .le 0
-- Of nested arrays the outermost long one is the atom, and a field beside it
-- is compared by itself.
#guard (EqShape.array (some 100) (ints 100)).listed == 1
#guard (EqShape.array (some 2) (ints 600)).listed == 1
#guard equal (.field 0 .int (.field 1 (ints 4097) .empty)) 0 100000 ==
  .band (.eq (v 11 - v 100011)) (.dom 7 [v 12, v 100012] true)
-- 4096 listed parts are under the ceiling, and one more over it.
def nestedShape : Nat → EqShape
  | 0 => .field 0 .int (.field 1 .int .empty)
  | n + 1 => .field 0 (nestedShape n) (.field 1 (nestedShape n) .empty)
#guard (nestedShape 11).listed == 4096 && !(nestedShape 11).overCeiling
#guard (EqShape.field 2 .int (nestedShape 11)).overCeiling
-- A payload's part is compared where the value holds the variant.
#guard equal (.field 0 .int (.payload 0 1 (.field 1 .int .empty) .empty)) 0 100000 ==
  .band (.eq (v 11 - v 100011)) (.bor (.ne (v 11 - k 1)) (.eq (v 12 - v 100012)))

end DerProbe
