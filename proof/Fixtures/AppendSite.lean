import Fixtures.Concurrency
import Fixtures.WindowVectors

/-! # Two launches before an append (#2326)

These are executable machine rows, not source acceptance certificates.
The source obligations would include formation, typing, ownership and the
agreement of the declared effects and launch readings with these rows.
Here the window is represented by its content, with a conservative write
of the whole content. The only partial operation is checked against OP-10.
There are no host calls, input reads, accumulated cells or waits. The
schedule takes both permissions, with default inputs and no exhaustion.
-/

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency

abbrev M := Machine Pt

def w := v ([], 0) "w"
def len := at' ([], 0) "w" 0
def x := v ([], 0) "x"
def emptyWindow := OwnFixture.storage 0 1 0 [none]
def tys := [WindowVectors.slotsTy, WindowVectors.elemTy]
def item := WindowVectors.e 7

def appendRow (a : ActId) : Row Pt :=
  .read (v a "r") fun r =>
    match r with
    | .ref p _ => .read p fun h =>
      match h with
      | .owned old =>
        match winPlaceBack.eval Layouts.machine tys [old, item] with
        | some out =>
          match out.windows with
          | [new] => .write p (.owned new) (.finish (.goto (1, 1)))
          | _ => .outside "expected one updated window"
        | none => .outside "place_back outside its domain"
      | _ => .outside "expected window content"
    | _ => .outside "expected window reference"

def put (a : ActId) := writeThrough a (.owned (u8 9)) (3, 1)

def program (inner : Bool) : Script := ⟨[
  [fun a => .write (v a "w") (.owned emptyWindow)
      (.write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1)))),
   fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "w"))]),
       ((if inner then 2 else 3, 0), [("r", .ref (v a "x"))])] [] (0, 2)),
   fun _ => .finish (.ret [statusOwned 0])],
  [appendRow, fun _ => .finish (.ret [])],
  [fun a => .read (v a "r") fun r =>
     .finish (.overlap [((3, 0), [("r", r)]), ((4, 0), [])] [] (2, 1)),
   fun _ => .finish (.ret [])],
  [put, fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]]⟩

def b : StrandId := [1]
def child : StrandId := [1, 0]
def keyB : MemberKey := { origin := [], site := 0, index := 1, taken := true }
def keyC : MemberKey := { origin := b, site := 0, index := 0, taken := true }

def outerView (readsLength keep : Bool) : List (Member Path') :=
  [{ accesses := [wr ["w"]] },
   { accesses := (if keep then [wr ["x"]] else []) ++
      (if readsLength then [rd ["w", "len"]] else []) }]

def tables (outerX innerX : Bool) : SitesOf Path' where
  view o _ := if o.isEmpty then .run (outerView false outerX)
    else .run [{ accesses := if innerX then [wr ["x"]] else [] }, { accesses := [] }]
  place _ _ _ p := if p == ["x"] then some x else if p == ["w"] then some w else none

def sites := tables true true

/-- Supply the actual OP-10 check rather than a default proved answer. -/
def room := winPlaceBack.domain Layouts.machine tys [emptyWindow, item]
def judge : Judges Path' := pathJudges (unproved := fun _ => !room)

theorem permission :
    winPlaceBack.admits tys = some .unit ∧ room = true ∧
    judge.runPermits (outerView false true) = true ∧
    (sites.view b 0).permits judge = true ∧
    pairOk judge.separate (fun _ => none) (wr ["w"]) (rd ["w", "len"]) = false ∧
    judge.runPermits (outerView true true) = false := by
  exact ⟨rfl, by decide +kernel⟩

end Probe.MemberEntryCase
