import Fixtures.CallPremisesTesting
import Fixtures.OwnershipCases
import Whitefoot.ViewsAgree

/-!
# A parameter's window over a table row's call, and the programs refused (#2199)

The first part asks of each lawful call of an operation table row in
`CallPremisesTesting.lean`, whose windows are the caller's own parameters, what
`ReferentVersions.lean` asks of the runs of programs: whether each version the call
leaves is what the store holds. Every entry of those rows ends at a part of the
window, so the whole window is compared. It holds where it held before the call, and a
slot that differed before `append` differs after it.

The second part has the programs that would end a parameter while an element below it
stays in use: they are refused, at the call where the row names the element and in
the body where it does not.
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace ReferentVersionsTesting

open HeaderChanges (window cell)
open CallValues (paramsOf resultOf slots list)
open CallPremisesTesting (formals entered info valued arrival rooms namesOf judged)

/-- For each window passed to `op`, whether the version after the call is what the
store then holds, the versions before it being `versions` and the store's `ws`. -/
def leaves (op : String) (vals : List Int) (versions ws posts : List Owned) (out : Owned := .unit) : List Bool :=
  let st := entered op vals
  let after := callValued formals st (info op)
  let memo := evalAll formals (valued op versions ws posts out) after
  ((namesOf op).zip posts).map fun (x, post) =>
    ((after.rootVer (x ++ "^")).bind (contentValue memo)) == some post

/-- `leaves` where the versions are the store's, of a call whose premises hold. -/
def alike (op : String) (vals : List Int) (ws posts : List Owned) (out : Owned := .unit) : Bool :=
  (judged op vals ws ws posts out).premises && (leaves op vals ws ws posts out).all id

-- Longer, shorter, and with elements moved.
#guard alike "place_back" [4] [slots [7, 8] 4] [slots [7, 8, 4] 4]
#guard alike "take_back" [] [slots [7, 8, 9] 4] [slots [7, 8] 4] (u 9)
#guard alike "insert_at" [1, 4] [slots [7, 8, 9] 5] [slots [7, 4, 8, 9] 5]
#guard alike "remove_at" [1] [slots [7, 8, 9] 5] [slots [7, 9] 5] (u 8)
#guard alike "append" [] [slots [7] 5, slots [8, 9] 3] [slots [7, 8, 9] 5, slots [] 3]
#guard alike "split_off" [1] [slots [7, 8, 9] 5, slots [4] 6] [slots [7] 5, slots [4, 8, 9] 6]
#guard alike "clear" [] [slots [7, 8] 3] [slots [] 3]
#guard alike "place_front" [8] [window [u 7] 3] [window [u 8, u 7] 3 2]
#guard alike "take_front" [] [window [u 7, u 8] 3 2] [window [u 8] 3] (u 7)
#guard alike "grow" [5] [cell [7, 8] 2] [cell [7, 8] 5]

-- The premises hold where the destination's version had another element, and the
-- two still differ after the call.
#guard (judged "append" [] [slots [5] 5, slots [8, 9] 3] [slots [7] 5, slots [8, 9] 3]
  [slots [7, 8, 9] 5, slots [] 3]).premises
#guard leaves "append" [] [slots [5] 5, slots [8, 9] 3] [slots [7] 5, slots [8, 9] 3]
  [slots [7, 8, 9] 5, slots [] 3] == [false, true]

end ReferentVersionsTesting

end StateCounter

namespace ReferentVersionsTesting

open Kernel OwnFixture

/-! ## One element kept over a taking through another parameter

`f(p: &w[0..2], q: &w)` forms `a = &p^[0]`, takes the last element of `q^` and reads
`a^`. The element `a` refers to is not the one taken, and `p` refers to both. -/

/-- The program with this row of `f`; `takes` says whether `f` takes the element. -/
def besideTaking (row : List RowEntry) (takes : Bool := true) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (at_ "w" [.range "Slots<u64>" 0 2]), .ref (B "w")] [B "w"] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u64>", .ref), ("q", "Slots<u64>", .ref)], row,
      locals := [("a", "u64", .ref), ("y", "u64", .own), ("z", "u64", .own)],
      nodes := [
        nd [.formRef "a" (via "p" [.index "Range<u64>" 0])] [1],
        nd [if takes then .pop (via "q") "y" else .init "y" (.leaf (lit (u 3)))] [2],
        nd [.init "z" (.leaf (bare (via "a")))] [3],
        nd [.scopeExit [["a", "y", "z"]]] [4],
        nd [retUnit] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "w")), (1, .ltLen 0 ⟨.refParam "p", []⟩), (1, .leLen 1 ⟨.refParam "q", []⟩)] }

/-- The rules by which chapter 7 rejects a program, and whether the arguments of its
calls are apart. -/
def judgedBy (low : Lowered) : List String × Bool :=
  ((checkOwnership cells low.pr low.prog).map (·.rule), refArgsApart cells low.pr low.prog)

-- The row names the run: the call is refused [EFF-5].
#guard !(judgedBy (besideTaking [rowReads "p", rowWrites "q"])).2
-- It does not: the call is not, and the body is, at the read of `a` [REF-2].
#guard judgedBy (besideTaking [rowWrites "q"]) == (["REF-2"], true)
-- Without the taking neither is.
#guard judgedBy (besideTaking [rowWrites "q"] false) == ([], true)

/-! ## A window lengthened through one parameter beside an element through another

`f(p: &s, q: &s.slots[0])` writes `p.next` and `p.len`, as `place_back` does. The rows
compared in `cutCallOk` end before a window part, so the call is outside of what is
proved, though the slot is another. -/

/-- `cutCallOk` of the call, `f` reading what `q` refers to where `named`. -/
def besidePlacing (named : Bool) : Bool :=
  cutCallOk (Probe.Calls.bnd [Probe.Calls.refP "p", Probe.Calls.refP "q"]
      ((if named then [Probe.Calls.ent .reads "q" []] else []) ++ [Probe.Calls.ent .writes "p" [.index "i"]]))
    (Probe.Calls.overlapAt [("a", "b"), ("b", "a")]) []
    { callee := "f", args := [.ref [Probe.Calls.loc "x"], .ref [Probe.Calls.loc "x" [.index "b"]]] }

#guard !besidePlacing true
#guard besidePlacing false

end ReferentVersionsTesting
