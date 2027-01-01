import Fixtures.CallPremisesTesting
import Fixtures.LedAlike
import Whitefoot.ReferentVersions
import Fixtures.Calls
import Fixtures.OwnershipCases
import Whitefoot.ViewsAgree
import Whitefoot.DescribeProof.ReferentVersions.Apart
import Whitefoot.DescribeProof.ReferentVersions.CutTransfers
import Whitefoot.DescribeProof.ReferentVersions.Headers
import Whitefoot.DescribeProof.ReferentVersions.HeaderValues
import Whitefoot.DescribeProof.ReferentVersions.Regions
import Whitefoot.DescribeProof.ReferentVersions.CallSeparation
import Whitefoot.DescribeProof.ReferentVersions.SourceRows
import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges
import Whitefoot.DescribeProof.ReferentVersions.Outer
import Whitefoot.DescribeProof.ReferentVersions.Stored
import Whitefoot.DescribeProof.ReferentVersions.OwnWrites
import Whitefoot.DescribeProof.OwnWriteTyped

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

/-! ## A window inside another parameter

The caller receives `p: &s.slots` and `q: &s`. It calls either `place_back`
or a function with that same row, then writes `q^.count`. Their two versions
must agree with the store on the window and on the count respectively.
In particular `q^` still has the old window. The header takes the same
changes together on the back edge. -/

namespace Inside

def setting : StateSetting :=
  { formals with
    toRelSetting := { formals.toRelSetting with
      field := fun ty name => match ty, name with
        | T.pair, "slots" => some (0, list)
        | T.pair, "count" => some (1, u64)
        | _, _ => none }
    typed := fun w ty => match ty with
      | T.pair => (w.at? [0]).any (formals.typed · list) && (w.at? [1]).any (formals.typed · u64)
      | _ => formals.typed w ty
    rowWrites := fun fn => if fn == "outer" then
        formals.rowWrites "in place_back" ++ [("q", { path := [.field "count"] })]
      else formals.rowWrites fn }

def stack (w : Owned) (n : Int) : Owned := .agg false 0 (.full w (.full (u n) .nil))
def old := slots [7, 8] 3
def post := slots [7, 8, 4] 3
def start : State setting :=
  let sig : EntrySig setting :=
    { fn := "outer", params := [("p", T.ref list, true), ("q", T.ref T.pair, true)]
      ctx := { params := [("p", T.ref list), ("q", T.ref T.pair)] }
      contract := { params := ["p", "q"], result := "out", ensures := [], requires := [] } }
  (entryRoots setting sig).applyAll [.lit "v0" (u 4) u64, .lit "three" (u 3) u64]

def store (w : Owned) (n : Int) : Store :=
  storeOf [("s", .owned (stack w n)), ("p", .ref ((pl "s").below [0])), ("q", .ref (pl "s"))]

def atStack (w : Owned) (n : Int) : ArrivalAt setting :=
  { store := store w n, entry := store old 2, history := [rootOf "p", rootOf "q"], took := fun _ => none,
    place := fun x => some (if x == "p^" then (pl "s").below [0] else if x == "q^" then pl "s" else pl x) }

def values : SValuation :=
  let v := valued "place_back" [old] [old] [post] .unit
  { v with
    base := fun x => [(entryVerName "p^", old), (entryVerName "q^", stack old 2)].lookup x
    own := fun x => if x == "L p^" then some (.owned post)
      else if x == "L q^" then some (.owned (stack post 3)) else v.own x
    place := (atStack old 2).place }

def call (table : Bool) : CallInfo setting :=
  let formal := if table then "w" else "p"
  { callee := if table then "place_back" else "in place_back", site := "call", result := "called"
    resultTy := resultOf "place_back", refs := [(formal, "&p")], values := [("v", "v0")]
    ctx := { params := [(formal, T.ref list), ("v", u64)] }
    contract := { params := [formal, "v"], result := "result", requires := [], ensures := [] } }

def after (table : Bool) : State setting :=
  (callValued setting start (call table)).perform (.write "q^" [.field "count"] (.value "three") "counted")

def loop (table : Bool) : HeaderInfo :=
  let parts := (callChanges setting (call table)).filterMap fun (_, row) => row.changed []
  { name := "L", writes := parts.map (fun c => ("p^", c)) ++ [("q^", { path := [.field "count"] })] }

def agrees (st : State setting) : Bool :=
  let memo := evalAll setting values st
  let version := fun r => (st.rootVer r).bind (contentValue memo)
  version "p^" == some post && version "q^" == some (stack old 3) &&
    WriteGaps.coveredBy st (atStack post 3) values

#guard (judged "place_back" [4] [old] [old] [post]).premises
#guard [true, false].all fun table =>
  CallWriteGaps.returned start (call table) values (atStack old 2) (atStack post 2)
#guard [true, false].all fun table => agrees (after table)
#guard [true, false].all fun table => agrees (header setting (fun _ _ => false) start (loop table))
-- Taking the length alone from the new window misses its new element.
#guard !agrees (header setting (fun _ _ => false) start { loop true with
  writes := (loop true).writes.filter fun x => x.1 != "p^" || x.2.word.isSome })

/-! What coverage shows after a write of the part `count` of `q^`. The row's
observation tells a value of another type, and an observation that ends at a
sibling does not, so the write has to lie under the row it is typed by
(`Kernel.ReferentVersions.edit_typed`). -/

def counted (y : Owned) : Option Owned := (stack old 2).setAt [1] (some y)
def shows (field : String) (w : Option Owned) : Bool :=
  (observePath setting (fun _ => none) [.field field] [] T.pair w false).all (·.typed)

#guard shows "count" (counted (u 3)) && (counted (u 3)).any (setting.typed · T.pair)
#guard !shows "count" (counted old) && !(counted old).any (setting.typed · T.pair)
#guard shows "slots" (counted old)

end Inside

end ReferentVersionsTesting

end StateCounter

namespace ReferentVersionsTesting

open Kernel OwnFixture

/-! ## The physical places below two cut entries

The frame saves `p = &s.slots` and `q = &s`. The two writes are apart
for `q.count` (field 1). Changing that one field to `q.slots` (field 0)
makes the store a counterexample, including below the window. -/

private def savedAt : ActId := ([], 1)

private def outer : Place := Place.binding ([], 0) "s"

private def saved : Store :=
  { roots := [(.binding savedAt (entryName "p"), .ref (outer.below [0])),
              (.binding savedAt (entryName "q"), .ref outer)] }

private def fieldsOf (i : Nat) : Body String :=
  { params := [("p", "Slots<u64>", .ref), ("q", "Stack", .ref)],
    row := [rowWrites "p", rowWrites "q" [.field i]] }

example : ParameterWritesApart saved (fieldsOf 1) savedAt :=
  parameterWritesApart (s := saved) (b := fieldsOf 1) (act := savedAt) (by decide) (by decide)

example : ¬ ParameterWritesApart saved (fieldsOf 0) savedAt := by
  intro apart
  have same := apart (rowWrites "p") (by simp [fieldsOf]) rfl
    (rowWrites "q" [.field 0]) (by simp [fieldsOf]) (by decide)
    (outer.below [0, Layout.slots, 0]) (outer.below [0])
    ⟨outer.below [0], by decide, by decide⟩ ⟨outer.below [0], by decide, by decide⟩
  exact absurd same (by decide)

/-! The frame saves `p = &s.slots[0..1]` and `q = &s`, and the row writes the length of
`p` alone, which is at no place. Taking `q.slots` would still replace the element `p`
refers to from above, so the rule compares the elements. Writing the element itself
replaces it with a value of its type and is no such write. -/

private def element : Place := outer.below [0, Layout.slots, 0]

private def savedRange (q : Place) : Store :=
  { roots := [(.binding savedAt (entryName "p"), .range (outer.below [0]).run [element] []),
              (.binding savedAt (entryName "q"), .ref q)] }

private def lengthAnd (steps : List RowStep) : Body String :=
  { params := [("p", "Range<u64>", .ref), ("q", "Stack", .ref)],
    row := [rowWrites "p" [.measure Layout.len], rowWrites "q" steps] }

example : ElementsKept (savedRange outer) (lengthAnd [.field 1]) savedAt :=
  elementsKept (by decide) (by decide)

example : ElementsKept (savedRange element) (lengthAnd []) savedAt :=
  elementsKept (by decide) (by decide)

example : ¬ ElementsKept (savedRange outer) (lengthAnd [.field 0]) savedAt := by
  intro kept
  have same := kept (rowWrites "q" [.field 0]) (by simp [lengthAnd]) rfl
    (rowWrites "p" [.measure Layout.len]) (by simp [lengthAnd]) (by decide)
    (outer.below [0]) ⟨outer.below [0], by decide, by decide⟩
    (outer.below [0]).run [element] [] (by decide) element (by simp) (by decide)
  exact absurd same (by decide)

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

`f(p: &s.slots, q: &s.slots[0])` writes `p.next` and `p.len`, as `place_back` does. The rows
compared in `cutCallOk` end before a window part, so the call is outside of what is
proved, though the slot is another. -/

/-- `cutCallOk` of the call, `f` reading what `q` refers to where `named`. -/
def besidePlacing (named : Bool) : Bool :=
  cutCallOk (Probe.Calls.bnd [Probe.Calls.refP "p", Probe.Calls.refP "q"]
      ((if named then [Probe.Calls.ent .reads "q" []] else []) ++
        [Probe.Calls.ent .writes "p" [.part .next], Probe.Calls.ent .writes "p" [.measure "len"]]))
    (Probe.Calls.overlapAt []) []
    { callee := "f", args := [.ref [Probe.Calls.loc "s" [.field "slots"]],
      .ref [Probe.Calls.loc "s" [.field "slots", .index "0"]]] }

#guard !besidePlacing true
#guard besidePlacing false

end ReferentVersionsTesting

/-! ## Only continuing below the selected slot needs its value

Even if the caller uses only the first act of the remaining transfer,
the empty slot in the version of this range rules out the cut. -/
namespace ReferentVersionsTesting
open Kernel LedAlike.Projected RelProbe StateProbe

example (tail : List (Act stSetting)) :
    ¬ ReferentVersionsAt (fun _ => True) projected (valuation vacant) atRead (remaining [.field "lo"] ++ tail) := by
  intro cut
  have first : ReferentVersionsAt (fun _ => True) projected (valuation vacant) atRead (remaining [.field "lo"]) :=
    cut.restrict fun _ mem => List.mem_append_left _ mem
  have impossible := first.projected (.form "ref" "s" [.index "i", .field "lo"] (T.ref u64) none)
    (by simp [remaining]) (fun _ _ _ _ _ _ => trivial) _ List.mem_cons_self "s" "i" [.field "lo"] rfl (by simp) formal rfl rfl rfl
    (pl "xs").run [slot] [] rfl 0 slot rfl (by decide) rfl "now" vacant rfl rfl
  cases impossible

end ReferentVersionsTesting

namespace ReferentVersionsTesting.Through
open Kernel LedAlike.Projected RelProbe StateProbe

def target : RefTarget :=
  { root := "s", ver := "entry s", path := [], cond := [], capture := .formal .contiguous }

def via : St := { projected with nodes :=
  { name := "holder", kind := .val (.ref [target]), ty := T.ref (.projection .pair) } :: projected.nodes }

def edit (tail : SPath) : Act stSetting :=
  .through "holder" (.index "i" :: tail) (.value "x") "written"

-- A direct-use check says nothing about this selected target.
example : ProjectedElementsHeld stSetting via (valuation vacant) atRead [edit [.field "lo"]] := by
  intro act mem r i rest place
  obtain rfl := List.mem_singleton.mp mem
  cases place

example : ¬ ThroughElementsHeld stSetting (fun _ => True) via (valuation vacant) [edit [.field "lo"]] := by
  intro holds
  have bad := holds _ List.mem_cons_self "holder" [.index "i", .field "lo"] rfl
    target List.mem_cons_self rfl trivial "i" [.field "lo"] rfl (by simp)
    formal rfl rfl (pl "xs").run [slot] [] rfl 0 slot rfl "now" vacant rfl rfl
  cases bad

example : ThroughElementsHeld stSetting (fun _ => True) via (valuation vacant) [edit []] := by
  intro act mem ref path place t member _ _ i rest eq more
  obtain rfl := List.mem_singleton.mp mem
  cases place
  change t ∈ [target] at member
  obtain rfl := List.mem_singleton.mp member
  cases eq
  exact absurd rfl more

-- Of a target below a root that is not claimed nothing is asked.
example (v : SValuation) (later : List (Act stSetting)) : ThroughElementsHeld stSetting (fun _ => False) via v later :=
  fun _ _ _ _ _ _ _ _ no => no.elim

theorem elements : ThroughElementsHeld stSetting (fun _ => True) via (valuation filled) [edit [.field "lo"]] := by
  intro act mem ref path place t member _ _ i rest eq more d found _ b es ks cap j p slotAt ver w root value
  obtain rfl := List.mem_singleton.mp mem
  cases place
  change t ∈ [target] at member
  obtain rfl := List.mem_singleton.mp member
  change some formal = some d at found
  cases found
  change some capture = some (.range b es ks) at cap
  cases cap
  cases j with
  | succ n => cases slotAt
  | zero =>
    change some "now" = some ver at root
    cases root
    change some filled = some w at value
    cases value
    rfl

/-! What `TargetVersionsHeld` asks at one cut: the version below which the target lies
has content of its type, and the slot walked through is filled. -/

example : TargetVersionsAt (fun _ => True) via (valuation filled) [edit [.field "lo"]] := by
  refine ⟨?_, elements⟩
  intro act mem ref path place t member _ _ _
  obtain rfl := List.mem_singleton.mp mem
  cases place
  change t ∈ [target] at member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨"now", T.projection .pair, filled, rfl, rfl, rfl, ?_⟩
  change ReadBase stSetting (T.projection .pair) (some filled) true
  refine ⟨T.pair, filled, rfl, rfl, ?_⟩
  intro i x at_
  cases i with
  | zero =>
    change some (pairV 1 2 3) = some x at at_
    cases at_
    rfl
  | succ => cases at_

-- The slot is empty.
example : ¬ TargetVersionsAt (fun _ => True) via (valuation vacant) [edit [.field "lo"]] := by
  intro all
  have bad := all.elements _ List.mem_cons_self "holder" [.index "i", .field "lo"] rfl
    target List.mem_cons_self rfl trivial "i" [.field "lo"] rfl (by simp)
    formal rfl rfl (pl "xs").run [slot] [] rfl 0 slot rfl "now" vacant rfl rfl
  cases bad

-- It holds a value of another type.
def other : Owned := .agg false 0 (.full (u 5) .nil)

example : ¬ TargetVersionsAt (fun _ => True) via (valuation other) [edit []] := by
  intro all
  obtain ⟨ver, ty, w, root, type, value, base⟩ := all.contents _ List.mem_cons_self "holder" [.index "i"] rfl
    target List.mem_cons_self rfl trivial rfl
  change some "now" = some ver at root
  cases root
  change some (T.projection .pair) = some ty at type
  cases type
  change some other = some w at value
  cases value
  change ReadBase stSetting (T.projection .pair) (some other) true at base
  obtain ⟨el, w, element, eq, all⟩ := base
  cases element
  cases eq
  exact absurd (all 0 (u 5) rfl) (by decide)

end ReferentVersionsTesting.Through

/-! ## A write through a reference puts a value where one is

`held` is a reference to the whole of `w`. The write of `x` through it passes
where `w` holds a pair and `x` is a value. It fails where nothing is left in
`w`, and where `x` is itself a reference. -/
namespace ReferentVersionsTesting.Filled
open Kernel RelProbe StateProbe

def held : RefTarget := { root := "w", ver := "w0", path := [], cond := [], capture := .plain }

def st : St :=
  { nodes := [{ name := "r", kind := .val (.ref [held]), ty := T.ref .pair },
              { name := "x", kind := .val .own, ty := T.pair },
              { name := "w0", kind := .ver .base, ty := T.pair }],
    roots := [("w", "w0")] }

def at_ (now : List (String × Held)) : ArrivalAt stSetting := arrive now

def values (x : Held) : SValuation := witness (at_ []) [("w0", pairV 1 2 3)] [("x", x)]

def full : ArrivalAt stSetting := at_ [("w", .owned (pairV 1 2 3))]

example : ThroughFilled st (values (.owned (pairV 4 5 6))) full "r" [] (.value "x") := by
  intro t p c goes gives
  obtain ⟨h, ty, content, _, sel⟩ := DescribeProof.OwnWriteTyped.through_parts goes
  change some (Held.ref (pl "w") []) = some h at content
  cases content
  change some (pl "w") = some p at sel
  cases sel
  exact ⟨⟨pairV 4 5 6, gives.1⟩, rfl⟩

-- The place the reference leads to was emptied.
example : ¬ ThroughFilled st (values (.owned (pairV 4 5 6))) (at_ []) "r" [] (.value "x") := by
  intro filled
  have there := (filled held (pl "w") (some (.owned (pairV 4 5 6))) rfl ⟨rfl, rfl⟩).2
  cases there

-- What is written is no value.
example : ¬ ThroughFilled st (values (.ref (pl "w") [])) full "r" [] (.value "x") := by
  intro filled
  obtain ⟨y, eq⟩ := (filled held (pl "w") (some (.ref (pl "w") [])) rfl ⟨rfl, rfl⟩).1
  cases eq

-- A binding of the function's own takes a direct write. A parameter's referent does not.
example : WritesFilled st (values (.owned (pairV 4 5 6))) full (.write "w" [] (.value "x") "w1") :=
  ⟨by decide, rfl⟩

example : ¬ WritesFilled LedAlike.Projected.projected (LedAlike.Projected.valuation LedAlike.Projected.filled)
    LedAlike.Projected.atRead (.write "s" [] (.value "x") "next") := by
  intro own
  cases own.2

end ReferentVersionsTesting.Filled

#print axioms Kernel.ReferentVersions.replacements_typed
#print axioms Kernel.ReferentVersions.AgreesAt.call_cut
#print axioms Kernel.ReferentVersions.AgreesAt.header_cut
#print axioms Kernel.ReferentVersions.AgreesAt.projected_cut
#print axioms Kernel.ReferentVersions.ValueAt.called
#print axioms Kernel.ReferentVersions.stored_same
#print axioms Kernel.ReferentVersions.ValueAt.header
#print axioms Kernel.ReferentVersions.CallCuts.of_paths
#print axioms Kernel.ReferentVersions.AtFormals.atHeader
#print axioms Kernel.ReferentVersions.AtFormals.headerEdges
#print axioms Kernel.ReferentVersions.values_header
#print axioms Kernel.ReferentVersions.AtFormals.regions
#print axioms Kernel.ReferentVersions.other_at_apart
#print axioms Kernel.ReferentVersions.edit_typed
#print axioms Kernel.ReferentVersions.fills_at
