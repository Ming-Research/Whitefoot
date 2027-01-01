import Fixtures.States
import Whitefoot.Safety

/-!
# A supplied declaration with the same wrong context on both sides (#2189)

Agreement of invariant positions alone lets both contexts treat the
function as having a source body. The trusted result meets an empty
contract and has type Pair, but its fields violate Pair's invariant.
The caller would assume that invariant if the reading omitted the
supplied flag. Only this flag differs between the two readings.
-/

namespace SuppliedInvariants

open Kernel RelProbe StateProbe

def signature (flag : Bool) : EntrySig stSetting :=
  { fn := "make", params := [],
    contract := { params := [], result := "w", requires := [], ensures := [] },
    ctx := { results := [("w", T.pair)], supplied := flag } }

def call (flag : Bool) : CallInfo stSetting :=
  { callee := "make", contract := (signature flag).contract, ctx := (signature flag).ctx,
    values := [], result := "made", resultTy := T.pair, site := "call make" }

def result : RootEntry stSetting.toRelSetting := entryOf "w" T.pair (.owned (pairV 5 3 0))

theorem meets (flag : Bool) :
    ResultMeets stSetting (signature flag) T.pair [] result.root {} {} ([] : List Root) result.held := by
  refine ⟨⟨pairV 5 3 0, rfl⟩, rfl, ?_⟩
  intro _ e he
  cases he

def guaranteed (flag : Bool) : Bool :=
  (call flag).carriedPosts.all (decideStated stSetting.toRelSetting
    (returnFrame stSetting [] result {} {} ([] : List Root)))

#guard (call false).clausesFormed && (call true).clausesFormed
#guard (call false).carriedPosts.length == 1 && !guaranteed false
#guard (call true).carriedPosts.isEmpty && guaranteed true

end SuppliedInvariants

/-! ## A close needs the scope of the carried clause

This is a comparison of abstract readings. A state invariant cannot name
the close's parameter in source. If a reading lets it do so, the generated
postcondition can still form. The frame with no parameters leaves the
field read undefined. In the caller's frame the read succeeds and the
same conclusion is false. -/

namespace SuppliedInvariants.Close

open Kernel RelProbe StateProbe

private def optional (t : T) : Bool := t == T.insn

def model : StateSetting :=
  { stSetting with
    variants := fun (t : T) => if optional t then some ["Some", "None"] else tVariants t
    payloadField := fun (t : T) v f =>
      if optional t && v == "Some" && f == "value" then some (0, T.pair) else tPayloadField t v f
    carriedClause := fun _ =>
      ("w", .range (overI [] [.cmp .le (.field (n "p") "lo") (.field (n "w") "lo")])) }

def clauses := Prelude.closedInvariants model T.insn

def closeInfo : CallInfo model :=
  { callee := "close", contract := { params := ["p"], result := "r", requires := [], ensures := clauses },
    ctx := { params := [("p", T.pair)], results := [("r", T.insn)], supplied := true },
    values := [("p", "arg")], result := "made", resultTy := T.insn, site := "close" }

def frame (withParam : Bool) : RelFrame model.toRelSetting :=
  let ps : List (RootEntry model.toRelSetting) :=
    if withParam then [⟨"p", rootOf "p", .owned (pairV 5 6 0), T.pair⟩] else []
  let somePair := Owned.agg false 0 (Parts.ofList [some (pairV 3 4 0)])
  returnFrame model ps ⟨"r", rootOf "r", .owned somePair, T.insn⟩ {} {} ([] : List Root)

def selected (b : Bool) : Bool :=
  evalRel model.toRelSetting (frame b) (.isV (n "r") false "Some") == some true

def holds (b : Bool) : Bool :=
  clauses.all fun e => decideStated model.toRelSetting (frame b) (e.atResult "r").1

-- The same payload type with its ordinary invariant needs only its binder.
def scopedModel : StateSetting := { model with carriedClause := tCarried }

#guard (carriedUnformed scopedModel T.pair).isEmpty
#guard !(carriedUnformed model T.pair).isEmpty
#guard closeInfo.clausesFormed && clauses.length == 1
#guard selected false && selected true
#guard holds false && !holds true

end SuppliedInvariants.Close
