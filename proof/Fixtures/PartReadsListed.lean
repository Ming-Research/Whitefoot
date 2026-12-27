import Fixtures.StateCounterexamples
import Whitefoot.PartReadsListed

/-!
# What a parameter's row and clauses name on the way to a part

Hand-built entry states and the acts evaluating `&r^...`. Only the descriptor
and the type cells that `Act.partsListed` consults matter here. For a ring the
type has no range kind, so its slot cannot be inferred from the offset.
-/

namespace PartReadsProbe

open Kernel RelProbe StateProbe

def setting (ring single : Bool) (rows : List RowRegion) : StateSetting :=
  { stSetting with
    toRelSetting := { RelProbe.setting with
      variants := fun (t : T) => if single && t == T.insn then some ["Jump"] else tVariants t }
    rangeCells := if ring then none else some StateCounter.arrayCells
    rowPaths := fun _ x => if x == "r" then rows else [] }

inductive Offset where
  | direct
  | copied
  | successor

def listed (base result : T) (path : SPath) (rows : List RowRegion) (reqs : List Stated)
    (ring := false) (single := false) (offset := Offset.direct) : Bool :=
  let σ := setting ring single rows
  let st := stateAtEntry σ {
    fn := "f", ctx := {}, params := [("r", T.ref base, true), ("i", u64, false), ("k", u64, false)]
    contract := { params := ["r", "i", "k"], result := "result", requires := reqs, ensures := [] } }
  let done : List (Act σ) := match offset with
    | .direct => [.read "j" "i" []]
    | .copied => [.read "a" "i" [], .declare "copy" "copy" "a" "v", .read "j" "copy" []]
    | .successor => [.read "a" "i" [], .lit "one" (u 1) u64, .row "j" "+" ["a", "one"] u64]
  let act : Act σ := .form "made" "r^" path (T.ref result) none
  act.partsListed ObligationProblem.derives st done

def ring (el : T) (rows : List RowRegion) (offset := Offset.direct) : Bool :=
  listed (.arr el) el [.index "j"] rows [] (ring := true) (offset := offset)

def tag (t : Term) : Rel := .isV t false "Jump"
def ref : Term := .deref (.name "r")
def payload : SStep := .payload "Jump" "t"
def item (reqs : List Stated) (offset := Offset.direct) : Bool :=
  listed (.arr .insn) u64 [.index "j", payload] [] reqs (offset := offset)

def casesOfParts : List (String × Bool) := [
  ("ring element", ring u64 [{ path := [.index "i"] }]),
  ("copied offset", ring u64 [{ path := [.index "i"] }] .copied),
  ("field of a ring element", listed (.arr .pair) u64 [.index "j", .field "lo"]
    [{ path := [.index "i", .field "lo"] }] [] (ring := true)),
  ("measure of a ring element", ring (.arr u64) [{ path := [.index "i"], selection := .measure "len" }]),
  ("pure ring formation", !ring u64 []),
  ("only the ring length", !ring u64 [{ path := [], selection := .measure "len" }]),
  ("enum read by a match", listed .insn u64 [payload] [{ path := [] }] []),
  ("required tag", listed .insn u64 [payload] [] [.rel (tag ref)]),
  ("only one variant", listed .insn u64 [payload] [] [] (single := true)),
  ("unobserved tag", !listed .insn u64 [payload] [] []),
  ("every position", item [.range {
    name := "tags", binders := [{ var := "b", lo := lit 0, hi := .measure ref "len" }],
    guards := [], concl := [tag (.index ref (n "b"))] }]),
  ("computed position", item [.rel (tag (.index ref (.add (n "i") (lit 1))))] .successor),
  ("different position", !item [.rel (tag (.index ref (n "k")))]),
  ("different computed position", !item [.rel (tag (.index ref (.add (n "i") (lit 2))))] .successor)]

#eval show IO Unit from do
  let bad := (casesOfParts.filter (!·.2)).map (·.1)
  unless bad.isEmpty do throw (IO.userError ("part reads: " ++ ", ".intercalate bad))

end PartReadsProbe
