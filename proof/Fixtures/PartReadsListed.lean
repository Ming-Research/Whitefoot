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

/-- A read of an aggregate parameter is not an integer operand of
an entry position. A name missing from the frozen frame has no value
there either. -/
def entryOperand (ty : T) (present : Bool) : Bool :=
  let σ := setting false false []
  let sig : EntrySig σ := { fn := "f", ctx := {}, params := [("i", ty, false)],
                             contract := { params := ["i"], result := "result", requires := [], ensures := [] } }
  let st := (stateAtEntry σ sig).applyAll [.read "a" "i" []]
  let d := formalReads σ sig "r"
  ((n "i").atEntry { d with params := if present then d.params else [] } st).isSome

/-- A write uses the reference even when its target is the whole known
parameter. A summary of two roots supplies no such unique root. -/
def writeVia (base : T) (path : SPath) (rows : List RowRegion) (joined := false) : Bool :=
  let σ := setting true false rows
  let st := entryRoots σ {
    fn := "f", ctx := {}, params := [("r", T.ref base, true), ("s", T.ref base, true), ("i", u64, false)]
    contract := { params := ["r", "s", "i"], result := "result", requires := [], ensures := [] } }
  let alternatives := st.targetsOf st.nodes.length "&r" ++ st.targetsOf st.nodes.length "&s"
  let st := st.addNode "either" (.val (.summary alternatives)) (T.ref base)
  let ptr := if joined then "either" else "&r"
  let act : Act σ := .through ptr path (.value "x") "target written"
  (st.targetsOf st.nodes.length ptr).length == (if joined then 2 else 1) &&
    act.partsListed ObligationProblem.derives st [.read "j" "i" []]

/-- The offset is one of two parameters, without either equality
holding unconditionally. The choice alone does not observe a tag. -/
def eitherTag (arms : List String) : Bool :=
  let σ := setting false false []
  let eq := fun x => Rel.cmp .eq (n "choice") (n x)
  let st := stateAtEntry σ {
    fn := "f", ctx := {}, params := [("r", T.ref (.arr .insn), true),
      ("i", u64, false), ("k", u64, false), ("choice", u64, false)]
    contract := {
      params := ["r", "i", "k", "choice"], result := "result",
      requires := .rel (.truth2 .bor (eq "i") (eq "k")) ::
        arms.map (fun x => .rel (tag (.index ref (n x)))), ensures := [] } }
  let act : Act σ := .form "made" "r^" [.index "j", payload] (T.ref u64) none
  act.partsListed ObligationProblem.derives st
    [.read "first" "i" [], .read "second" "k" [], .read "j" "choice" []]

/-- The descriptor freezes i before a write replaces its value with k. -/
def overwritten (old : Bool) : Bool :=
  let σ := setting false false []
  let st := stateAtEntry σ {
    fn := "f", ctx := {}, params := [("r", T.ref (.arr .insn), true), ("i", u64, false), ("k", u64, false)]
    contract := {
      params := ["r", "i", "k"], result := "result",
      requires := [.rel (tag (.index ref (n "i")))], ensures := [] } }
  let act : Act σ := .form "made" "r^" [.index (if old then "first" else "last"), payload] (T.ref u64) none
  let before := st.applyAll [.read "first" "i" [], .read "other" "k" [], .write "i" [] (.value "other") "next"]
  act.partsListed ObligationProblem.derives before [.read "last" "i" []]

/-- The two diagonal observations do not also name the off-diagonal
payload. Use the same two captured operands in all three paths. -/
def diagonal (second : String) : Bool :=
  let σ := setting false false []
  let diagonalTag := fun x => Stated.rel (tag (.index (.index ref (n x)) (n x)))
  let st := stateAtEntry σ {
    fn := "f", ctx := {}, params := [("r", T.ref (.arr (.arr .insn)), true), ("i", u64, false), ("k", u64, false)]
    contract := {
      params := ["r", "i", "k"], result := "result",
      requires := [diagonalTag "i", diagonalTag "k"], ensures := [] } }
  let act : Act σ := .form "made" "r^" [.index "first", .index second, payload] (T.ref u64) none
  act.partsListed ObligationProblem.derives st [.read "first" "i" [], .read "second" "k" []]

/-- A changed dependency must not prevent a different complete
observation from supplying a comparison. Rebinding the reference
itself removes the old descriptor from consideration altogether. -/
private def candidates (replaceIndex replaceRef : Bool) : Bool :=
  let σ := setting false false []
  let slot := fun x => Term.index ref (n x)
  let st := entryRoots σ {
    fn := "f", ctx := {}, params := [("r", T.ref (.arr .insn), true),
      ("s", T.ref (.arr .insn), true), ("i", u64, false), ("k", u64, false)]
    contract := {
      params := ["r", "s", "i", "k"], result := "result",
      requires := ["i", "k"].map fun x => .rel (tag (slot x)), ensures := [] } }
  let st := if replaceIndex then st.setRoot "i" (entryVerName "k") else st
  let st := if replaceRef then st.setRoot "r" (entryVerName "s") else st
  let request := fun x => ReadUse.mk [] "r" (slot x) (some false)
  let choices := ObligationProblem.pathChoices st (request "k")
  let expected := if replaceRef then [] else if replaceIndex then ["k"] else ["i", "k"]
  -- A private input also has a name. Check the version behind the
  -- mapped read, and compare the unfiltered pair after replacement.
  let readsVersion := fun asked =>
    let (view, m) := st.valuesFor ["r"] (ObligationProblem.entryVersion st) (some asked)
    match (m.deref "r").bind view.node? with
    | some ⟨_, .val (.read v []), _⟩ => v == entryVerName "r^"
    | _ => false
  choices.length == expected.length &&
    (choices.zip expected).all (fun (pair, x) => pair.1.term.beq (slot x)) &&
    readsVersion (choices.map Prod.fst) == !replaceRef &&
    readsVersion [request "i", request "k"] == (!replaceRef && !replaceIndex)

def casesOfParts : List (String × Bool) := [
  ("two frozen candidates", candidates false false),
  ("one remaining frozen candidate", candidates true false),
  ("different reference capture", candidates false true),
  ("one complete path", diagonal "first"),
  ("mixed paths", !diagonal "second"),
  ("two observed alternatives", eitherTag ["i", "k"]),
  ("missing second alternative", !eitherTag ["i"]),
  ("missing first alternative", !eitherTag ["k"]),
  ("entry position after write", overwritten true),
  ("replacement position", !overwritten false),
  ("named ring write through", writeVia (.arr u64) [.index "j"] [{ path := [.index "i"] }]),
  ("unnamed ring write through", !writeVia (.arr u64) [.index "j"] []),
  ("unnamed payload write through", !writeVia .insn [payload] []),
  ("named payload write through", writeVia .insn [payload] [{ path := [] }]),
  ("two possible roots", writeVia (.arr u64) [.index "j"] [] true),
  ("integer entry operand", entryOperand u64 true),
  ("aggregate entry operand", !entryOperand .pair true),
  ("absent entry operand", !entryOperand u64 false),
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
