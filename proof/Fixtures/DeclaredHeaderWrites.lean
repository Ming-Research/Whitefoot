import Fixtures.ProgramCalls

/-!
# The places a loop's header lists and the row of its function

A loop's header lists the places the body may write [STATE-5], and every write
of a body lies under an entry of the function's row [EFF-2]. The programs here
keep their entries as written: an index, a window part with its length, a page,
a segment, a range, a payload and a place below a known prefix. In the control
of each, the setting has another place of the same parameter for every entry
that covers one listed place, so the header still lists that place and no entry
covers it.
-/

namespace Kernel.ReadProgram.Fixtures.DeclaredHeaderWrites

open Kernel.Modules.Fixtures.Forms (demand)

/-- Whether each listed part of a parameter's referent, short of the whole, is
at or below a place the function declares to write. -/
private def partsDeclared {σ : StateSetting} (h : HeaderInfo) (entering : State σ) : Bool :=
  h.writes.all fun (r, c) => c.whole ||
    match entering.formal? r with
    | some d => placesListed (d.writes.filterMap (·.changed [])) [c]
    | none => true

/-- What a loop's header lists of its function's parameters, short of a whole
referent, whether the row declares it, and whether the step is formed. -/
private structure Listed where
  pos : SPos
  parts : List (String × ChangedPlace)
  declared : Bool
  formed : Bool
  deriving Repr

/-- The name the read source gives a function of the program. -/
private def nameOf (b : Built) (fn : String) : Option String :=
  (b.callables.find? fun c => match c.inst.fn with
    | .decl _ n => n == fn
    | _ => false).map (·.name)

private def headersOf (src : SourceProgram) (fn : String) (change : ChapterInput → ChapterInput := id) :
    Option (List Listed) := do
  let b := builtOf given src
  let o := outerOf b
  let name ← nameOf b fn
  let ps ← readPoints b o []
  let prm := ps.code.base.params
  let I := change (chapterInput b o prm)
  let c := srcCode prm (stateParams b o prm I) b.source
  let derives : State I.chapterSetting → Obligation → Bool := ObligationProblem.derives
  let unformed := unformedSteps c derives (statesOf c derives)
  (c.table.filter (·.1.fn == name)).filterMapM fun (q, into) => do
    let .header e acts h := into | return none
    let entering := (← stateAt c derives e).applyAll acts
    return some {
      pos := q.pos
      parts := h.writes.filterMap fun (r, w) => if w.whole then none else (entering.formal? r).map fun d => (d.parameter, w)
      declared := partsDeclared h entering
      formed := !unformed.contains q }

/-- A listed place, and the entry of the same parameter that takes the place of
every entry covering it. -/
private structure Control where
  parameter : String := "w"
  place : ChangedPlace
  other : RowRegion

private def Control.change (k : Control) (name : String) (I : ChapterInput) : ChapterInput :=
  { I with rowWrites := fun f => (I.rowWrites f).map fun (x, r) =>
      if f == name && x == k.parameter && (r.changed []).any (·.takesIn k.place) then (x, k.other) else (x, r) }

/-- The program is accepted, every header of `fn` lists exactly `parts` below
the parameters and the row declares them. With the entry of a control replaced,
each header still lists its place and the comparison fails there. The step is
formed as before, since nothing in formation asks this yet. -/
private def check (label : String) (src : SourceProgram) (parts : List (String × ChangedPlace))
    (controls : List Control) (fn : String := "f") (loops : Nat := 1) : IO Unit := do
  let mut faults : List String := []
  let refusals := refused src
  unless refusals.isEmpty do faults := faults ++ [s!"refused: {refusals}"]
  match headersOf src fn with
  | none => faults := faults ++ ["the program is not read"]
  | some hs =>
    unless hs.length == loops && hs.all (fun h => h.declared && h.formed && h.parts.eraseDups.length == parts.length &&
        parts.all h.parts.contains) do
      faults := faults ++ [s!"headers {repr hs}"]
  let name := (nameOf (builtOf given src) fn).getD fn
  for k in controls do
    unless !(k.other.changed []).any (fun c => parts.any fun p => p.1 == k.parameter && c.takesIn p.2) do
      faults := faults ++ [s!"the replacement covers a listed place"]
    match headersOf src fn (k.change name) with
    | none => faults := faults ++ ["the control is not read"]
    | some hs =>
      unless hs.length == loops && hs.all (fun h => h.parts.contains (k.parameter, k.place) && !h.declared && h.formed) do
        faults := faults ++ [s!"control of {repr k.place}: {repr hs}"]
  demand (faults.map (s!"{label}: " ++ ·))

private def slot : ChangedPlace := { path := [.index "*"] }
private def len : RowRegion := { path := [], selection := .measure "len" }
private def cap : RowRegion := { path := [], selection := .measure "cap" }

#eval check "index" (processBundle (include_str "DeclaredHeaderWrites/index.wf")) [("w", slot)] [⟨"w", slot, len⟩]

private def length : ChangedPlace := { path := [], word := some "len" }

#eval check "last and length" (processBundle (include_str "DeclaredHeaderWrites/last-and-length.wf"))
  [("w", slot), ("w", length)] [⟨"w", slot, cap⟩, ⟨"w", length, cap⟩]
#eval check "ring next and length" (processBundle (include_str "DeclaredHeaderWrites/ring-next-and-length.wf"))
  [("w", slot), ("w", length)] [⟨"w", slot, cap⟩, ⟨"w", length, cap⟩]
#eval check "page" (processBundle (include_str "DeclaredHeaderWrites/page.wf")) [("w", slot)] [⟨"w", slot, len⟩]
#eval check "segment" (processBundle (include_str "DeclaredHeaderWrites/segment.wf")) [("w", slot)] [⟨"w", slot, len⟩]
#eval check "range" (processBundle (include_str "DeclaredHeaderWrites/range.wf")) [("w", slot)] [⟨"w", slot, len⟩]
#eval check "range parameter" (processBundle (include_str "DeclaredHeaderWrites/range-parameter.wf"))
  [("w", slot)] [⟨"w", slot, len⟩]

private def count : ChangedPlace := { path := [.payload "Held" "count"] }

#eval check "payload" (processBundle (include_str "DeclaredHeaderWrites/payload.wf")) [("w", count)]
  [⟨"w", count, { path := [.payload "Held" "other"] }⟩]

private def below : ChangedPlace := { path := [.field "value"], above := some [.field "head"] }

#eval check "cursor" (processBundle (include_str "DeclaredHeaderWrites/cursor.wf")) [("w", below)]
  [⟨"w", below, { path := [.field "mark"] }⟩]

private def left : ChangedPlace := { path := [.field "left"] }
private def right : ChangedPlace := { path := [.field "right"] }

#eval check "nested" (processBundle (include_str "DeclaredHeaderWrites/nested.wf")) [("w", left)]
  [⟨"w", left, { path := [.field "right"] }⟩] (loops := 2)

/- The reference of the write is joined of two targets, and the row declares
the write of each [EFF-2]. -/
#eval check "joined" (processBundle (include_str "DeclaredHeaderWrites/joined.wf")) [("p", left), ("q", right)]
  [⟨"p", left, { path := [.field "right"] }⟩, ⟨"q", right, { path := [.field "left"] }⟩]
#guard !(refused (processBundle (include_str "DeclaredHeaderWrites/joined-undeclared.wf"))).isEmpty

/-! ## Programs of the conformance suite -/

#eval check "an index read before the loop" (processBundle (include_str
  "../../tests/conformance/cases/eff1-pos-reference-index-read-before-loop-writing-index-parameter.wf"))
  [("window", slot)] [⟨"window", slot, len⟩] "write_slot"
#eval check "a range formed before the loop" (processBundle (include_str
  "../../tests/conformance/cases/eff1-pos-range-formed-before-loop-writing-endpoint-parameter.wf"))
  [("window", slot)] [⟨"window", slot, len⟩] "write_run"
#eval check "an element beside the written one" (processBundle (include_str
  "../../tests/conformance/cases/ref2-pos-bystander-preservation.wf"))
  [("values", slot)] [⟨"values", slot, len⟩] "inspect_loop"
#eval check "values beside the written one" (processBundle (include_str
  "../../tests/conformance/cases/eff5-pos-one-argument-bystander-values.wf"))
  [("values", slot)] [⟨"values", slot, len⟩] "inspect_loop"

private def inner : ChangedPlace := { path := [.field "inner"] }

#eval check "a ring placed at the front" (processBundle (include_str
  "../../tests/conformance/cases/state5-pos-front-loop-keeps-capacity.wf"))
  [("cell", { inner with word := some "len" }), ("cell", { inner with word := some "head" }),
    ("cell", { path := [.field "inner", .index "*"] })]
  [⟨"cell", { path := [.field "inner", .index "*"] }, { path := [.field "inner"], selection := .measure "cap" }⟩] "turn"

/- The one write is on the way out of the loop, so its header lists none. -/
#eval check "an index written before the break" (processBundle (include_str
  "../../tests/conformance/cases/eff1-pos-index-parameter-written-before-break.wf")) [] [] "write_slot"

end Kernel.ReadProgram.Fixtures.DeclaredHeaderWrites
