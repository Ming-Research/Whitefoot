import Fixtures.ProgramCalls

/-!
# The places a loop's header lists and the row of its function

A loop's header lists the places the body may write [STATE-5], and every write
of a body lies under an entry of the function's row [EFF-2]. The programs here
keep their entries as written: an index, a window part with its length, a page,
a segment, a range, an element of a range and a payload. In the control of
each, the setting has another place of the same parameter for every entry that
covers one listed place, so the header still lists that place and no entry
covers it: formation then refuses the loop by the comparison with the
declaration alone (`HeaderInfo.partsDeclared`).
-/

namespace Kernel.ReadProgram.Fixtures.DeclaredHeaderWrites

open Kernel.Modules.Fixtures.Forms (demand)

/-- What a loop's header lists of its function's parameters, short of a whole
referent, whether the row declares it, whether every version of a next input is
known to differ at listed places alone, what formation asks of the next inputs
with both, and whether the step is formed. -/
private structure Listed where
  pos : SPos
  parts : List (String × ChangedPlace)
  declared : Bool
  listed : Bool
  kept : Bool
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
    let nexts := (SymCode.nextInputs c q).filterMap fun (p, xs) => (stateAt c derives p).map (·.applyAll xs)
    return some {
      pos := q.pos
      parts := h.writes.filterMap fun (r, w) => if w.whole then none else (entering.formal? r).map fun d => (d.parameter, w)
      declared := h.partsDeclared entering
      listed := nexts.all fun s => (h.unlisted entering s).isEmpty
      kept := h.keptByNexts entering nexts
      formed := !unformed.contains q }

/-- A listed place, and the entry of the same parameter that takes the place of
every entry covering it. -/
private structure Control where
  parameter : String := "w"
  place : ChangedPlace
  other : RowRegion

private def Control.change (k : Control) (name : String) (I : ChapterInput) : ChapterInput :=
  { I with rowWrites := fun f => (I.rowWrites f).map fun (x, r) =>
      if f == name && x == k.parameter && r.declaredPlaces.any (·.takesIn k.place) then (x, k.other) else (x, r) }

/-- The program is refused `refuses` alone, every header of `fn` lists exactly `parts` below
the parameters and the row declares them. With the entry of a control replaced,
each header still lists its place, the versions still differ at listed places
alone, and the comparison with the declaration refuses the step. -/
private def check (label : String) (src : SourceProgram) (parts : List (String × ChangedPlace))
    (controls : List Control) (fn : String := "f") (loops : Nat := 1)
    (refuses : List (String × String) := []) : IO Unit := do
  let mut faults : List String := []
  let refusals := refused src
  unless refusals == refuses do faults := faults ++ [s!"refused: {refusals}"]
  match headersOf src fn with
  | none => faults := faults ++ ["the program is not read"]
  | some hs =>
    unless hs.length == loops && hs.all (fun h => h.declared && h.listed && h.kept && h.formed &&
        h.parts.eraseDups.length == parts.length &&
        parts.all h.parts.contains) do
      faults := faults ++ [s!"headers {repr hs}"]
  let name := (nameOf (builtOf given src) fn).getD fn
  for k in controls do
    unless !k.other.declaredPlaces.any (fun c => parts.any fun p => p.1 == k.parameter && c.takesIn p.2) do
      faults := faults ++ [s!"the replacement covers a listed place"]
    match headersOf src fn (k.change name) with
    | none => faults := faults ++ ["the control is not read"]
    | some hs =>
      unless hs.length == loops && hs.all (fun h => h.parts.contains (k.parameter, k.place) &&
          !h.declared && h.listed && !h.kept && !h.formed) do
        faults := faults ++ [s!"control of {repr k.place}: {repr hs}"]
  demand (faults.map (s!"{label}: " ++ ·))

private def slot : ChangedPlace := { path := [.index "*"] }
private def len : RowRegion := { path := [], selection := .measure "len" }
private def cap : RowRegion := { path := [], selection := .measure "cap" }

#eval check "index" (processBundle (include_str "DeclaredHeaderWrites/index.wf")) [("w", slot)] [⟨"w", slot, len⟩]

private def length : ChangedPlace := { path := [], word := some "len" }

/- Forwarding w preserves the length fact from the guard. A condition on
the loop counter alone leaves exactly the call requirement outstanding. -/
private def lastText := include_str "DeclaredHeaderWrites/last-and-length.wf"
private def nextText := include_str "DeclaredHeaderWrites/ring-next-and-length.wf"

#eval check "last and length" (processBundle lastText)
  [("w", slot), ("w", length)] [⟨"w", slot, cap⟩, ⟨"w", length, cap⟩]
#eval check "ring next and length" (processBundle nextText)
  [("w", slot), ("w", length)] [⟨"w", slot, cap⟩, ⟨"w", length, cap⟩]
#guard refused (processBundle (lastText.replace "0_u64 < w^.len" "i == 0_u64")) ==
  [("requirement", "let taken = take_back(window: w);")]
#guard refused (processBundle (nextText.replace "w^.len < 4_u64" "i == 0_u64")) ==
  [("requirement", "place_back(window: w, value: i);")]

#eval check "page" (processBundle (include_str "DeclaredHeaderWrites/page.wf")) [("w", slot)] [⟨"w", slot, len⟩]
#eval check "segment" (processBundle (include_str "DeclaredHeaderWrites/segment.wf")) [("w", slot)] [⟨"w", slot, len⟩]
#eval check "range" (processBundle (include_str "DeclaredHeaderWrites/range.wf")) [("w", slot)] [⟨"w", slot, len⟩]
/- The header lists the element by its own place, which has no step for the
range. The entry selects the element in the range. -/
#eval check "element of a range" (processBundle (include_str "DeclaredHeaderWrites/range-element.wf"))
  [("w", slot)] [⟨"w", slot, len⟩]
#eval check "range parameter" (processBundle (include_str "DeclaredHeaderWrites/range-parameter.wf"))
  [("w", slot)] [⟨"w", slot, len⟩]

private def rangeField := processBundle "struct Pair {
  left: u64;
  right: u64;
}

fn store(target: &u64, value: u64) -> result: unit writes(target) {
  set target^ = value;
  return unit;
}

fn f(w: &Slots<Pair, 4>, lo: u64, hi: u64, j: u64) -> result: unit writes(w[lo..hi][j].left) contract {
  requires lo <= hi;
  requires hi <= w^.len;
  requires j < hi - lo;
} {
  for (i in 0_u64..2_u64) {
    let run = &w^[lo..hi];
    store(target: &run^[j].left, value: i);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"

private def parameterField := processBundle "struct Pair {
  left: u64;
  right: u64;
}

fn f(w: &[Pair], j: u64) -> result: unit writes(w[j].left) contract {
  requires j < w^.len;
} {
  for (i in 0_u64..2_u64) {
    set w^[j].left = i;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"

private def filledSlots := processBundle "fn f(w: &Slots<u64, 4>) -> result: unit writes(w.filled), writes(w.len) {
  for (i in 0_u64..2_u64) {
    clear(window: w);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"

/- The entry and the written place go on with a field below the element. -/
private def slotLeft : ChangedPlace := { path := [.index "*", .field "left"] }

#eval check "field of an element of a range" rangeField
  [("w", slotLeft)] [⟨"w", slotLeft, { path := [.index "j", .field "right"] }⟩]
#eval check "field of an element of a range parameter"
  parameterField
  [("w", slotLeft)] [⟨"w", slotLeft, { path := [.index "j", .field "right"] }⟩]
#eval check "filled and length" filledSlots
  [("w", slot), ("w", length)] [⟨"w", slot, cap⟩, ⟨"w", length, cap⟩]

private def count : ChangedPlace := { path := [.payload "Held" "count"] }

#eval check "payload" (processBundle (include_str "DeclaredHeaderWrites/payload.wf")) [("w", count)]
  [⟨"w", count, { path := [.payload "Held" "other"] }⟩]

private def left : ChangedPlace := { path := [.field "left"] }
private def right : ChangedPlace := { path := [.field "right"] }

#eval check "nested" (processBundle (include_str "DeclaredHeaderWrites/nested.wf")) [("w", left)]
  [⟨"w", left, { path := [.field "right"] }⟩] (loops := 2)

/- The reference of the write is joined of two targets, and the row declares
the write of each [EFF-2]. -/
#eval check "joined" (processBundle (include_str "DeclaredHeaderWrites/joined.wf")) [("p", left), ("q", right)]
  [⟨"p", left, { path := [.field "right"] }⟩, ⟨"q", right, { path := [.field "left"] }⟩]
#guard (refused (processBundle (include_str "DeclaredHeaderWrites/joined-undeclared.wf"))).contains
  ("unformed step", "for (i in 0_u64..2_u64) {")

/-! ## The places an entry declares

An element of a run has a spelling with a step for the run and one without it.
Both keep the fields below the element, and an entry of a whole run names no
element. -/

private def element (sel : SRowSelection) : RowRegion :=
  { path := [], selection := sel, suffix := [.index "j", .field "left"] }

#guard (element (.interval "lo" "hi")).declaredPlaces ==
  [{ path := [.index "*", .index "j", .field "left"] }, { path := [.index "*", .field "left"] }]
#guard placesListed (element (.interval "lo" "hi")).declaredPlaces [{ path := [.index "*", .field "left"] }]
#guard !placesListed (element (.interval "lo" "hi")).declaredPlaces [{ path := [.index "*", .field "right"] }]
#guard !placesListed (element (.interval "lo" "hi")).declaredPlaces [slot]
#guard !placesListed (element (.interval "lo" "hi")).declaredPlaces [length]
#guard placesListed (element (.page "k")).declaredPlaces
  [{ path := [.field "pages", .index "*", .index "*", .field "left"] }]
#guard ({ path := [.field "inner"], selection := .segment "k" } : RowRegion).declaredPlaces ==
  [{ path := [.field "inner", .index "*"] }]
#guard len.declaredPlaces == [length]

/- A subscript below the last or the next slot goes into what the slot holds: the
entry covers that element and not the slot. The filled and the free slots are runs. -/
#guard ["last", "next"].all fun part =>
  let places := ({ path := [], selection := .window part, suffix := [.index "j"] } : RowRegion).declaredPlaces
  !placesListed places [slot] && placesListed places [{ path := [.index "*", .index "*"] }]
#guard ["filled", "free"].all fun part =>
  placesListed (({ path := [], selection := .window part, suffix := [.index "j"] } : RowRegion).declaredPlaces) [slot]

/-! ## Programs of the conformance suite -/

#eval check "an index read before the loop" (processBundle (include_str
  "../../tests/conformance/cases/eff1-pos-reference-index-read-before-loop-writing-index-parameter.wf"))
  [("window", slot)] [⟨"window", slot, len⟩] "write_slot"
#eval check "a range formed before the loop" (processBundle (include_str
  "../../tests/conformance/cases/eff1-pos-range-formed-before-loop-writing-endpoint-parameter.wf"))
  [("window", slot)] [⟨"window", slot, len⟩] "write_run"
/- Another function of the two below writes an element at an offset its contract
bounds by the array's written length, which the model does not take for the
array's `len`. -/
private def bystander : List (String × String) := [("state", "set values^[index] = BystanderRecord(value: 9_u8);")]

#eval check "an element beside the written one" (processBundle (include_str
  "../../tests/conformance/cases/ref2-pos-bystander-preservation.wf"))
  [("values", slot)] [⟨"values", slot, len⟩] "inspect_loop" (refuses := bystander)
#eval check "values beside the written one" (processBundle (include_str
  "../../tests/conformance/cases/eff5-pos-one-argument-bystander-values.wf"))
  [("values", slot)] [⟨"values", slot, len⟩] "inspect_loop" (refuses := bystander)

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
