import Fixtures.ProgramCalls

/-! Temporary probe (#2263). -/
namespace Kernel.ReadProgram.Fixtures.ProbeHeaders

private def nameOf (b : Built) (fn : String) : Option String :=
  (b.callables.find? fun c => match c.inst.fn with
    | .decl _ n => n == fn
    | _ => false).map (·.name)

private def parts (src : SourceProgram) : Option (List String) := do
  let b := builtOf given src
  let o := outerOf b
  let name ← nameOf b "f"
  let ps ← readPoints b o []
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let c := srcCode prm (stateParams b o prm I) b.source
  let derives : State I.chapterSetting → Obligation → Bool := ObligationProblem.derives
  let unformed := unformedSteps c derives (statesOf c derives)
  (c.table.filter (·.1.fn == name)).filterMapM fun (q, into) => do
    let .header e acts h := into | return none
    let est ← stateAt c derives e
    let E := est.applyAll acts
    let nexts := (SymCode.nextInputs c q).filterMap fun (p, xs) => (stateAt c derives p).map (·.applyAll xs)
    let vers := (h.writes.map (·.1)).eraseDups.map fun r => (r, E.rootVer r, nexts.map fun s =>
      (s.rootVer r, (E.listedVersions s r ((E.rootVer r).getD "") (h.placesOf r)).map (·.1),
        (s.nodes.take (s.nodes.length - E.nodes.length)).filterMap fun n => match n.kind with
          | .ver (.write a p _) => some (n.name, s!"write {a} {repr p}")
          | .ver (.slots a s p _) => some (n.name, s!"slots {a} {repr s} {repr p}")
          | .ver (.region a b s r) => some (n.name, s!"region {a} {b} {repr s} {repr r}")
          | .ver (.stored a _ k _) => some (n.name, s!"stored {a} {k}")
          | .ver _ => some (n.name, "other")
          | _ => none))
    return some s!"unformed {unformed.map (·.pos)} at {q.pos}; writes {repr h.writes}; summaries {repr h.summaries}; acts {est.actsFormed acts}, formedIn {h.formedIn E nexts}, kept {h.keptByNexts E nexts}, unlisted {nexts.map (h.unlisted E)}, keptBy {nexts.map (h.keptBy E)}, describes {(E :: nexts).map h.describesInput}, rooted {E.knownRooted}, whole {E.wholeValues}, counts {nexts.map (h.countsIn E)}; versions {repr vers}"

private def probe (label text : String) : IO Unit := do
  let src := processBundle (text ++ "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n")
  IO.println s!"PROBE {label}: refused {(refusalsOf src id true).map fun (w, s) => (w, (s.map (lineAt src)).getD "")}; types {typingRefusals src}; unread {(unreadIn src).map (·.2)}; headers {parts src}"

private def loopOf (sig row req : String) (before body : List String) : String :=
  "fn f(" ++ sig ++ ") -> result: unit " ++ row ++ (if req == "" then "" else " contract {\n  requires " ++ req ++ ";\n}") ++
    " {\n" ++ String.join (before.map fun l => "  " ++ l ++ "\n") ++ "  for (i in 0_u64..2_u64) {\n" ++
    String.join (body.map fun l => "    " ++ l ++ "\n") ++ "  }\n  return unit;\n}\n"

private def single (sig row req : String) (body : List String) : String :=
  "fn f(" ++ sig ++ ") -> result: unit " ++ row ++ (if req == "" then "" else " contract {\n  requires " ++ req ++ ";\n}") ++
    " {\n" ++ String.join (body.map fun l => "  " ++ l ++ "\n") ++ "  return unit;\n}\n"

private def lastLen := "writes(w.last), writes(w.len)"
private def takes (t arg cond : String) := loopOf s!"w: &{t}" lastLen "" [] [s!"if {cond} \{", s!"  let taken = take_back(window: {arg});", "}"]

#eval probe "take static" (takes "Slots<u64, 4>" "w" "0_u64 < w^.len")
#eval probe "take static greater" (takes "Slots<u64, 4>" "w" "w^.len > 0_u64")
#eval probe "take static borrow" (takes "Slots<u64, 4>" "&w^" "0_u64 < w^.len")
#eval probe "take runtime" (takes "Slots<u64>" "w" "0_u64 < w^.len")
#eval probe "take no loop" (single "w: &Slots<u64, 4>" lastLen "" ["if 0_u64 < w^.len {", "  let taken = take_back(window: w);", "}"])
#eval probe "take required" (single "w: &Slots<u64, 4>" lastLen "0_u64 < w^.len" ["let taken = take_back(window: w);"])
#eval probe "take below a field" ("struct Holder {\n  slots: Slots<u64, 4>;\n}\n\n" ++ loopOf "w: &Holder"
  "writes(w.slots.last), writes(w.slots.len)" "" [] ["if 0_u64 < w^.slots.len {", "  let taken = take_back(window: &w^.slots);", "}"])
#eval probe "ring place" (loopOf "w: &Ring<u64>" "reads(w.cap), writes(w.len), writes(w.next)" "" []
  ["if w^.len < w^.cap {", "  place_back(window: w, value: i);", "}"])
#eval probe "ring place below a box" (loopOf "w: &Box<Ring<u64>>" "reads(w.inner.cap), writes(w.inner.len), writes(w.inner.next)" "" []
  ["if w^.inner.len < w^.inner.cap {", "  place_back(window: &w^.inner, value: i);", "}"])
#eval probe "ring place static cap" (loopOf "w: &Ring<u64, 4>" "reads(w.cap), writes(w.len), writes(w.next)" "" []
  ["if w^.len < w^.cap {", "  place_back(window: w, value: i);", "}"])

private def setFirst := "fn first(run: &[u64], value: u64) -> result: unit writes(run) {\n  if 0_u64 < run^.len {\n    set run^[0_u64] = value;\n  }\n  return unit;\n}\n\n"

#eval probe "page call" (setFirst ++ loopOf "w: &Paged<u64>, k: u64" "reads(w.len), writes(w.pages[k])" "k < w^.pages.len" []
  ["first(run: &w^.pages[k], value: i);"])
#eval probe "page before" (loopOf "w: &Paged<u64>, k: u64" "reads(w.len), writes(w.pages[k])" "k < w^.pages.len" ["let page = &w^.pages[k];"]
  ["if 0_u64 < page^.len {", "  set page^[0_u64] = i;", "}"])
#eval probe "page through a row" (setFirst ++ (single "w: &Paged<u64>, k: u64" "reads(w.len), writes(w.pages[k])" "k < w^.pages.len"
  ["first(run: &w^.pages[k], value: 1_u64);"]).replace "fn f(" "fn page(" ++ "\n" ++
  loopOf "w: &Paged<u64>, k: u64" "reads(w.len), writes(w.pages[k])" "k < w^.pages.len" [] ["page(w: w, k: k);"])
#eval probe "page whole" (loopOf "w: &Paged<u64>, k: u64" "writes(w)" "k < w^.pages.len" []
  ["let page = &w^.pages[k];", "if 0_u64 < page^.len {", "  set page^[0_u64] = i;", "}"])
#eval probe "segment call" (setFirst ++ loopOf "w: &Segments<u64>, k: u64" "writes(w[k])" "k < w^.len" []
  ["first(run: &w^[k], value: i);"])
#eval probe "segment before" (loopOf "w: &Segments<u64>, k: u64" "writes(w[k])" "k < w^.len" ["let segment = &w^[k];"]
  ["if 0_u64 < segment^.len {", "  set segment^[0_u64] = i;", "}"])
#eval probe "segment inside" (loopOf "w: &Segments<u64>, k: u64" "writes(w[k])" "k < w^.len" []
  ["if 0_u64 < w^[k].len {", "  set w^[k][0_u64] = i;", "}"])
#eval probe "segment through a row" (setFirst ++ (single "w: &Segments<u64>, k: u64" "writes(w[k])" "k < w^.len"
  ["first(run: &w^[k], value: 1_u64);"]).replace "fn f(" "fn segment(" ++ "\n" ++
  loopOf "w: &Segments<u64>, k: u64" "writes(w[k])" "k < w^.len" [] ["segment(w: w, k: k);"])

private def shelves := "struct Leaf {\n  left: u64;\n  right: u64;\n}\n\nstruct Inner {\n  pair: Leaf;\n}\n\nstruct Shelf {\n  pair: Leaf;\n  inner: Inner;\n}\n\nstruct Holder {\n  shelf: Shelf;\n  mark: u64;\n}\n\n"

#eval probe "cursor over records" (shelves ++ loopOf "w: &Holder" "writes(w.shelf.inner.pair.left), writes(w.shelf.pair.left)" ""
  ["let cursor = &w^.shelf.pair;"] ["set cursor^.left = i;", "set cursor = &w^.shelf.inner.pair;"])
#eval probe "cursor over records declared above" (shelves ++ loopOf "w: &Holder" "writes(w.shelf)" ""
  ["let cursor = &w^.shelf.pair;"] ["set cursor^.left = i;", "set cursor = &w^.shelf.inner.pair;"])

private def nodes := "struct Node {\n  value: u64;\n  next: Option<Box<Node>>;\n}\n\nstruct Holder {\n  head: Node;\n  mark: u64;\n}\n\n"

#eval probe "list" (nodes ++ loopOf "w: &Holder" "writes(w.head)" "" ["let cursor = &w^.head;"]
  ["match cursor^.next {", "  Some(value: child) => {", "    set cursor = &child^.inner;", "  }", "  None() => {", "    break;", "  }", "}",
   "set cursor^.value = i;"])
#eval probe "chain" ("enum Chain {\n  End();\n  Next(stamp: u64, tail: Box<Chain>);\n}\n\nstruct Holder {\n  head: Chain;\n  mark: u64;\n}\n\n" ++
  loopOf "w: &Holder" "writes(w.head)" "" ["let cursor = &w^.head;"]
  ["match cursor^ {", "  End() => {", "    break;", "  }", "  Next(stamp: value, tail: rest) => {", "    set value^ = i;",
   "    set cursor = &rest^.inner;", "  }", "}"])

#eval probe "array element" ("struct Rec {\n  value: u8;\n}\n\n" ++ loopOf "w: &Array<Rec, 4>, k: u64" "writes(w[k])" "k < 4_u64" []
  ["set w^[k] = Rec(value: 9_u8);"])
#eval probe "array element by length" (loopOf "w: &Array<u64, 4>, k: u64" "writes(w[k])" "k < w^.len" [] ["set w^[k] = i;"])

end Kernel.ReadProgram.Fixtures.ProbeHeaders
