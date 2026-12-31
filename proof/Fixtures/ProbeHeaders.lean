import Fixtures.ProgramCalls

/-! Temporary probe (#2263). -/
namespace Kernel.ReadProgram.Fixtures.ProbeHeaders

private def nameOf (b : Built) (fn : String) : Option String :=
  (b.callables.find? fun c => match c.inst.fn with
    | .decl _ n => n == fn
    | _ => false).map (·.name)

private def declaredParts {σ : StateSetting} (h : HeaderInfo) (entering : State σ) : List Bool :=
  h.writes.map fun (r, c) => c.whole ||
    match entering.formal? r with
    | some d => placesListed (d.writes.filterMap (·.changed [])) [c]
    | none => true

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
    let declared := declaredParts h E
    return some s!"declared {declared}, unformed {unformed.map (·.pos)} at {q.pos}; writes {repr h.writes}; summaries {repr h.summaries}; acts {est.actsFormed acts}, formedIn {h.formedIn E nexts}, kept {h.keptByNexts E nexts}, unlisted {nexts.map (h.unlisted E)}, keptBy {nexts.map (h.keptBy E)}, describes {(E :: nexts).map h.describesInput}, rooted {E.knownRooted}, whole {E.wholeValues}, counts {nexts.map (h.countsIn E)}"

private def why (src : SourceProgram) : List String := Id.run do
  let b := builtOf given src
  let o := outerOf b
  let some ps := readPoints b o [] | return ["unread"]
  let prm := ps.code.base.params
  let I := chapterInput b o prm
  let c := srcCode prm (stateParams b o prm I) b.source
  let derives : State I.chapterSetting → Obligation → Bool := ObligationProblem.derives
  return (callRejections c derives).map fun r => match r.obligation with
    | .defined _ n t => s!"defined {n} {t.key}"
    | .scopedDefined _ n _ t => s!"scoped {n} {t.key}"
    | .holds _ n (.rel x) _ => s!"holds {n} {x.writtenKey}"
    | .holds _ n _ _ => s!"holds range {n}"
    | .routed .. => "routed"
    | .entails .. => "entails"

private def probe (label text : String) : IO Unit := do
  let src := processBundle (text ++ "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n")
  IO.println s!"PROBE {label}: refused {(refusalsOf src id true).map fun (w, s) => (w, (s.map (lineAt src)).getD "")}; why {why src}; types {typingRefusals src}; unread {(unreadIn src).map (·.2)}; headers {parts src}"

private def loopOf (sig row req : String) (before body : List String) : String :=
  "fn f(" ++ sig ++ ") -> result: unit " ++ row ++ (if req == "" then "" else " contract {\n  requires " ++ req ++ ";\n}") ++
    " {\n" ++ String.join (before.map fun l => "  " ++ l ++ "\n") ++ "  for (i in 0_u64..2_u64) {\n" ++
    String.join (body.map fun l => "    " ++ l ++ "\n") ++ "  }\n  return unit;\n}\n"

private def single (sig row req : String) (body : List String) : String :=
  "fn f(" ++ sig ++ ") -> result: unit " ++ row ++ (if req == "" then "" else " contract {\n  requires " ++ req ++ ";\n}") ++
    " {\n" ++ String.join (body.map fun l => "  " ++ l ++ "\n") ++ "  return unit;\n}\n"

private def store := "fn store(target: &u64, value: u64) -> result: unit writes(target) {\n  set target^ = value;\n  return unit;\n}\n\n"

private def nested (body : List String) := ["if k < w^.len {", "  let run = &w^[k];", "  if j < run^.len {"] ++ body.map ("    " ++ ·) ++ ["  }", "}"]
private def paged (body : List String) := ["if k < w^.pages.len {", "  let run = &w^.pages[k];", "  if j < run^.len {"] ++ body.map ("    " ++ ·) ++ ["  }", "}"]
private def ranged (body : List String) := ["let run = &w^[lo..hi];", "if j < run^.len {"] ++ body.map ("  " ++ ·) ++ ["}"]

#eval probe "take" (single "w: &Slots<u64, 4>" "writes(w.last), writes(w.len)" "0_u64 < w^.len" ["let taken = take_back(window: w);"])
#eval probe "take own requirement" (single "w: &Slots<u64, 4>" "writes(w.last), writes(w.len)" "w^.len > 0_u64" ["let taken = take_back(window: w);"])
#eval probe "need of a measure" ("fn need(w: &Slots<u64, 4>, k: u64) -> result: unit pure contract {\n  requires k < w^.len;\n} {\n  return unit;\n}\n\n" ++
  single "w: &Slots<u64, 4>, k: u64" "pure" "k < w^.len" ["need(w: w, k: k);"])
#eval probe "grouped name" ("fn need(window: &Slots<u64, 4>, index: u64) -> result: unit pure contract {\n  requires index < window^.len;\n} {\n  return unit;\n}\n\n" ++
  single "w: &Slots<u64, 4>, k: u64" "pure" "k < w^.len" ["need(window: w, index: k);"])

#eval probe "segment element" (store ++ loopOf "w: &Segments<u64>, k: u64, j: u64" "reads(w.len), writes(w[k])" "" [] (nested ["store(target: &run^[j], value: i);"]))
#eval probe "segment element row" (store ++ loopOf "w: &Segments<u64>, k: u64, j: u64" "reads(w.len), reads(w[k].len), writes(w[k][j])" "" [] (nested ["store(target: &run^[j], value: i);"]))
#eval probe "segment element row direct" (loopOf "w: &Segments<u64>, k: u64, j: u64" "reads(w.len), reads(w[k].len), writes(w[k][j])" "" [] (nested ["set run^[j] = i;"]))
#eval probe "page element" (store ++ loopOf "w: &Paged<u64>, k: u64, j: u64" "reads(w.len), writes(w.pages[k])" "" [] (paged ["store(target: &run^[j], value: i);"]))
#eval probe "page element row" (store ++ loopOf "w: &Paged<u64>, k: u64, j: u64" "reads(w.len), writes(w.pages[k][j])" "" [] (paged ["store(target: &run^[j], value: i);"]))
#eval probe "page element row direct" (loopOf "w: &Paged<u64>, k: u64, j: u64" "reads(w.len), writes(w.pages[k][j])" "" [] (paged ["set run^[j] = i;"]))
#eval probe "range element row" (store ++ loopOf "w: &Slots<u64, 4>, lo: u64, hi: u64, j: u64" "writes(w[lo..hi][j])" "lo <= hi;\n  requires hi <= w^.len" [] (ranged ["store(target: &run^[j], value: i);"]))
#eval probe "range element row direct" (loopOf "w: &Slots<u64, 4>, lo: u64, hi: u64, j: u64" "writes(w[lo..hi][j])" "lo <= hi;\n  requires hi <= w^.len" [] (ranged ["set run^[j] = i;"]))
#eval probe "range element row before" (loopOf "w: &Slots<u64, 4>, lo: u64, hi: u64, j: u64" "writes(w[lo..hi][j])" "lo <= hi;\n  requires hi <= w^.len" ["let run = &w^[lo..hi];"] ["if j < run^.len {", "  set run^[j] = i;", "}"])
#eval probe "range element through a row" ("fn put(w: &Slots<u64, 4>, lo: u64, hi: u64, j: u64) -> result: unit writes(w[lo..hi][j]) {\n  return unit;\n}\n\n" ++ loopOf "w: &Slots<u64, 4>, lo: u64, hi: u64, j: u64" "writes(w[lo..hi][j])" "" [] ["put(w: w, lo: lo, hi: hi, j: j);"])
#eval probe "segment element through a row" ("fn put(w: &Segments<u64>, k: u64, j: u64) -> result: unit writes(w[k][j]) {\n  return unit;\n}\n\n" ++ loopOf "w: &Segments<u64>, k: u64, j: u64" "writes(w[k][j])" "" [] ["put(w: w, k: k, j: j);"])
#eval probe "page element through a row" ("fn put(w: &Paged<u64>, k: u64, j: u64) -> result: unit reads(w.len), writes(w.pages[k][j]) {\n  return unit;\n}\n\n" ++ loopOf "w: &Paged<u64>, k: u64, j: u64" "reads(w.len), writes(w.pages[k][j])" "" [] ["put(w: w, k: k, j: j);"])

private def recs := "struct Leaf {\n  left: u64;\n  right: u64;\n}\n\nstruct Inner {\n  pair: Leaf;\n}\n\nstruct Shelf {\n  pair: Leaf;\n  inner: Inner;\n  mark: u64;\n}\n\n"

#eval probe "cursor one shape" (recs ++ loopOf "w: &Slots<Leaf, 4>, k: u64, j: u64" "writes(w)" "k < w^.len;\n  requires j < w^.len" ["let cursor = &w^[k];"] ["store(target: &cursor^.left, value: i);", "set cursor = &w^[j];"] ++ store)
#eval probe "cursor call" (store ++ recs ++ loopOf "w: &Shelf" "writes(w)" "" ["let cursor = &w^.pair;"] ["store(target: &cursor^.left, value: i);", "set cursor = &w^.inner.pair;"])
private def top := recs ++ "struct Top {\n  shelf: Shelf;\n  mark: u64;\n}\n\n"
#eval probe "cursor call below" (store ++ top ++ loopOf "w: &Top" "writes(w.shelf)" "" ["let cursor = &w^.shelf.pair;"] ["store(target: &cursor^.left, value: i);", "set cursor = &w^.shelf.inner.pair;"])
#eval probe "cursor call below, two holders" (store ++ top ++ loopOf "w: &Top, k: u64" "writes(w.shelf)" "" ["let cursor = &w^.shelf.pair;", "if k == 0_u64 {", "  set cursor = &w^.shelf.inner.pair;", "}"] ["store(target: &cursor^.left, value: i);"])
#eval probe "cursor direct one path" (recs ++ loopOf "w: &Slots<Leaf, 4>, k: u64, j: u64" "writes(w)" "k < w^.len;\n  requires j < w^.len" ["let cursor = &w^[k];"] ["set cursor^.left = i;", "set cursor = &w^[j];"])
#eval probe "record element" ("struct Rec {\n  value: u8;\n}\n\n" ++ single "w: &Array<Rec, 4>, k: u64" "writes(w[k])" "k < w^.len" ["set w^[k] = Rec(value: 9_u8);"])
#eval probe "constant length" (single "w: &Array<u64, 4>, k: u64" "writes(w[k])" "k < 4_u64" ["set w^[k] = 9_u64;"])
#eval probe "constant length local" (single "k: u64" "pure" "k < 4_u64" ["let w = array_filled::<u64, 4>(value: 0_u64);", "set w[k] = 9_u64;"])

end Kernel.ReadProgram.Fixtures.ProbeHeaders
