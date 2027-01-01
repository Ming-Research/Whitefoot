import Whitefoot.Walk
import Whitefoot.ValidityDigest
import Whitefoot.FrameHistory
import Whitefoot.SiteLaunches
import Whitefoot.StateTypesProof
import Fixtures.CallForms
import Fixtures.ReadPrograms
import Whitefoot.Prelude.LinkedSites
import Whitefoot.Prelude.CallOrigin

/-! # Overlap of calls with linked declarations [PAR-1] -/

namespace SuppliedSites

open Kernel Kernel.Prelude

/-- Compare the full linked rows with the two declarations in appendix A.
The reader must retain the read even though it changes no version. -/
def projections : Option Bool := do
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let put ← specializationOf "place_back" [slots, byte]
  let read ← specializationOf "shared_share" [byte]
  let p ← linkedDecl put.fn put.contract (some put.fn.name)
  let r ← linkedDecl read.fn read.contract (some read.fn.name)
  let len : RowRegion := { path := [], selection := .measure "len" }
  let next : RowRegion := { path := [], selection := .window "next" }
  let matchesRows := fun (x y : LinkedDecl) =>
    x.effects == [(true, "window", len), (true, "window", next)] &&
    y.effects == [(false, "shared", { path := [] })]
  return matchesRows p r && !matchesRows p { r with effects := [] } &&
    !matchesRows { p with effects := p.effects.take 1 } r &&
    !matchesRows { p with effects := [(true, "window", len), (true, "window", len)] } r

#guard projections == some true

/-- Exchange is determined by the declaration before renaming. Each
constructor has its own concrete value type in the entry context. -/
private def constructorContexts : Option Bool := do
  let byte := Ty.int 8 false
  let apps : List Prelude.Application := [
    { id := "shared_new", name := "swap", types := [byte] },
    { id := "swap", name := "shared_new", types := [Ty.u64] },
    { id := "small", name := "shared_new", types := [byte] }]
  let c ← LinkedSites.ofSource (Inventory.of []) {} (CallForms.params [])
    { aliases := [], fns := [] } apps []
  let read := siteStateParams c.sites.base.source c.sites.base.params
  let exchange ← read.declared "shared_new"
  let large ← read.declared "swap"
  let small ← read.declared "small"
  let some selected := (c.definitions[1]?).bind (·.selected) | none
  let original ← selected.declared (siteStateSetting c.sites.base.source) some
  let erased := { original.ctx with supplied := false }
  -- Reading the setting's type as `MT` gives the lists their equality.
  let originalParams : List (String × MT) := original.ctx.params
  let erasedParams : List (String × MT) := erased.params
  let largeParams : List (String × MT) := large.ctx.params
  let smallParams : List (String × MT) := small.ctx.params
  let originalResults : List (String × MT) := original.ctx.results
  let largeResults : List (String × MT) := large.ctx.results
  return exchange.ctx.exchange && !large.ctx.exchange && !small.ctx.exchange &&
    original.ctx.supplied && large.ctx.supplied && small.ctx.supplied &&
    originalParams == largeParams && originalResults == largeResults &&
    erasedParams == largeParams && erased.supplied != large.ctx.supplied &&
    largeParams == [("value", MT.owned Ty.u64)] &&
    smallParams == [("value", MT.owned byte)] &&
    smallParams != largeParams

#guard constructorContexts == some true

private def windowWrites (ctx : MemberCtx) (root : SRoot) (shape : String) : Bool :=
  (ctx.accesses.filter (·.use.writes)).map (fun a => a.place.map (·.place)) ==
    [some ⟨root, [.measure Layout.len]⟩, some ⟨root, [.part shape .next]⟩]

/-- Keep a failed link distinct from a denied permission. -/
def together (lines : List String) (picks : List CallForms.Pick) (fn : String) (i : Nat)
    (same : Bool := false) : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf lines) picks
  let f ← l.src.fn? fn
  guard (stmtAt f.body [i + 1]).isSome
  let ctx := fun n => MemberCtx.of l.prm l.src f [] (.statement [i] [n])
  let left := ctx i
  let right := ctx (i + 1)
  if fn == "put" then
    guard (windowWrites left (.refParam "a") "Slots" && windowWrites right (.refParam "b") "Slots")
    let [_, a, _] := left.accesses.map (·.place) | none
    let [_, b, _] := right.accesses.map (·.place) | none
    let p ← a
    let q ← b
    guard (rowSeparates l.src p q && p.widened.place.steps == [.part "Slots" .free] &&
      !rowSeparates l.src p { q with place := ⟨.refParam "unlisted", []⟩ })
  if fn == "main" then
    let other := if same then binderName "a" [0] else binderName "b" [1]
    guard (windowWrites left (.binding (binderName "a" [0])) "Slots" &&
      windowWrites right (.binding other) "Slots")
    let p ← left.accesses.head?.bind (·.place)
    let q ← right.accesses.head?.bind (·.place)
    guard ((siteSeparate (memberReads l.prm l.src) none p q == .proved) != same)
  if fn == "sample" then
    let clocks := fun (c : MemberCtx) => c.accesses.filterMap fun a => do
      let p ← a.place
      guard (a.use.writes && p.place == ⟨.refParam "c", []⟩)
      return p
    let [p] := clocks left | none
    if same then
      let [q] := clocks right | none
      guard (siteSeparate (memberReads l.prm l.src) none p q == .unproved)
    else guard (clocks right).isEmpty
  guard (left.proved && right.proved)
  return (sitesOf l.prm l.src).any fun s =>
    s.fn == fn && s.form == .run && s.positions.contains [i] && s.positions.contains [i + 1]

/-- Either window can take both values in order. Only distinct windows
separate the two writes of length and next slot. -/
def appendPair (other : String) : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let make : CallForms.Pick := ("slots_new", [byte], [.lit 2])
  let put : CallForms.Pick := ("place_back", [slots, byte], [])
  together (CallForms.mainOf [
    "  let a = slots_new::<u8, 2>();",
    "  let b = slots_new::<u8, 2>();",
    "  place_back(window: &a, value: 7_u8);",
    s!"  place_back(window: &{other}, value: 8_u8);",
    CallForms.exits "0_u8"]) [make, make, put, put] "main" 2 (other == "a")

/-- A clock reading writes the clock. Another reading of the same clock
must follow it, but an independent binding need not. -/
def clockPair (rhs : String) : Option Bool :=
  together (["fn sample(c: &std::time::Clock) -> result: unit writes(c) {",
    "  let a = std::time::now(clock: c);", s!"  let b = {rhs};",
    "  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]) [] "sample" 0 (rhs != "0_u8")

private def helper (lines : List String) : List String :=
  lines ++ ["  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]

def parameterPair : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let put : CallForms.Pick := ("place_back", [slots, byte], [])
  together (helper [
    "fn put(a: &Slots<u8, 2>, b: &Slots<u8, 2>) -> result: unit writes(a), writes(b) contract {",
    "  requires a^.len < a^.cap;", "  requires b^.len < b^.cap;", "} {",
    "  place_back(window: a, value: 7_u8);",
    "  place_back(window: b, value: 8_u8);"]) [put, put] "put" 0

def ringOf (cap : Nat) : String × List CallForms.Pick :=
  let byte := Ty.int 8 false
  let ring := Ty.prelude "Ring" [byte] [.lit cap]
  (FirstCaseCorners.textOf (CallForms.mainOf [
    s!"  let r = ring_new::<u8, {cap}>();",
    "  place_front(window: &r, value: 1_u8);",
    "  place_back(window: &r, value: 2_u8);",
    "  let b = 0_u8;", CallForms.exits "0_u8"]),
    [("ring_new", [byte], [.lit cap]), ("place_front", [ring, byte], []),
     ("place_back", [ring, byte], [])])

def ringProgram := ringOf 2

def ringPair : Option Bool := do
  let l ← CallForms.link ringProgram.1 ringProgram.2
  let f ← l.src.fn? "main"
  guard (stmtAt f.body [3]).isSome
  guard (windowWrites (MemberCtx.of l.prm l.src f [] (.statement [2] [2]))
    (.binding (binderName "r" [0])) "Ring")
  return (sitesOf l.prm l.src).any fun s =>
    s.fn == f.name && s.form == .run && s.positions.contains [2] && s.positions.contains [3]

/-- A read of the reference binding itself cannot stand in for the
declared read of its target. -/
private def targetAccess (ctx : MemberCtx) (name : String) (use : Use) : Option SitePlace := do
  let [p] := ctx.view.accesses.filterMap (fun a => do
    let p ← a.place
    guard (a.use == use && p.place == ⟨.refParam name, []⟩)
    return p) | none
  return p

private def clockReadWrite (same : Bool) : Option Bool := do
  let header := if same then "fn sample(c: &std::time::Clock) -> result: unit writes(c) {"
    else "fn sample(c: &std::time::Clock, d: &std::time::Clock) -> result: unit reads(c), writes(d) {"
  let other := if same then "c" else "d"
  let l ← CallForms.link (FirstCaseCorners.textOf (helper [header,
    "  let a = std::time::clock_share(clock: c);", s!"  let b = std::time::now(clock: {other});"]))
  let f ← l.src.fn? "sample"
  let left := MemberCtx.of l.prm l.src f [] (.statement [0] [0])
  let right := MemberCtx.of l.prm l.src f [] (.statement [0] [1])
  let p ← targetAccess left "c" .read
  let q ← targetAccess right other .write
  guard (left.proved && right.proved && !left.view.mayWait && !right.view.mayWait)
  let apart := siteSeparate (memberReads l.prm l.src) none p q
  guard (apart == (if same then .unproved else .proved))
  return (sitesOf l.prm l.src).any fun site =>
    site.fn == f.name && site.form == .run && site.positions.contains [0] && site.positions.contains [1]

#guard clockReadWrite true == some false
#guard clockReadWrite false == some true

def waiting : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf (helper [
    "fn pause(d: std::time::Instant, c: &std::time::CancelWatch) -> result: unit reads(c) waits {",
    "  let t = std::time::sleep_until(deadline: d, cancel: c);", "  let x = 0_u8;"]))
  let f ← l.src.fn? "pause"
  let ctx := MemberCtx.of l.prm l.src f [] (.statement [0] [0])
  let [(_, call)] := ctx.nodes.filter fun n => n.2.prod == "call" | none
  let target ← instanceAt l.prm f.name call
  let _ ← targetAccess ctx "c" .read
  let left := ctx.view.accesses
  let right := (MemberCtx.of l.prm l.src f [] (.statement [0] [1])).view.accesses
  guard ((left ++ right).all (·.place.isSome))
  let sep := siteSeparate (memberReads l.prm l.src) none
  guard (left.all fun a => right.all fun b => pairOk sep (fun _ => none) a b)
  return target.waits && ctx.view.mayWait && !(sitesOf l.prm l.src).any (·.fn == f.name)

/-- Whether each iteration reads a different clock or all read clock zero.
An empty certificate asks for the same separation as an obligation. -/
def clockLoop (index : String) (cert : Bool) : Option CallForms.Linked :=
  let header := if cert then
    ["  for (", "    i in 0_u64..2_u64,", "    apart(p, q) {", "    }", "  ) {"]
    else ["  for (i in 0_u64..2_u64) {"]
  CallForms.link (FirstCaseCorners.textOf (helper
    (["fn sample(c: &Array<std::time::Clock, 2>) -> result: unit writes(c) {"] ++ header ++
      [s!"    let t = std::time::now(clock: &c^[{index}]);", "  }"])))

def loopSiteOf (index : String) : Option Bool := do
  let l ← clockLoop index false
  let f ← l.src.fn? "sample"
  guard (stmtAt f.body [0]).isSome
  return (sitesOf l.prm l.src).any fun s => s.fn == f.name && s.form == .loop && s.first == [0]

def certificateOf (index : String) : Option CertificateVerdict := do
  let l ← clockLoop index true
  let [loop] := certifiedOf l.src | none
  let missing := { l.src with linked := [] }
  guard (loop.verdict l.prm missing == .unread)
  let verdict := loop.verdict l.prm l.src
  guard (verdict == loop.verdictTable l.prm l.src)
  return verdict

#eval show IO Unit from do
  let cases := [("same window", appendPair "a", false),
    ("same clock", clockPair "std::time::now(clock: c)", false),
    ("distinct windows", appendPair "b", true),
    ("clock and literal", clockPair "0_u8", true),
    ("window parameters", parameterPair, true),
    ("wrapped append", ringPair, true),
    ("waiting host", waiting, true),
    ("distinct clocks", loopSiteOf "i", true),
    ("one clock", loopSiteOf "0_u64", false)]
  let errors := cases.filterMap fun (label, actual, expected) =>
    match actual with
    | none => some (label ++ ": missing linked pair")
    | some got => if got == expected then none else some s!"{label}: expected {expected}, got {got}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors))

#eval show IO Unit from do
  let independent := certificateOf "i"
  let conflict := certificateOf "0_u64"
  unless independent == some .holds && (match conflict with
    | some (.rejected r) => r.rule == "PAR-3" && r.payload.startsWith "the accesses 1 and 1 "
    | _ => false) do
    throw (IO.userError s!"expected holds and PAR-3, got {repr independent} and {repr conflict}")

/-- Check the selected address separately from the value eventually stored. -/
private def beforeAppend (st : Store) (r : Place) : Bool :=
  let selects := fun shape slot =>
    match selStep siteCells (fun _ => 0) st (.one r) (.part shape .next) with
    | some (.elems _ [p]) => p == r.below (Layout.slotPath slot)
    | _ => false
  descriptor st r == some (1, 1, 2) && selects "Ring" 0 && selects "Slots" 1 &&
    st.get? (r.below (Layout.slotPath 1)) == some (.owned (CallForms.codeV 1))

private def afterAppend (st : Store) (r : Place) : Bool :=
  descriptor st r == some (2, 1, 2) &&
    st.get? (r.below (Layout.slotPath 0)) == some (.owned (CallForms.codeV 2)) &&
    st.get? (r.below (Layout.slotPath 1)) == some (.owned (CallForms.codeV 1))

private def observe {C P : Type} [Code C P] (c : C) (env : Env) (takeSite : Bool) :
    Nat → Bool → Bool → Machine P → Bool
  | 0, _, _, _ => false
  | n + 1, before, after, m =>
    let r := Place.binding ([], 0) (binderName "r" [0])
    let seen := before || beforeAppend m.store r
    let done := after || (before && afterAppend m.store r)
    match (nextMachines c env m).head? with
    | some next => observe c env takeSite n seen done next
    | none => done && m.ended == some [.owned (Fixture.statusV 0)] &&
        m.members.any (fun (_, k) => k.taken == takeSite) &&
        CallForms.hostCalls m.trace.toList == [("std::process::exit_status", [CallForms.codeV 0])]

def execution (takeSite : Bool) : Option Bool := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => takeSite }
  let l ← CallForms.link ringProgram.1 ringProgram.2 [] env
  let c := l.code.withSites l.src l.prm
  return observe c env takeSite 200 false false (Machine.start c)

#guard execution false == some true
#guard execution true == some true

/-- Both tokens resolve to one definition. The formal binding is supplied
here so this comparison tests the rows independently of module selection. -/
private def deliveryCode : Except String LinkedSites := do
  let some src := FirstCaseCorners.sourceOf (FirstCaseCorners.textOf [
    "fn choose(w: &Slots<u8, 2>, b: Bool, first: &u8) -> result: u8 writes(w) {",
    "  let x = if b {", "    give take_back(window: w);", "  } else {",
    "    give pop(window: w);", "  }", "  return x;", "}"]) | throw "cannot parse choose"
  let byte := Ty.int 8 false
  let types := [Ty.prelude "Slots" [byte] [.lit 2], byte]
  let resolve := fun (source : Source) (path : List String) =>
    if path == ["pop"] || path == ["take_back"] then Callee.external "take_back"
    else CallForms.callee source path
  let prm := { CallForms.params [] with callee := resolve }
  let some [(("choose", directToken), _), (("choose", formalToken), _)] := CallForms.namedCalls src false
    [("take_back", types, [])] prm [0, 0] | throw "expected both take_back tokens"
  unless directToken < formalToken do throw "wrong token order"
  let some c := LinkedSites.ofSource (Inventory.of []) {} prm src
    [{ id := "chosen", name := "take_back", types }]
    [(("choose", directToken), .supplied 0), (("choose", formalToken), .supplied 0)] | throw "cannot specialize take_back"
  let formal := fun caller token =>
    if caller == "choose" && token == formalToken then some "pop" else none
  for (branch, token) in [(0, directToken), (1, formalToken)] do
    let saved := { FirstCaseCorners.sp "choose" [0, branch, 0] with phase := 1 }
    unless c.sites.returnTokens saved == [token] do throw "wrong token at branch return"
  return { c with indirect := c.sites.indirectAt formal }

/-- Check the call, its receiver and the common successor separately
from the caller identity recovered at the supplied entry. -/
private def delivery (c : LinkedSites) (direct two : Bool) : Except String (Bool × Bool × Bool) := do
  let w := Place.binding ([], 0) "data"
  let one := Owned.int 8 false 1
  let second := Owned.int 8 false 2
  let word := fun (n : Nat) => Owned.int 64 false (Int.ofNat n)
  let slots := Owned.agg false 0 (Parts.ofList [some one, if two then some second else none])
  let value := Owned.agg false 0 (Parts.ofList
    ([word (if two then 2 else 1), word 2, word 0, slots].map some))
  let input : EntryStart := { caller := [("data", value)], args := [
    ("w", .ref w), ("b", .owned (.bool direct)), ("first", .ref (w.below (Layout.slotPath 0)))] }
  let first := Root.binding input.act "first"
  let point := FirstCaseCorners.sp "choose" [0, if direct then 0 else 1, 0]
  let start := Machine.startAt point [] input
  unless refValid start.trace first do throw "invalid reference before delivery"
  let some entered := stepBy c {} start [] | throw "delivery did not enter the call"
  let some st := entered.strand? [] | throw "missing caller strand"
  let [callee, caller] := st.frames | throw "expected two frames"
  unless callee.point == suppliedPt 0 && caller.act == input.act do throw "wrong entry or caller"
  let some (.takeBack, ["window"], bit) := Code.windowEntry c callee.point caller.point
    | throw "wrong operation or operand"
  let successor := FirstCaseCorners.sp "choose" [1]
  let localPoint := { point with phase := 1 }
  let .finish (.goto next) := Code.rowAt c localPoint input.act | throw "local continuation is not a jump"
  unless next == successor do throw "wrong successor"
  let some after := (FirstCaseCorners.picked c {} 12 entered).find? (fun m =>
    (m.strand? []).any fun strand => strand.frames.head?.any (·.point == successor))
    | throw "did not reach return"
  let [event] := after.trace.toList.filterMap (fun e => match e.kind with
    | .window b => some b
    | _ => none) | throw "expected one window event"
  let result := Place.binding input.act (binderName "x" [0])
  unless after.store.get? result == some (.owned (if two then second else one)) do
    throw "wrong result binding"
  unless event.operation == some .takeBack && event.operands == [w] && event.direct == bit do
    throw "window event disagrees with entry"
  unless (ValidityDigest.ofTrace after.trace).valid first == refValid after.trace first do
    throw "digest disagrees with trace"
  return (caller.point == localPoint, bit, refValid after.trace first)

#eval show IO Unit from do
  let c ← IO.ofExcept deliveryCode
  let mut errors := []
  for direct in [true, false] do
    for two in [true, false] do
      let got ← IO.ofExcept (delivery c direct two)
      let want := (true, direct, two && !direct)
      unless got == want do
        errors := s!"direct={direct}, two={two}: (local return, direct, valid) {repr got}, expected {repr want}" :: errors
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors.reverse))

private def sourceProgram (program : String × List CallForms.Pick) (env : Env) : Option LinkedSites := do
  let src := readSource (← withCancellation (← FirstCaseCorners.treeOf program.1))
  let calls ← CallForms.namedCalls src false program.2
  let apps : List Prelude.Application := program.2.zipIdx.map fun ((name, types, consts), i) =>
    { id := s!"{name}#{i}", name, types, consts }
  LinkedSites.ofSource (Inventory.of []) env.inputs (CallForms.params []) src apps calls

/-- Run the same member and ordinary schedules without converting
points to CallPoint. The append has to reach the caller's wrapped slot. -/
private def sourceExecution (takeSite : Bool) : Option Bool := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => takeSite }
  let c ← sourceProgram ringProgram env
  return observe c env takeSite 200 false false (Machine.start c)

#guard sourceExecution false == some true
#guard sourceExecution true == some true

/-- Follow the scheduled lifetime step itself. No other strand can
supply the result, even when the close runs on a child. -/
private def watchClose (c : LinkedSites) (env : Env) (started : Bool) :
    Nat → Option (Owned × FrameSlot × Nat × Bool) → List (Machine SourcePt) → Machine SourcePt → Option Owned
  | 0, _, _, _ => none
  | n + 1, seen, prior, m => do
    match m.strands.find? (fun st => match st.pending with
      | .endOfLife _ (some _) :: _ => true
      | _ => false) with
    | some st =>
      guard (seen.isNone && (!st.id.isEmpty) == started)
      let .endOfLife o (some dest) :: _ := st.pending | none
      let f ← st.frames.head?
      guard (suppliedPoint? f.point == some (1, false))
      let ob ← m.obj? o
      guard (ob.live && ob.handles == 0 && ob.kind == .shared &&
        m.strands.all fun y => !y.holding.contains o)
      let root : Place := ⟨.state o, []⟩
      let some (.owned v) := m.store.get? root | none
      let next ← stepAt c env m (.strand st.id)
      guard ((next.store.get? root).isNone &&
        next.store.get? dest == some (.owned (.agg false 1 (.full v .nil))))
      let slot : FrameSlot := ⟨st.id, st.frames.tail.length, f.act⟩
      let birth ← slot.born? (m :: prior)
      let entered ← prior.reverse[birth]?
      let first ← slot.frame? entered
      guard (first.act == f.act && suppliedPoint? first.point == some (1, true) &&
        slot.born? (next :: m :: prior) == some birth)
      watchClose c env started n (some (v, slot, birth, false)) (m :: prior) next
    | none =>
      match (nextMachines c env m).head? with
      | some next =>
        match seen with
        | some (v, slot, birth, false) =>
          guard (slot.born? (m :: prior) == some birth)
          if slot.live next then
            watchClose c env started n seen (m :: prior) next
          else
            let owner ← m.strand? slot.strand
            let top ← owner.frames.head?
            guard (owner.pending.isEmpty && top.act == slot.act &&
              suppliedPoint? top.point == some (1, false) &&
              owner.frames.tail.isEmpty == started &&
              (slot.born? (next :: m :: prior)).isNone)
            watchClose c env started n (some (v, slot, birth, true)) (m :: prior) next
        | _ => watchClose c env started n seen (m :: prior) next
      | none =>
        let some (v, slot, birth, true) := seen | none
        guard (slot.born? (m :: prior) != some birth)
        guard (m.ended == some [.owned (Fixture.statusV 5)] &&
          CallForms.hostCalls m.trace.toList == [("std::process::exit_status", [v])])
        return v

private def closeExecution (started : Bool) : Option Owned := do
  let env := CallForms.answering [(([], 0), Fixture.statusV 5)]
  let text := if started then CallForms.startedClose else CallForms.startedClose.replace "spawn " ""
  let c ← sourceProgram (text, CallForms.closePicks) env
  watchClose c env started 200 none [] (Machine.start c)

#guard [false, true].all fun started =>
  let result := closeExecution started
  result == some (CallForms.codeV 5) && result != some (CallForms.codeV 6)

/-- Synthetic histories exercise the slot lookup alone. A suspended
caller survives a push. Replacement and retirement both break the
interval even if the old frame is subsequently installed verbatim. -/
private def repeatedNumber : Bool :=
  let f : Frame Nat := { point := 1, act := ([], 1), origin := [] }
  let g := { f with act := ([], 2) }
  let atStack := fun fs => ({ record := false, strands := [{ id := [], frames := fs }] } : Machine Nat)
  let slot : FrameSlot := ⟨[], 0, f.act⟩
  let first := atStack [f]
  slot.born? [first] == some 0 &&
    slot.born? [first, atStack [g, f], first] == some 0 &&
    slot.born? [first, atStack [], first] == some 2 &&
    slot.born? [first, atStack [g], first] == some 2 &&
    slot.born? [atStack [], first] == none

#guard repeatedNumber

/-- Inspect the parent immediately before it launches the append. With no
offsets or current targets the valuation and header lookup are unused. -/
private def appendLaunch (code : LinkedCode SourcePt) (sites : SiteCode) (env : Env) :
    Nat → Machine (CallPoint SourcePt) → Option Bool
  | 0, _ => none
  | n + 1, m => do
    let next ← (nextMachines code env m).head?
    if next.members.length <= m.members.length then
      appendLaunch code sites env n next
    else
      let parent := LinkedPoints.machineOf m
      let frame ← (parent.strand? []).bind (·.frames.head?)
      let site ← sites.siteAt frame.point
      guard (site.fn == "main" && site.form == .run && site.positions == [[2], [3]])
      let member := (sites.launchView frame.point).member 0
      let [_, some p] := (member.accesses.filter (·.use.writes)).map (·.place) | none
      let name := binderName "r" [0]
      guard (p.place == ⟨.binding name, [.part "Ring" .next]⟩ && p.current.isNone && p.offsets.isEmpty)
      let st := launchStore parent frame
      let r := Place.binding frame.act name
      let slot := fun i => r.below (Layout.slotPath i)
      guard (descriptor st r == some (1, 2, 3) && st.get? (slot 2) == some (.owned (CallForms.codeV 1)))
      let select := fun (loc : Loc String) =>
        (loc.select siteCells (fun _ => 0) st frame.act (fun _ => none)).map Sel.reach
      let exactSlots ← select p.loc
      let reachable ← select p.loc.duringCall
      return exactSlots == [slot 0] && reachable == [slot 0, slot 1] && !reachable.contains (slot 2)

private def ringLaunch : Option Bool := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => true }
  let program := ringOf 3
  let l ← CallForms.link program.1 program.2 [] env
  let c := l.code.withSites l.src l.prm
  appendLaunch c (siteCodeOf { source := l.src, params := l.prm }) env 200 (Machine.start c)

#guard ringLaunch == some true

/-- The host records the call under the member origin in both orders.
The exit status is obtained by the parent after the member returns. -/
def hostExecution (takeSite : Bool) : Option Bool := do
  let instant := Owned.agg false 0 (.full (.int 64 false 5) .nil)
  let clock := Owned.agg false 0 .nil
  let env := { CallForms.answering [(([0], 0), instant), (([], 0), Fixture.statusV 0)] [.owned clock] with
               overlap := fun _ _ => takeSite }
  let l ← CallForms.link (FirstCaseCorners.textOf [
    "fn main(c: std::time::Clock) -> status: std::process::ExitStatus pure {",
    "  let a = std::time::now(clock: &c);", "  let b = 0_u8;", CallForms.exits "b", "}"]) [] [] env
  let c := { l with code := l.code.withSites l.src l.prm }
  let .ended h m := Kernel.run (c.withInputs clock) env 200 | return false
  let trace := m.trace.toList
  return h == [.owned (Fixture.statusV 0)] && m.members.any (fun (_, k) => k.taken == takeSite) &&
    CallForms.hostCalls trace == [("std::time::now", []), ("std::process::exit_status", [CallForms.codeV 0])] &&
    trace.any fun e => match e.kind with
      | .hostNow "std::time::now" [] 0 v ws _ => e.origin == [0] && v == .owned instant && ws == [.owned clock]
      | _ => false

#guard hostExecution false == some true
#guard hostExecution true == some true

/-- An append establishes the nonempty precondition only in the sequential
state. Entering the take at the append's entry loses exactly that fact. -/
def needsAppend : Option Bool := do
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let l ← CallForms.link (FirstCaseCorners.textOf (CallForms.mainOf [
    "  let w = slots_new::<u8, 2>();", "  place_back(window: &w, value: 7_u8);",
    "  let x = take_back(window: &w);", CallForms.exits "x"]))
    [("slots_new", [byte], [.lit 2]), ("place_back", [slots, byte], []), ("take_back", [slots, byte], [])]
  let f ← l.src.fn? "main"
  let debts := fun start =>
    let m := SoloMember.statement [start] [2]
    m.unproved l.prm l.src f (soloCode l.prm l.src f [m])
  let [why] := debts 1 | return false
  return (debts 2).isEmpty && why.startsWith "a requirement of take_back" &&
    !(sitesOf l.prm l.src).any fun s => s.positions.contains [1] && s.positions.contains [2]

#eval show IO Unit from do
  unless needsAppend == some true do throw (IO.userError "take_back must require the preceding append")

/-- Within one member the append's guarantee is available at the take.
The caller gives capacity alone, so the window may start empty. -/
def withinMember : Option Bool := do
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let l ← CallForms.link (FirstCaseCorners.textOf (helper [
    "fn edit(w: &Slots<u8, 2>, flag: Bool) -> result: unit writes(w) contract {",
    "  requires w^.len < w^.cap;", "} {", "  if flag {",
    "    place_back(window: w, value: 7_u8);", "    let x = take_back(window: w);",
    "  }", "  let y = 0_u8;"]))
    [("place_back", [slots, byte], []), ("take_back", [slots, byte], [])]
  let f ← l.src.fn? "edit"
  let m := SoloMember.statement [0] [0]
  let c := soloCode l.prm l.src f [m]
  let names := c.owedCalls.map fun (_, _, call) => call.callee
  return names.contains "place_back#0" && names.contains "take_back#1" &&
    (m.unproved l.prm l.src f c).isEmpty

#guard withinMember == some true

private def refused (lines : List String) (picks : List CallForms.Pick) (word : Bool) : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf (helper (lines ++ ["  let x = 0_u8;"]))) picks
  let f ← l.src.fn? "check"
  let c := MemberCtx.of l.prm l.src f [] (.statement [0] [0])
  let j := siteJudges l.prm l.src [] []
  return c.accesses.all (·.place.isSome) && !c.waits &&
    (if word then j.reachesWord c.boundaries else j.writesHandle c.view) &&
    !(sitesOf l.prm l.src).any (·.fn == f.name)

#guard refused ["fn check() -> result: unit pure {", "  let d = decision_cell_new();"]
    [("decision_cell_new", [], [])] true == some true

#guard refused [
    "fn check(w: &Slots<Shared<u8>, 2>, v: Shared<u8>) -> result: unit writes(w) contract {",
    "  requires w^.len < w^.cap;", "} {", "  place_back(window: w, value: move v);"]
    [("place_back", [Ty.prelude "Slots" [Ty.prelude "Shared" [.int 8 false]] [.lit 2],
      Ty.prelude "Shared" [.int 8 false]], [])] false == some true

open Kernel.Modules.Fixtures.Forms in
/-- The record reader supplies the actual signature and effect row.
Exercise the same selection with no declaration and with no target. -/
def clockRecord : Option Bool := do
  let std := Modules.Reader.stdDir
  let iface := libFile "time" "module.wfm"
  let text := FirstCaseCorners.textOf (helper [
    "fn sample(c: &std::time::Clock) -> result: unit writes(c) {",
    "  let a = std::time::now(clock: c);", "  let b = 0_u8;"])
  let files := [(mainFile, text), ((std, "modules.wfg"), "pkg::time: [];\n"),
    (iface, "public opaque nocopy struct Clock {\n}\n\npublic opaque struct Instant {\n  ticks: u64;\n}\n\n" ++
      "public fn now(clock: &Clock) -> result: Instant writes(clock) doc \"Reads the clock.\";\n")]
  let p := ReadRecords.readProgram (inputOf (.bundle [mainFile]) [[], std, std ++ ["time"]] files)
  let app ← hostDeclaration { ownStorageOnHeap := fun _ => false, partStep := fun _ => [] }
    { opNames := [] } p ⟨std, ["time"]⟩ "now"
  let l ← CallForms.link text
  let calls ← CallForms.namedCalls l.src false []
  let calls := calls.map fun (key, name) => (key, match name with
    | .host fn ends => if fn.name == app.fn.name then CallName.hostInstance app ends else name
    | other => other)
  let src := l.code.withDeclarations l.src calls
  let prm := linkedParams l.prm (L3.actualCells (Inventory.of []) L3.segmentsLengths) [] [] calls
  let d ← src.linked.lookup "std::time::now"
  let f ← src.fn? "sample"
  let permits := fun params source => (sitesOf params source).any (·.fn == f.name)
  let missing := { src with linked := src.linked.filter (·.1 != app.fn.name) }
  let bad := { src with linked := [(app.fn.name, { d with effects := [] })] }
  return d.params == [("clock", .ref, Ty.named (.host "std::time::Clock") [] [] [])] &&
    d.results == [.named (.host "std::time::Instant") [] [] []] && !d.waits &&
    d.effects == [(true, "clock", { path := [] })] && permits prm src &&
    !permits prm missing && !permits { prm with target := fun _ _ => none } src && !permits prm bad

#guard clockRecord == some true

open Kernel.Modules.Fixtures.Forms in
private def interfaceOf (modName body : String) : Modules.Program × Tree :=
  let std := Modules.Reader.stdDir
  let iface := libFile modName "module.wfm"
  let files := [(mainFile, FirstCaseCorners.textOf (CallForms.mainOf [CallForms.exits "0_u8"])),
    ((std, "modules.wfg"), "pkg::" ++ modName ++ ": [];\n"), (iface, body)]
  let input := inputOf (.bundle [mainFile]) [[], std, std ++ [modName]] files
  (ReadRecords.readProgram input, ((ReadRecords.treesOf input .source).lookup iface).getD (.node "program" []))

private def hostParams : Modules.Params where
  ownStorageOnHeap _ := false
  partStep _ := []

private def copyInterface := interfaceOf "text"
  ("public opaque nocopy struct HostString {\n}\n\npublic enum CopyError {\n  CopyTooSmall(public required: u64);\n}\n\n" ++
   "public fn host_copy_bytes(value: &HostString, destination: &[u8], start: u64, end: u64) -> result: Result<u64, CopyError> reads(value), writes(destination) contract {\n" ++
   "  requires start <= end;\n  requires end <= destination^.len;\n" ++
   "  ensures when Ok(value: next): start <= next;\n  ensures when Ok(value: next): next <= end;\n" ++
   "} doc \"Copies bytes.\";\n")

private def reserveInterface := interfaceOf "process"
  ("public opaque nocopy struct MemoryMeter {\n}\n\n" ++
   "public fn release_map_reserve<V: drop>(map: &ConcurrentHashMap<V>, meter: &MemoryMeter) -> freed: u64 reads(map), writes(meter) doc \"Releases reserve.\";\n")

#guard (copyInterface.1.view (Modules.Reader.stdDir ++ ["text"], "module.wfm")).decls.any
  (fun d => d.name == "host_copy_bytes" && d.header.clauses.length == 4)
#guard (hostDeclaration hostParams { opNames := [] } copyInterface.1
  ⟨Modules.Reader.stdDir, ["text"]⟩ "host_copy_bytes").isNone

private def linkedHosts (apps : List HostInstance) : Option (Source × RowParams) := do
  let l ← CallForms.link (FirstCaseCorners.textOf (CallForms.mainOf [CallForms.exits "0_u8"]))
  let calls := apps.zipIdx.map fun (app, i) => (("main", i), CallName.hostInstance app)
  return (l.code.withDeclarations l.src calls,
    linkedParams l.prm (L3.actualCells (Inventory.of []) L3.segmentsLengths) [] [] calls)

private def copyContract : Option Bool := do
  let read := fun tree => hostDeclaration hostParams { opNames := [] } copyInterface.1
    ⟨Modules.Reader.stdDir, ["text"]⟩ "host_copy_bytes" (interfaceTree := some tree)
  guard (read reserveInterface.2).isNone
  let app ← read copyInterface.2
  let (src, prm) ← linkedHosts [app]
  let target ← prm.target "main" 0
  let d ← (siteStateParams src prm).declared target.name
  return d.contract.requires.length == 2 && d.contract.ensures.length == 2 &&
    (d.contract.requires.zip app.contract.requires).all (fun (x, y) => x.same y) &&
    (d.contract.ensures.zip app.contract.ensures).all fun (x, y) =>
      x.body.same y.body && x.route.any (·.variant == "Ok")

#guard copyContract == some true

private def reserve : Option Bool := do
  let read := fun t => hostDeclaration hostParams { opNames := [] } reserveInterface.1
    ⟨Modules.Reader.stdDir, ["process"]⟩ "release_map_reserve" [t]
  let a ← read Ty.u64
  let b ← read (.int 8 false)
  let (src, prm) ← linkedHosts [a, b]
  let check : Nat → Ty → Option Bool := fun i t => do
    let target ← prm.target "main" i
    let .host fn writes false := target.kind | none
    let d ← src.linked.lookup target.name
    let state ← (siteStateParams src prm).declared target.name
    let some (MT.ref (.one map)) := state.ctx.params.lookup "map" | none
    let expected := Ty.prelude "ConcurrentHashMap" [t]
    return fn == "std::process::release_map_reserve" && writes == ["meter"] &&
      map == expected && d.params.head?.any (·.2.2 == expected) && state.contract.result == "freed" &&
      d.effects == [(false, "map", { path := [] }), (true, "meter", { path := [] })]
  return a.id != b.id && check 0 Ty.u64 == some true && check 1 (.int 8 false) == some true

#guard reserve == some true

private def nestedClocks (other : String) : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf (helper [
    "fn sample(c: &Array<Array<std::time::Clock, 2>, 2>) -> result: unit writes(c) {",
    "  let a = std::time::now(clock: &c^[0_u64][0_u64]);",
    s!"  let b = std::time::now(clock: &c^[{other}][0_u64]);"]))
  let f ← l.src.fn? "sample"
  guard (stmtAt f.body [1]).isSome
  return (sitesOf l.prm l.src).any (·.fn == f.name)

#guard nestedClocks "1_u64" == some true
#guard nestedClocks "0_u64" == some false

end SuppliedSites
