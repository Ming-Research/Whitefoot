import Fixtures.OperandsFollowTesting
import Fixtures.ReadBodyUnread

/-!
# Where the machine reads an offset (#2145)

The construct table evaluates parsed operands in a store reached by the
ownership fixtures. Compare each attempt, including the one at which execution
stops, with the node. Keep the ownership verdict separate from the comparison.
-/

namespace OffsetOrder

open Kernel OwnFixture OwnStopsTesting PartialRowsTesting

private def slotsTy := "Slots<u64>"
private def element (i : Nat) := via "p" [.index slotsTy i]

/-- The two slots hold 1 and 2. The reference r reaches the zero in s,
and p reaches the slots. The other box j is independent. -/
private def setup (events : List (Ev T)) (update : Bool := false) : Lowered :=
  let L := subscriptThrough [] events
  let b := L.prog.getD 0 {}
  let locals := b.locals ++ [("p", slotsTy, .ref), ("slice", "Range<u64>", .ref)]
  let caller := { b with locals, nodes := b.nodes.take 3 ++ [
    nd [.formRef "r" (at_ "s" [.field 0]), .formRef "p" (B "a")] [4],
    nd events [5], nd [.scopeExit [locals.map (·.1)]] [6], nd [retStatus 0] []] }
  let callee := if update then (updatesSubscript "j").prog.drop 1 else L.prog.drop 1
  { prog := caller :: callee, facts := [(0, .le 0 1), (0, .leLen 1 (via "p")), (0, .leLen 1 (B "a"))] }

private def names := ["a", "p", "r", "s", "j", "v"].map fun x => (x, x)
private def params := OperandsFollowTesting.params slotsTy

/-- Use a call as the grammar context for a list of atoms. -/
private def atoms (args : String) : Option (Source × List Tree) := do
  let src ← OperandsFollow.source? s!"let got = f({args});"
  let f ← src.fn? "f"
  let (_, as) ← OperandsFollow.called src f (← stmtAt f.body [0]).stmt
  return (src, as)

private def sourceRow (x : Site) (args : String) (dest : Option String) (update : Bool) : Option (Row Pt) := do
  let act := x.frame.act
  let next := (0, 5)
  if update then
    let src ← OperandsFollow.source? s!"set {args} = f(a: move {args}, b: a[r^]);"
    let f ← src.fn? "f"
    let u ← updateOf params src (← stmtAt f.body [0]).stmt
    return takeUpdated params src act names 60 u.place u.moves fun q v =>
      withAtoms params src act names 60 (u.rest.map (·.2)) fun vs =>
        .finish (callControl x.low 1 (v :: vs) [q] next)
  let (src, as) ← atoms args
  return withAtoms params src act names 60 as fun vs =>
    match dest, vs with
    | some d, [h] => .write (Place.binding act d) h (.finish (.goto next))
    | none, _ => .finish (callControl x.low 1 vs [] next)
    | _, _ => .outside "expected one operand"

private def label (a : Access) : String :=
  let op := if a.updateTarget then "take " else if a.kind == .consume then "move " else if a.kind == .write then "write " else ""
  match a.place.root with
  | .binding _ x => op ++ x ++ if a.place.path.isEmpty then "" else toString a.place.path
  | _ => "other root"

private abbrev Report := List String × List String × Option Nat × Option String

private abbrev Sources := Array (Option (RPlace T × Spell))

private def withSources (L : Lowered) (offsets : Sources) : Lowered :=
  { L with prog := L.prog.modify 0 fun b => { b with offsets } }

private def compareAt (evs : List (Ev T)) (args : String) (dest : Option String := none)
    (update : Bool := false) (offsets : Sources := #[])
    (values : List (Sym × Nat) := []) (bounds : List (Query T) := []) : Option Report := do
  let L := withSources (setup evs update) offsets
  let L := if bounds.isEmpty then L else { L with facts := bounds.map fun q => (0, q) }
  let x ← (sitesOf L).find? (·.frame.point == (0, 4))
  let x := { x with val := fun i => ((values.find? (·.1 == i)).map (·.2)).getD (x.val i) }
  let row ← sourceRow x args dest update
  let cs := x.cutsOf row
  let accesses := cs.filterMap fun (rest, _, _) =>
    match rest.attempt x.strand.reach with
    | .access a _ => some (label a)
    | _ => none
  let bad := (cs.zipIdx.find? fun (cut, _) => !x.attempts row cut).map (·.2)
  let stop := match execRow x.strand.reach row x.machine.store [] with
    | .stuck why => some why
    | .ok .. => none
  return (OwnCounter.rejectionsOf L, accesses, bad, stop)

private def slot (i : Nat) := "a" ++ toString (Layout.slotPath i)
private def field := "s" ++ toString [0]
private def bind (p : RPlace T) : Ev T := .init "x" (.leaf (bare p))
private def through := Ev.read (via "r")

-- A separate read works before the first access, as does a literal offset.
#eval expectEq "owned base and literal controls" ([
    compareAt [through, bind (at_ "a" [.index slotsTy 0])] "a: a[r^]" (some "x"),
    compareAt [bind (element 0)] "a: p^[0_u64]" (some "x")])
  [some ([], ["r", field, slot 0, "write x"], none, none),
   some ([], ["p", slot 0, "write x"], none, none)]

#eval expectEq "offset and endpoints read after a reference base" ([
    compareAt [through, bind (element 0)] "a: p^[r^]" (some "x"),
    compareAt [bind (element 0)] "a: p^[r^]" (some "x"),
    compareAt [.read (at_ "a" [.index slotsTy 0]), bind (element 1)] "a: p^[a[0_u64]]" (some "x"),
    compareAt [through, .read (at_ "a" [.index slotsTy 0]), .formRange "slice" (via "p") 0 1]
      "a: &p^[r^..a[0_u64]]" (some "slice")])
  [some ([], ["p", "r", field, slot 0, "write x"], some 0, none),
   some ([], ["p", "r", field, slot 0, "write x"], some 1, none),
   some ([], ["p", slot 0, slot 1, "write x"], some 0, none),
   some ([], ["p", "r", field, slot 0, "write slice"], some 0, none)]

private def moving (s : String) (early : Bool) (update : Bool) : Option Report :=
  let event : Ev T := if update then .update (B s) 1 [offsetRead] []
    else .call 1 [.own (mv (B s)), offsetRead] [] [] false
  compareAt (if early then [through, event] else [event])
    (if update then s else s!"a: move {s}, b: a[r^]") none update

-- Moving s ends r. The machine still reads the binding, then stops at its
-- referent. Neither a preceding read nor omitting the read matches the row.
#eval expectEq "the move and the update before the offset" ([false, true].flatMap fun update =>
    [true, false].flatMap fun early => ["j", "s"].map fun s => moving s early update)
  ([false, true].flatMap fun update =>
    let op := if update then "take " else "move "
    [0, 1].flatMap fun n =>
      [some ([], [op ++ "j", "r", field, slot 0], some n, none),
       some ([], [op ++ "s", "r", field], some n, some OwnStuck.noRead)])

private def fromRef : Sources := #[some (via "r", .bare)]
private def nested : Sources := fromRef.push (some (at_ "a" [.index slotsTy 0], .bare))

#eval expectEq "each selector reads its own operand, once"
  [compareAt [bind (element 0)] "a: p^[r^]" (some "x") false fromRef,
   compareAt [bind (element 1)] "a: p^[a[r^]]" (some "x") false nested,
   -- The literal and r^ both give zero, but only the latter reads a reference.
   compareAt [.formRange "slice" (via "p") 0 2] "a: &p^[r^..a[0_u64]]" (some "slice") false
     #[some (via "r", .bare), none, some (at_ "a" [.index slotsTy 1], .bare)]
     [(1, 0), (2, 1)] [.le 0 2, .leLen 2 (via "p"), .leLen 2 (B "a")],
   compareAt [through, bind (element 0)] "a: p^[r^]" (some "x") false fromRef]
  [some ([], ["p", "r", field, slot 0, "write x"], none, none),
   some ([], ["p", "r", field, slot 0, slot 1, "write x"], none, none),
   some ([], ["p", "r", field, slot 0, "write slice"], none, none),
   some ([], ["p", "r", field, slot 0, "write x"], some 0, none)]

#eval expectEq "the second argument reads the offset after the first is taken"
  ([false, true].flatMap fun update => ["j", "s"].map fun s =>
    let e := if update then Ev.update (B s) 1 [offsetRead] []
      else .call 1 [.own (mv (B s)), offsetRead] [] [] false
    compareAt [e] (if update then s else s!"a: move {s}, b: a[r^]") none update fromRef)
  ([false, true].flatMap fun update =>
    let op := if update then "take " else "move "
    [some ([], [op ++ "j", "r", field, slot 0], none, none),
     some (["REF-2 at node 4"], [op ++ "s", "r", field], some 2, some OwnStuck.noRead)])

/-- Realization also checks availability. On the rejected rows above it
fails at the missing field. Compare order independently through that cut,
including the location attempted by the machine and the update mark. -/
private def stoppedOrder (update : Bool) : Option Bool := do
  let e := if update then Ev.update (B "s") 1 [offsetRead] []
    else .call 1 [.own (mv (B "s")), offsetRead] [] [] false
  let L := withSources (setup [e] update) fromRef
  let x ← (sitesOf L).find? (·.frame.point == (0, 4))
  let row ← sourceRow x (if update then "s" else "a: move s, b: a[r^]") none update
  let cuts := x.cutsOf row
  let reads := nodeAccesses (keyWidths x.val) x.ctx x.input x.node.evs
  let paths := [B "s", B "r", at_ "s" [.field 0]]
  return cuts.length == paths.length && cuts.zipIdx.all fun (cut, i) =>
    match cut.1.attempt x.strand.reach, reads[i]?, paths[i]? with
    | .access a _, some sa, some p =>
      a.kind == sa.kind && a.updateTarget == sa.updateTarget && sa.locs == [.path p] &&
        label a == (if i == 0 then (if update then "take s" else "move s")
          else if i == 1 then "r" else field)
    | _, _, _ => false

#eval expectEq "the stopped prefix includes the attempted field read"
  ([false, true].map stoppedOrder) [some true, some true]

/-! A guard is tested in the state bound at the begin, separately from the row. -/

private def guardCase : Option Lowered := do
  let (src, [a]) ← atoms "a: v^[r^]" | none
  let L := OwnStuck.guardSubscript true
  let b ← L.prog.head?
  let first := nd [.init "i" (.leaf (lit (u 1))), .formRef "r" (B "i")] [1]
  let beginNode := nd [.atomicBegin "v" (B "h") { guard := [via "v" [.index slotsTy 1]] }] [3]
  let body := { b with
    locals := b.locals ++ [("r", "u64", .ref)], syms := [],
    nodes := (b.nodes.set 0 first).set 2 beginNode }
  let test := rowTest (withAtom params src ([], 0) names 60 a fun h => .finish (.goto (natOf h == 2)))
  let (_, original) ← L.patch.head?
  let change := patchRow (fun _ h => h) fun
    | .atomicBegin o hdr next => .atomicBegin o { hdr with test := fun _ => test } next
    | ctl => ctl
  return { L with prog := [body], patch := [((0, 2), change ∘ original)] }

#eval expectEq "the test reads r after v" (guardCase.map OwnStuck.verdict) (some (none, true, false))

#eval expectEq "the bound guard reads its own offset"
  (guardCase.map fun L => OwnStuck.verdict (withSources L #[none, some (via "r", .bare)]))
  (some (none, true, true))

private def guardRules (taken : String) : Option (List String) := do
  let L ← guardCase
  let b ← (withSources L #[none, some (via "r", .bare)]).prog.head?
  let c := ctxAt cells (fun _ _ => false) b 2
  let st : AState T := { live := ["h", "i", "w"], scope := ["h", "i", "w", "r", "v"] }
  let before := consumeEffect c (st.bindRef "r" [.path (B "i")]) (B taken)
  let e := Ev.atomicBegin "v" (B "h") { guard := [via "v" [.index slotsTy 1]] }
  return (evStep c before e).2.map (·.rule)

#eval expectEq "binding the atomic state does not revive the guard's index holder"
  (["w", "i"].map guardRules) [some [], some ["REF-2"]]

/-- A separate read can give the right order for an owned base, but it
precedes the call in which the source forms the direct borrow. -/
private def borrowed (prior : List (Ev T)) (offsets : Sources := #[]) : Option (List Bool) :=
  let args := [Arg.ref (at_ "a" [.index slotsTy 0]), OperandsFollow.n0]
  let L := withSources (setup (prior ++ [.call 1 args [] [] false])) offsets
  let callee : Body T := {
    params := [("a", "u64", .ref), ("b", "u64", .own)], results := ["unit"]
    nodes := [nd [.scopeExit [["a", "b"]]] [1], nd [retUnit] []] }
  let code := { L with prog := L.prog.take 1 ++ [callee], facts := [(0, .ltLen 0 (B "a"))] }
  OperandsFollow.checkAt code (0, 4) OperandsFollow.called "f(a: &a[r^], b: 0_u64);"

#eval expectEq "a direct borrow with and without an earlier read event"
  [borrowed [], borrowed [through], borrowed [] fromRef] [some [true], some [false], some [true]]

/-- Two selectors with a shared earlier source, or a malformed description
of that source. Sparse binding identifiers need no corresponding slot. -/
private def formed (i : Sym) (x : Sym) : Bool :=
  let b : Body T := { syms := [(x, "k")], offsets := #[some (via "r", .bare),
    some (at_ "a" [.index slotsTy i], .bare), some (element 0, .bare)] }
  accepted cells (fun _ _ _ => true) [b]

#eval expectEq "earlier offsets only, without a conflicting binding"
  ([formed 0 100, formed 0 0, formed 1 100, formed 2 100]) [true, false, false, false]

private def simpleChild (syms : List (Sym × String)) : Bool :=
  let b : Body T := {
    syms
    offsets := #[none, some (at_ "a" [.index slotsTy 0], .bare)] }
  accepted cells (fun _ _ _ => true) [b]

#eval expectEq "a nested selector has one simple source regardless of declaration order"
  [simpleChild [(0, "i"), (200, "j")], simpleChild [(0, "i"), (0, "j")],
   simpleChild [(0, "j"), (0, "i")]] [true, false, false]

private def described (e : Ev T) (sp : Spell := .bare) (take : Bool := false) : List String :=
  let L := setup ((if take then [Ev.destructure (mv (B "s")) [] []] else []) ++ [e])
  let prog := L.prog.modify 0 fun b => { b with offsets := #[some (via "r", sp),
    some (at_ "a" [.index slotsTy 0], .bare)] }
  OwnCounter.rejectionsOf { L with prog, facts := L.facts ++ [
    (0, .le 0 2), (0, .leLen 2 (B "a")), (0, .le 2 0), (0, .leLen 0 (B "a"))] }

#eval expectEq "a non-generic move of a copied offset" (described (bind (element 0)) .move)
  ["OWN-16 at node 4"]

#eval expectEq "the holder must be valid at each selector"
  ([bind (element 0), bind (element 1), Ev.formRange "slice" (via "p") 0 2,
    Ev.formRange "slice" (via "p") 2 0, bind (via "p" [.page "Paged<u64>" 0, .index slotsTy 2]),
    bind (via "p" [.segment "Segments<u64>" 0, .index slotsTy 2])].map fun e =>
      (described e, described e .bare true))
  (List.replicate 6 ([], ["REF-2 at node 4"]))

/-- A launch must supply r even when the only use of r in the member
is inside the inner index. A substituted write is not another use. -/
private def memberHolders (e : Ev T) : List String :=
  let b : Body T := {
    locals := [("r", "u64", .ref), ("p", slotsTy, .ref), ("unused", "u64", .ref)]
    offsets := #[some (via "r", .bare), some (at_ "a" [.index slotsTy 0], .bare)] }
  (e.memberPlaces b).filterMap (holderOf (ctxAt cells (fun _ _ => true) b 0))

#eval expectEq "a member needs a reference used only inside its index"
  (memberHolders (.read (element 1))) ["p", "r"]
#eval expectEq "a substituted write never evaluates the argument again"
  (memberHolders (.call 1 [] [element 1] [] false)) ["p"]

private def keyHolders (e : Ev T) : List String :=
  let b : Body T := {
    locals := [("k", "Range<u8>", .ref), ("other", "Range<u8>", .ref)]
    syms := [(0, "k"), (200, "other")]
    offsets := #[none, some (at_ "m" [.key 0, .payload 1 0], .bare),
      some (at_ "a" [.index slotsTy 1], .bare)] }
  (e.memberPlaces b).filterMap (holderOf (ctxAt cells (fun _ _ => false) b 0))

#eval expectEq "member entry supplies a key used only in a nested operand or guard"
  (let p := at_ "a" [.index slotsTy 2]
   [keyHolders (.read p), keyHolders (.atomicBegin "v" (B "h") { guard := [p] }),
    keyHolders (.call 1 [] [p] [] false), keyHolders (.read (at_ "m" [.key 0]))])
  [["k"], ["k"], [], ["k"]]

open Kernel.ReadBodies

local instance : DecidableEq Ty := Ty.decEq

-- The reader must reach the ownership judgment even when a prior
-- argument ends the reference used to obtain the offset.
#eval expectEq "ownership of offsets after a base or a move" ([
    "fn f(p: &Array<u64, 2>, r: &u64) -> result: u64 reads(p), reads(r) { return p^[r^]; }",
    "fn g(s: Box<u64>, n: u64) -> result: unit pure { return unit; } " ++
    "fn f(j: Box<u64>, a: Array<u64, 2>, r: &u64) -> result: unit reads(r) { g(s: move j, n: a[r^]); return unit; }",
    "struct Owner { pos: u64; link: Box<u64>; } fn g(s: Owner, n: u64) -> result: unit pure { return unit; } " ++
    "fn f(s: Owner, a: Array<u64, 2>) -> result: unit pure { let r = &s.pos; g(s: move s, n: a[r^]); return unit; }"
  ].map Fixtures.verdictOf) [[], [], ["REF-2"]]

end OffsetOrder
