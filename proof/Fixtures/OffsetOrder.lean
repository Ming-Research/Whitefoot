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

private def compareAt (evs : List (Ev T)) (args : String) (dest : Option String := none)
    (update : Bool := false) : Option Report := do
  let L := setup evs update
  let x ← (sitesOf L).find? (·.frame.point == (0, 4))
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

open Kernel.ReadBodies

local instance : DecidableEq Ty := Ty.decEq

private def missing (text : String) : Option (List String) := do
  let inp ← Fixtures.inputsOf text
  return (unreadBodies inp).map fun u => Fixtures.kindOf u.why

#eval expectEq "where the body reader has no event order" ([
    "fn f(p: &Array<u64, 2>, r: &u64) -> result: u64 reads(p), reads(r) { return p^[r^]; }",
    "fn g(s: Box<u64>, n: u64) -> result: unit pure { return unit; } " ++
    "fn f(j: Box<u64>, a: Array<u64, 2>, r: &u64) -> result: unit reads(r) { g(s: move j, n: a[r^]); return unit; }"
  ].map missing) [some ["order"], some ["order"]]


/- Compare two ways to supply the reads of the offsets. The step walk is
   Realizes.resolveAccesses with the binding lookup passed in. -/
private def usingOffsets {Ty : Type} [DecidableEq Ty] (get : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : List (SAccess Ty) :=
  let head : List (SAccess Ty) :=
    match holderOf c p, p.root with
    | some r, _ => [⟨.read, [bindingLoc r], false, none, none⟩]
    | none, .state x => [⟨.read, [bindingLoc x], false, none, none⟩]
    | none, _ => []
  let (d, written) := writtenSteps c p
  head ++ (List.range written.length).flatMap fun n =>
    let base := p.take (d + n)
    let pre := resolve st base
    let one := !pre.any Loc.elems
    let last := n + 1 == written.length
    let reads := fun (t : Ty) =>
      if one && (c.tc.subscript t).reads then [wordRead pre base Layout.head, wordRead pre base Layout.cap] else []
    match written[n]? with
    | some (.index t i) => get i ++ reads t
    | some (.key i) => keyAccesses kw c.body st i
    | some (.segment _ i) => get i ++ (if last then [wordRead pre base Layout.bounds] else [])
    | some (.segAll _) => if last then [wordRead pre base Layout.cap] else []
    | some (.range t lo hi) => get lo ++ get hi ++ reads t
    | some (.page t k) => get k ++ [wordRead pre base Layout.len] ++ reads t
    | some (.part _ _) =>
      [wordRead pre base Layout.len, wordRead pre base Layout.head, wordRead pre base Layout.cap]
    | _ => []

private abbrev Reads := List (SAccess T)

private def readers (kw : ReadWidths) (c : Ctx T) (s : AState T) (defs : List (Sym × RPlace T)) :
    Sym → Reads :=
  defs.foldl (fun previous (i, p) j =>
    if i == j then usingOffsets previous kw c s p ++ valueRead kw c s p else previous j) (symRead c.body)

private def expand (kw : ReadWidths) (x : Site) (defs : List (Sym × RPlace T)) (p : RPlace T) : Reads :=
  usingOffsets (readers kw x.ctx x.input defs) kw x.ctx x.input p ++ valueRead kw x.ctx x.input p

private def insertReads (whole : Reads) (at_ : Nat) (reads : Reads) : Reads :=
  whole.take at_ ++ reads ++ whole.drop at_

/-- Compare the source row with a proposed list at each concrete attempt,
including a stopped read. This tests the two access predicates alone. -/
private def agrees (x : Site) (row : Row Pt) (xs : Reads) : Bool :=
  (x.cutsOf row).all fun (rest, s, es) =>
    let n := (RowEvent.accesses es).length
    match rest.attempt x.strand.reach with
    | .access a _ =>
      (xs[n]?).any fun sa =>
        accessMatches cells x.val x.machine.store s x.frame.act [a.place] a sa &&
          accessHeld x.ctx x.val x.machine.store s
            (stackRootTy x.low.prog { node := fun p => some p } x.strand.frames s) x.frame.act es a sa
    | .finish => n == xs.length
    | .outside _ => false

private def trials : Option (List Bool) := do
  let L := setup [bind (element 1)]
  let x ← (sitesOf L).find? (·.frame.point == (0, 4))
  let kw := keyWidths x.val
  let write := (evAccesses kw x.ctx x.input 0 (bind (element 1))).drop 2
  let q := at_ "a" [.index slotsTy 0]
  let r := via "r"
  let simple ← sourceRow x "a: p^[r^]" (some "x") false
  let nested ← sourceRow x "a: p^[a[r^]]" (some "x") false
  let left := expand kw x [] r
  let simpleList := expand kw x [(0, r)] (element 0)
  let nestedList := expand kw x [(0, r), (1, q)] (element 1)
  let before := expand kw x [] (element 1)
  let shifted := insertReads before 1 (insertReads (expand kw x [] q) 0 left)
  let captured := via "slice" [.measure Layout.len]
  let stat := expand oneRead x [] captured
  let dyn := expand kw x [] captured
  let ordered := fun k => expand k x [] captured ++ expand k x [(0, r)] q
  let atPos := fun k pos => insertReads (expand k x [] captured ++ expand k x [] q) pos left
  let project := fun (xs : Reads) => xs.map fun a => (a.locs, a.place)
  let same := fun (a b : Reads) => project a == project b
  return [agrees x simple (simpleList ++ write), agrees x nested (nestedList ++ write),
    agrees x nested (shifted ++ write), agrees x nested (left ++ before ++ write),
    same (ordered oneRead) (atPos oneRead stat.length), same (ordered kw) (atPos kw stat.length),
    same (ordered kw) (atPos kw dyn.length), same (ordered oneRead) (atPos oneRead dyn.length)]

#eval expectEq "selector order and insertion at a numbered access" trials
  (some [true, true, true, false, true, false, true, false])

private def afterMove (moved : String) : Option (Bool × List String) := do
  let first := Arg.own (mv (B moved))
  let call := Ev.call 1 [first, offsetRead] [] [] false
  let L := setup [call]
  let x ← (sitesOf L).find? (·.frame.point == (0, 4))
  let kw := keyWidths x.val
  let row ← sourceRow x s!"a: move {moved}, b: a[r^]" none false
  let take := (evAccesses kw x.ctx x.input 0 call).take 1
  let offset := via "r"
  let before := (callStep x.ctx x.input [first] [] []).1
  let verdict := (accessRejection x.ctx before offset).toList.map (·.rule)
  return (agrees x row (take ++ expand kw x [(0, offset)] (at_ "a" [.index slotsTy 0])), verdict)

#eval expectEq "the same offset after independent and invalidating moves"
  (["j", "s"].map afterMove) [some (true, []), some (false, ["REF-2"])]

end OffsetOrder
