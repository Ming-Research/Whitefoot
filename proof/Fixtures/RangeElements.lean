import Fixtures.PageStepsTesting
import Fixtures.TypedWalks

/-!
# The type of a place that goes on after a range step (#2127)

In `let a = v[1_u64..3_u64][0_u64];` the range step forms a run and the
subscript selects one of its elements, whose type is the run's element type
[OP-4, REF-4]. A reading that gives the element another type is refused, and
so is one that gives the run no type or one of other elements. The programs
here go on after a range step in each form the code gives acts to, a second
range over the first run and its length among them.
-/

namespace RangeElements

open Kernel Fixture TypedWalks.Roots

def read (e : Tree) : String := String.join (e.tokens.map (·.text))

-- [REF-4] Even an empty re-slice at the upper boundary has a base and a
-- result. Name both independently of the enumeration used by typedTrees.
private def measuredRuns : Option (List String) := do
  let tree ← DeclaredPlaces.treeOf (DeclaredPlaces.program "" [
    "  let v = array_filled::<u64, 3>(value: 1_u64);",
    "  let n = v[1_u64..3_u64][2_u64..2_u64].len;"])
  let f ← (readSource tree).fn? "main"
  return (typedExprs f).filterMap fun (pos, e) =>
    if pos == [1] && (borrowedRun e).isSome then some (read e) else none

#guard measuredRuns == some ["&v[1_u64..3_u64]", "&v[1_u64..3_u64][2_u64..2_u64]"]

/-- Whether each typed place that goes on from a run, or from a run taken of
another, has the borrow of that run among the typed expressions, where
`TypesRead.runs` speaks of it. -/
def runsListed (src : Source) : Bool :=
  src.fns.all fun f => (typedExprs f).all fun x =>
    match x.2 with
    | .node "expr" [.node "atom" [p]] =>
      (runsWithin p).all fun formed => (typedExprs f).any fun y => y.1 == x.1 && y.2.same (borrowOf formed)
    | _ => true

/-! ## Elements of an array's run -/

def text : String := DeclaredPlaces.program "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n" [
  "  let v = array_filled::<u64, 3>(value: 1_u64);", "  let a = v[1_u64..3_u64][0_u64];", "  let b = a;",
  "  set v[1_u64..3_u64][0_u64] = b;", "  let r = &v[1_u64..3_u64][0_u64];", "  let n = v[1_u64..3_u64].len;",
  "  let w = Row(used: 2_u64, cells: v);", "  let q = &w;", "  let c = q^.cells[0_u64..2_u64][1_u64];",
  "  let s = &v[0_u64..3_u64][1_u64..3_u64];", "  let t = s^[0_u64];", "  let m = v[0_u64..3_u64][1_u64..3_u64].len;"]

/-- Whether the equations of `text` hold, and whether each borrowed run is of
its base's elements, where the reading gives the expressions `alter` names
other types. -/
def meets (alter : List (String × Option Whitefoot.Ty)) : Option (Bool × Bool) := do
  let tree ← DeclaredPlaces.treeOf text
  let sp := DeclaredPlaces.declaredParams tree none
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let sp := { sp with exprTy := fun f pos e => (alter.lookup (read e)).getD (sp.exprTy f pos e) }
  let src := readSource tree
  guard (runsListed src)
  let f ← src.fn? "main"
  let prm := DeclaredPlaces.params
  return ((typeEquations prm sp src f (given prm sp src f) fun _ => none).all fun (x, y) => x.isSome && same x y,
    (typedExprs f).all fun x => match borrowedRun x.2, sp.exprTy f x.1 x.2 with
      | some run, some ty => same ((σ.referent ty).bind σ.element) ((sp.exprTy f x.1 (placeExpr run.base)).bind σ.element) &&
          ((σ.referent ty).bind σ.element).isSome && ((σ.referent ty).bind σ.entryElement).isNone
      | _, _ => true)

def element := "v[1_u64..3_u64][0_u64]"
def run := "&v[1_u64..3_u64]"
def runOf (t : Whitefoot.Ty) : Option Whitefoot.Ty := refTy (runTy t)

#guard meets [] == some (true, true)
-- The element, and the bindings that take it, read at the truth type.
#guard meets [(element, some .bool), ("a", some .bool), ("b", some .bool)] == some (false, true)
#guard meets [(element, none)] == some (false, true)
#guard meets [("q^.cells[0_u64..2_u64][1_u64]", some .bool)] == some (false, true)
-- The run read at no type, and the run and the element at a type of other elements.
#guard meets [(run, none)] == some (false, true)
#guard (runOf (.int .u8)).any fun t => meets [(run, some t), ("v[1_u64..3_u64]", some (runTy (.int .u8))),
  (element, some (.int .u8)), ("a", some (.int .u8)), ("b", some (.int .u8)), ("&" ++ element, refTy (.int .u8))] == some (true, false)
-- A run taken of the first: the first read right by its borrow and at other elements as the second's base.
#guard (runOf (.int .u8)).any fun t => meets [("v[0_u64..3_u64]", some (runTy (.int .u8))),
  ("&v[0_u64..3_u64][1_u64..3_u64]", some t), ("s", some t), ("s^[0_u64]", some (.int .u8)), ("t", some (.int .u8))] ==
  some (false, true)

/-! ## Fields and pages below an element, and a second range step -/

open PageSelectors PageStepsTesting

/-- A reference to a run of items. -/
def leafRef : MT := .ref (.run false itemTy)

abbrev runs : StateSetting :=
  { shelves with toRelSetting := { shelfRel with
      referent := fun (t : MT) => if t = leafRef then some leaf else shelfRel.referent t } }

instance : DecidableEq runs.Ty := inferInstanceAs (DecidableEq MT)

def src : Source := readSource (.node "program" (judgedItems (linesBytes [
  "fn parts(p: &Paged<Item>, k: u64, j: u64) -> result: u64 reads(p) {",
  "  let a = p^[k..j][k].mark;",
  "  let b = p^.pages[k][k..j][k].mark;",
  "  let c = &p^[k..j][k].deep.pages[k];",
  "  let d = &p^[k..j][k].deep[k..j];",
  "  let e = p^[k..j][k].deep[k..j][k];",
  "  return a;",
  "}"])))

#guard src.fns.map (·.name) == ["parts"]
#guard runsListed src

def bound (b : String) : Option MT :=
  if b == "p" then some shelfRef
  else if ["k", "j", binderName "a" [0], binderName "b" [1], binderName "e" [4]].contains b then some word
  else if [binderName "c" [2], binderName "d" [3]].contains b then some pageRef
  else none

def exprTys : List (String × MT) :=
  [("k", word), ("j", word), ("a", word), ("p^", shelf), ("&p^[k..j]", leafRef), ("p^[k..j]", leaf), ("p^[k..j][k].mark", word),
    ("p^.pages[k]", leaf), ("&p^.pages[k][k..j]", leafRef), ("p^.pages[k][k..j]", leaf), ("p^.pages[k][k..j][k].mark", word),
    ("p^[k..j][k].deep.pages[k]", page), ("&p^[k..j][k].deep.pages[k]", pageRef),
    ("p^[k..j][k].deep", paged), ("p^[k..j][k].deep[k..j]", page),
    ("&p^[k..j][k].deep[k..j]", pageRef), ("p^[k..j][k].deep[k..j][k]", word)]

/-- Whether the reading, with the types `alter` gives in place of its own and
`roots` those of bindings, meets the function's equations. -/
def typedWith (alter : List (String × Option MT)) (roots : List (String × Option MT) := []) : Bool :=
  let sp : SourceStateParams runs := {
    entry := fun _ => some
      { fn := "parts", params := [("p", shelfRef, true), ("k", word, false), ("j", word, false)],
        contract := { params := ["p", "k", "j"], result := "result", requires := [], ensures := [] }, ctx := {} },
    declared := fun _ => none,
    litTy := fun _ => none,
    exprTy := fun _ _ e => (alter.lookup (read e)).getD (exprTys.lookup (read e)),
    refOf := fun _ => none,
    stateOf := fun _ => none,
    headerInvariants := fun _ _ => [],
    localInvariant := fun _ _ => none,
    separation := fun _ _ => none,
    rowReading := fun _ _ _ => none }
  src.fns.all fun f => givesB (typeEquations prm sp src f
    (fun b => (roots.lookup b).getD (bound b)) shelfPageTy)

#guard typedWith []
-- The element's field, and the binding that takes it, read at another type.
#guard !typedWith [("p^[k..j][k].mark", some paged), ("a", some paged)] [(binderName "a" [0], some paged)]
#guard !typedWith [("p^.pages[k][k..j][k].mark", some paged)] [(binderName "b" [1], some paged)]
#guard !typedWith [("p^[k..j][k].deep.pages[k]", some leaf)]
-- The place the second run is taken of is an element's part too.
#guard !typedWith [("p^[k..j][k].deep", some word)]
#guard !typedWith [("&p^[k..j]", none)]

/-- The whole place, including each capture and its relative offset. -/
def actions (e : String) : Option (List (Act runs) × PlaceAt) := do
  let f ← src.fn? "parts"
  let x ← (typedExprs f).find? fun x => read x.2 == e
  let .node "expr" [.node "atom" [p]] := x.2 | none
  let rd : ActReads runs := {
    names := scopeAt f x.1
    litTy := fun _ => none
    exprTy := fun a => if read a == "&p^[k..j][k].deep" then some pagedRef else exprTys.lookup (read a) }
  placeActs rd "x" 60 p

def oneRun (field : String) : Bool :=
  match actions ("p^[k..j][k]." ++ field) with
  | some ([.read ref "p" [], .read lo "k" [], .read hi "j" [],
      .slice runName _ parent _ l h ty _, .read i "k" []], q) =>
    ref == parent && lo == l && hi == h && runs.sameTy ty leafRef &&
      q.through == some runName && q.path == [.index i, .field field]
  | _ => false

#guard oneRun "mark"
#guard oneRun "deep"

def twoRuns : Bool :=
  match actions "p^[k..j][k].deep[k..j][k]" with
  | some ([.read ref "p" [], .read lo "k" [], .read hi "j" [],
      .slice first len parent _ l h ty _, .read i "k" [], .read lo' "k" [], .read hi' "j" [],
      .refPart base source path baseTy, .slice second len' parent' _ l' h' ty' _, .read j "k" []], q) =>
    ref == parent && lo == l && hi == h && runs.sameTy ty leafRef &&
      source == first && path == [.index i, .field "deep"] && runs.sameTy baseTy pagedRef &&
      parent' == base && lo' == l' && hi' == h' && runs.sameTy ty' pageRef &&
      first != second && len != len' && lo != lo' && hi != hi' && i != j &&
      q.through == some second && q.path == [.index j]
  | _ => false

#guard twoRuns

/-! ## Types read from source before the place is evaluated -/

private def innerBase := "rows^[1_u64..2_u64][0_u64].cells"
private def picked := innerBase ++ "[1_u64..3_u64][0_u64]"
private def adjacent := "v^[0_u64..3_u64][1_u64..3_u64][0_u64]"

private def sourceWith (selection : String) := DeclaredPlaces.program
  ("struct Row {\n  cells: Array<u64, 3>;\n}\n\n" ++
   "fn pick(rows: &Array<Row, 2>) -> result: u64 reads(rows) {\n  let x = " ++ selection ++
   ";\n  return x;\n}\n\nfn adjacent(v: &Array<u64, 3>) -> result: u64 reads(v) {\n  return " ++
   adjacent ++ ";\n}\n\n") []

/-- Check the expression equations separately from the availability of actions.
The receiving binding takes the initializer's (possibly altered) type. -/
private def nestedReading (fn place : String) (alter : List (String × Option Whitefoot.Ty) := []) :
    Option (Bool × Bool × Bool) := do
  let tree ← DeclaredPlaces.treeOf (sourceWith picked)
  let source := readSource tree
  let f ← source.fn? fn
  let sp := DeclaredPlaces.declaredParams tree none
  let sp := { sp with exprTy := fun f pos e => (alter.lookup (read e)).getD (sp.exprTy f pos e) }
  let xs := typedExprs f
  let (pos, e) ← xs.find? fun x => read x.2 == place
  let .node "expr" [.node "atom" [p]] := e | none
  let prm := DeclaredPlaces.params
  let rd : ActReads (sourceStateSettingOf (typeDeclsOf tree)) := {
    names := scopeAt f pos, referent := referentAt f pos, place := referentPlaceAt f pos,
    litTy := sp.litTy, exprTy := sp.exprTy f pos, measure := measured? prm source,
    key := prm.key source, fixed := knownReference f }
  let eqs := typeEquations prm sp source f (given prm sp source f) fun _ => none
  let typed := eqs.all fun (x, y) => x.isSome && same x y
  let bases := (runsWithin p).all fun w =>
    (runBorrow? w).any fun r =>
      let elems := (sp.exprTy f pos (borrowOf w)).bind referentTy |>.bind elementTy
      elems.isSome && elems == (sp.exprTy f pos (placeExpr r.base)).bind elementTy
  let intermediate := xs.any fun x => x.1 == pos && read x.2 == ("&" ++ innerBase) &&
    (borrowedOutright x.2).any fun base =>
      let selected := sp.exprTy f pos (placeExpr base)
      selected == some (.array .u64 3) && (sp.exprTy f pos x.2).bind referentTy == selected
  return (typed && bases, intermediate, (placeActs rd "picked" (p.tokens.length * 4 + 8) p).isSome)

#guard nestedReading "pick" picked == some (true, true, true)
#guard nestedReading "pick" picked [("&" ++ innerBase, none)] == some (true, false, false)

-- Require the actual intermediate action, with its prefix formed.
private def fieldFormed (wrong : Bool) : Option Bool := do
  let tree ← DeclaredPlaces.treeOf (sourceWith picked)
  let sp := DeclaredPlaces.declaredParams tree none
  let alter := if wrong then [("&" ++ innerBase, refTy (.int .u64))] else []
  let sp := { sp with exprTy := fun f pos e => (alter.lookup (read e)).getD (sp.exprTy f pos e) }
  let c := Kernel.srcCode DeclaredPlaces.params sp (readSource tree)
  let (_, state, acts) ← (c.transfers srcDerives).find? fun (site, _, _) =>
    site.fn == "pick" && site.pos == [0]
  let st ← state
  for (before, a) in st.walkActs acts do
    match a with
    | .refPart _ _ [.index _, .field "cells"] _ => return a.formedIn before
    | _ => guard (a.formedIn before)
  none

#guard fieldFormed false == some true
#guard fieldFormed true == some false
#guard (nestedReading "pick" picked [(picked, some .bool), ("x", some .bool)]).any fun r => !r.1
#guard nestedReading "adjacent" adjacent == some (true, false, false)

/-- Check the two judgments on the actual transfer. A missing edge or a
missing state must not pass as either a proved or a refused bound. -/
private def judgedSelection (selection : String) : Option (Bool × Bool) := do
  let tree ← DeclaredPlaces.treeOf (sourceWith selection)
  let c := DeclaredPlaces.symOf tree
  guard ((c.transfers srcDerives).any fun (site, state, acts) =>
    site.fn == "pick" && site.pos == [0] && state.any fun st =>
      let events := (st.walkActs acts).filterMap fun (before, a) => do
        guard (a.formedIn before)
        match a with
        | .formRange .. | .slice .. => some "range"
        | .refPart _ _ [.index _, .field "cells"] _ => some "base"
        | .readThrough _ _ [.index _] => some "element"
        | _ => none
      events == ["range", "base", "range", "element"])
  let upper ← match rangeRejections c srcDerives with
    | [] => some true
    | [⟨site, .obligation (.entails [] (.rel (.cmp .le (.lit 64 false 4) (.lit 64 false 3))))⟩] =>
      if site.fn == "pick" && site.pos == [0] then some false else none
    | _ => none
  let offset ← match subscriptRejections c srcDerives with
    | [] => some true
    | [⟨site, .obligation (.entails [] (.rel (.cmp .lt (.lit 64 false 2) (.name "the length"))))⟩] =>
      if site.fn == "pick" && site.pos == [0] then some false else none
    | _ => none
  return (upper, offset)

#guard judgedSelection picked == some (true, true)
#guard judgedSelection (innerBase ++ "[1_u64..4_u64][0_u64]") == some (false, true)
#guard judgedSelection (innerBase ++ "[1_u64..3_u64][2_u64]") == some (true, false)

/-- Observe the row at the read of the parameter, then at the selected
place, before any read of its contents. A relative index past the second
run fails even when that index would exist in the original field. -/
private def walked (fn selection : String) : Option (Except String Place) := do
  let tree ← DeclaredPlaces.treeOf (sourceWith selection)
  let source := readSource tree
  let f ← source.fn? fn
  let (pos, e) ← (typedExprs f).find? fun x => read x.2 == (if fn == "pick" then selection else adjacent)
  let .node "expr" [.node "atom" [p]] := e | none
  let act : ActId := ([], 1)
  let root := Place.binding ([], 0) "storage"
  let row : Row Place := withPlace DeclaredPlaces.params source act (scopeAt f pos)
    (p.tokens.length * 4 + 8) p fun q => .finish (.goto q.place)
  let .read arg next := row | none
  guard (arg == Place.binding act (if fn == "pick" then "rows" else "v"))
  match next (.ref root []) with
  | .finish (.goto q) => return .ok q
  | .outside reason => return .error reason
  | _ => none

#guard match walked "pick" picked with
  | some (.ok p) => p == (Place.binding ([], 0) "storage").below (Layout.slotPath 1 ++ [0] ++ Layout.slotPath 1)
  | _ => false
-- Index one exists in rows but not in its one-element run. Stop before
-- the field or its second range can be used.
#guard match walked "pick" "rows^[1_u64..2_u64][1_u64].cells[1_u64..3_u64][0_u64]" with
  | some (.error reason) => reason == "a subscript past the elements of a range reference"
  | _ => false
#guard match walked "pick" (innerBase ++ "[1_u64..3_u64][2_u64]") with
  | some (.error reason) => reason == "a subscript past the elements of a range reference"
  | _ => false
#guard match walked "adjacent" picked with
  | some (.error reason) => reason == "a run of elements outside a borrow"
  | _ => false

end RangeElements
