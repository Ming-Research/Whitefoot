import Fixtures.ReadPrograms
import Whitefoot.ReadBodies.Types
import Whitefoot.SiteTypes

/-!
# The types a body's reader is given

`BodyTypes.ofRecords` on the parse tree of a body: bindings, places,
expressions and the parts of types, at the actuals of one instance. The
expected types are those chapter 6 of `spec/kernel-spec.md` gives.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel.Modules
open Kernel.Modules.Fixtures (fixtureParams l3Fixture rootMod prim)
open Kernel.Modules.Fixtures.Forms (programOf itemsOf headText mainText)

/-- The cells of a program's own inventory. The entries of a function's
effect row and the constants' values are asked of no type. -/
def cellsOf (p : Program) : ChapterInput :=
  SiteTypes.cellsOf { inv := Inventory.ofProgram fixtureParams l3Fixture p, table := none, signatures := [] }

/-- The body of the function of a name in a source text `programOf` reads. -/
def bodyOf (src name : String) : List Tree :=
  let fns := ((itemsOf (headText ++ src ++ mainText)).flatMap Tree.kids).filter (·.prod == "fn_decl")
  ((fns.map readFn).find? (·.name == name)).elim [] (·.body)

def typesOf (src : String) (i : Inst) (name : String) : Option (BodyTypes Ty) :=
  let p := programOf src
  BodyTypes.ofRecords fixtureParams l3Fixture p (cellsOf p) i (bodyOf src name)

def text : String :=
  "struct Pair<T> { left: T; right: u64; } enum Shape { Dot(); Rect(w: u16, h: u64); } " ++
  "fn pick<T: copy>(p: &Pair<T>, rows: &Slots<u64, 4>, s: Shape, n: u64) -> result: T reads(p), reads(rows) { " ++
  "let a = p^.left; " ++
  "let w = if n < 1_u64 { give 1_u16; } else if n < 2_u64 { let c = 7_u32; give 2_u16; } else { give 3_u16; } " ++
  "match s { Dot() => { let d = 1_u8; } Rect(w: k, h: m) => { let z = k; } } " ++
  "for (i in 0_u64 .. n) { let t = rows^[i]; } " ++
  "let q = &p^.left; " ++
  "let l = rows^.len; " ++
  "return a; }"

def pickOf (t : String) : Inst := ⟨.decl rootMod "pick", [prim t], []⟩

/-- Whether a question about the types of `pick` at an actual holds. -/
def asks (t : String) (q : BodyTypes Ty → Bool) : Bool := (typesOf text (pickOf t) "pick").any q

def own (t : Ty) : Option (Ty × BindMode) := some (t, .own)
def ref (t : Ty) : Option (Ty × BindMode) := some (t, .ref)
def int (bits : Nat) : Ty := .int bits false

/-- The nodes of a production in the statement at a position. -/
def nodesAt (pos : SPos) (prod : String) : List Tree :=
  ((stmtAt (bodyOf text "pick") pos).elim [] Tree.own).filter (·.prod == prod)

/-- The answers for each node of a production at a position. -/
def answers (pos : SPos) (prod : String) (q : BodyTypes Ty → SPos → Tree → Option (Ty × BindMode)) :
    List (Option (Ty × BindMode)) :=
  match typesOf text (pickOf "u8") "pick" with
  | some bt => (nodesAt pos prod).map (q bt pos)
  | none => []

-- a parameter, at each instance's own actual
#guard asks "u8" fun bt => (bt.binding [] "p").any fun x =>
  x.2 == .ref && x.1 == .named (.program rootMod "Pair") [int 8] [] []
#guard asks "u16" fun bt => bt.binding [0] "a" == own (int 16)
#guard asks "u8" fun bt => bt.binding [0] "a" == own (int 8) && bt.binding [4] "q" == ref (int 8)
-- a value initializer's binding, and one inside the conditional after its `else`
#guard asks "u8" fun bt => bt.binding [1] "w" == own (int 16) && bt.binding [1, 1, 0, 0, 0] "c" == own (int 32)
-- an arm's binders stand at the arm's block, a counted loop's at its body
#guard asks "u8" fun bt => bt.binding [2, 1] "k" == own (int 16) && bt.binding [2, 1] "m" == own (int 64) &&
  bt.binding [2, 1, 0] "z" == own (int 16) && bt.binding [3, 0] "i" == own (int 64) && bt.binding [3, 0, 0] "t" == own (int 64)
-- a name at a position that does not declare it has no type
#guard asks "u8" fun bt => (bt.binding [1] "a").isNone && (bt.binding [2, 0] "k").isNone && (bt.binding [] "a").isNone &&
  (bt.binding [9] "a").isNone

-- each step of a place: the reference, its referent and the field
#guard (List.range 3).map (fun n => answers [0] "place" fun bt pos p => bt.place pos p n) ==
  let pair : Ty := .named (.program rootMod "Pair") [int 8] [] []
  [[ref pair], [own pair], [own (int 8)]]
-- the offset of a subscript is a place of its own
#guard answers [3, 0, 0] "place" (fun bt pos p => bt.place pos p 2) == [own (int 64), own (int 64)]
#guard answers [3, 0, 0] "atom" (fun bt pos a => bt.atom pos a) == [own (int 64), own (int 64)]
-- the condition of a value initializer, and of the conditional after its `else`
#guard answers [1] "expr" (fun bt pos e => bt.expr pos e) == [own Ty.bool]
#guard answers [1, 1, 0] "expr" (fun bt pos e => bt.expr pos e) == [own Ty.bool]
#guard answers [2, 1, 0] "expr" (fun bt pos e => bt.expr pos e) == [own (int 16)]
#guard answers [4] "expr" (fun bt pos e => bt.expr pos e) == [ref (int 8)]

-- the parts of the program's own types and of a window
#guard asks "u8" fun bt =>
  let pair : Ty := .named (.program rootMod "Pair") [int 8] [] []
  let shape : Ty := .named (.program rootMod "Shape") [] [] []
  bt.field pair "right" == some 1 && (bt.field pair "width").isNone && bt.variant shape "Rect" == some (1, ["w", "h"]) &&
    bt.payload shape "Rect" "h" == some (1, 1) && (bt.payload shape "Dot" "h").isNone && (bt.variant pair "Rect").isNone
-- a measure is a word of the value, also where the type fixes it, or the run's own
#guard asks "u8" fun bt =>
  let slots (cs : List CArg) : Ty := .named (.prelude "Slots") [int 64] cs []
  let array : Ty := .named (.prelude "Array") [int 64] [.lit 4] []
  (match bt.measure array "len" with | some (.word [i]) => i == Layout.len | _ => false) &&
  (bt.measure array "cap").isNone &&
  (match bt.measure (slots [.lit 4]) "cap" with | some (.word [i]) => i == Layout.cap | _ => false) &&
  (match bt.measure (slots [.lit 4]) "len" with | some (.word [i]) => i == Layout.len | _ => false) &&
  (match bt.measure (.run false (int 8)) "len" with | some .elements => true | _ => false) &&
  (bt.measure (int 64) "len").isNone && (bt.measure (slots [.lit 4]) "left").isNone

/-! A source whose trees stand elsewhere, with one name changed, has the types of
the text it was written from, and none where its spans lead to no node. -/

mutual
def movedTree : Tree → Tree
  | .leaf t => .leaf { t with start := t.start + 1000, stop := t.stop + 1000, text := if t.text == "rows" then "rows'" else t.text }
  | .node p ks => .node p (movedTrees ks)
def movedTrees : List Tree → List Tree
  | [] => []
  | t :: ts => movedTree t :: movedTrees ts
end

/-- The answers at a position for the moved trees through an origin. -/
def movedAnswers (origin : Nat → Nat → Option Site) (pos : SPos) (prod : String)
    (q : BodyTypes Ty → SPos → Tree → Option (Ty × BindMode)) : List (Option (Ty × BindMode)) :=
  match typesOf text (pickOf "u8") "pick" with
  | some bt =>
    let bt := bt.through Kernel.Modules.Fixtures.Forms.file (bodyOf text "pick") origin
    ((nodesAt pos prod).map movedTree).map (q bt pos)
  | none => []

def back (start stop : Nat) : Option Site := some ⟨Kernel.Modules.Fixtures.Forms.file, start - 1000, stop - 1000⟩

#guard [[0], [1], [2, 1, 0], [3, 0, 0], [4], [5]].all fun pos =>
  let place := fun (bt : BodyTypes Ty) pos p => bt.place pos p 2
  movedAnswers back pos "place" place == answers pos "place" place &&
  movedAnswers back pos "atom" (·.atom) == answers pos "atom" (·.atom) &&
  movedAnswers back pos "expr" (·.expr) == answers pos "expr" (·.expr)
#guard movedAnswers (fun a b => some ⟨Kernel.Modules.Fixtures.Forms.file, a, b⟩) [2, 1, 0] "expr" (·.expr) == [none]

-- an instance the program does not define, or whose actual reads as no type
#guard (typesOf text ⟨.decl rootMod "other", [], []⟩ "pick").isNone
#guard (typesOf text (pickOf "Unknown") "pick").isNone

end Kernel.ReadBodies.Fixtures
