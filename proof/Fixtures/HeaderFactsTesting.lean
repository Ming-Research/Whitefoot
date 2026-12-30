import Fixtures.DerivedObligationsTesting
import Fixtures.PartialWrites

/-!
# What the derivation keeps of an entering value at a loop's header [STATE-5]

A header's version holds the entering content but at the places a step of the
loop may change. An obligation about any other place follows from the entering
facts by DER-1 steps 1 and 2. Beside each obligation that does is one about a
changed place, which must not be derived.
-/

namespace HeaderFactsTesting

open Kernel RelProbe StateProbe
open DerivedObligations (lt at_)
open DerivedObligationsTesting (derived eq lo hi)

/-- The header of a loop that changes the places `writes`. -/
def headed (st : St) (writes : List (String × ChangedPlace)) : St :=
  header stSetting (fun _ _ => false) st { name := "L", writes }

/-! ## A field beside a changed one

`w.lo == 6, w.hi == 7` on entering. -/

namespace Fields

def before : St := stateAtEntry stSetting (sig [("w", .pair, false)] [.rel (eq (lo (n "w")) (lit 6)), .rel (eq (hi (n "w")) (lit 7))])
def after (c : ChangedPlace) : St := headed before [("w", c)]

#guard derived (after { path := [.field "lo"] }) (.rel (eq (hi (n "w")) (lit 7)))
#guard !derived (after { path := [.field "lo"] }) (.rel (eq (hi (n "w")) (lit 6)))
#guard !derived (after { path := [.field "lo"] }) (.rel (eq (lo (n "w")) (lit 6)))
-- Two changed places.
#guard !derived (headed before [("w", { path := [.field "lo"] }), ("w", { path := [.field "hi"] })])
  (.rel (eq (hi (n "w")) (lit 7)))
-- The whole root.
#guard !derived (after { path := [] }) (.rel (eq (hi (n "w")) (lit 7)))
-- A length changed below an unknown tail is a word of no pair.
#guard derived (after { path := [], word := some "len", above := some [] }) (.rel (eq (hi (n "w")) (lit 7)))
-- Any value at or below the root.
#guard !derived (after { path := [], above := some [] }) (.rel (eq (hi (n "w")) (lit 7)))

end Fields

/-! ## A field of every element

`i < len(ws), ws[i].lo == 6, ws[i].hi == 7, len(ws) == 9` on entering, with `j`
below the length too. A changed subscript stands for any offset, so no fact
about `i` and `j` tells two of them apart. -/

namespace Elements

def before : St := stateAtEntry stSetting (sig [("ws", .arr .pair, false), ("i", u64, false), ("j", u64, false)]
  [.rel (lt (n "i") (len (n "ws"))), .rel (lt (n "j") (len (n "ws"))), .rel (.cmp .ne (n "i") (n "j")),
   .rel (eq (lo (at_ "ws" "i")) (lit 6)), .rel (eq (hi (at_ "ws" "i")) (lit 7)), .rel (eq (len (n "ws")) (lit 9))])
def after (c : ChangedPlace) : St := headed before [("ws", c)]
def low : Stated := .rel (eq (lo (at_ "ws" "i")) (lit 6))
def high : Stated := .rel (eq (hi (at_ "ws" "i")) (lit 7))
def length : Stated := .rel (eq (len (n "ws")) (lit 9))

#guard derived (after { path := [.index "*", .field "lo"] }) high
#guard derived (after { path := [.index "*", .field "lo"] }) length
#guard !derived (after { path := [.index "*", .field "lo"] }) low
#guard !derived (after { path := [.index "j", .field "lo"] }) low
-- Whole elements: the length stays.
#guard derived (after { path := [.index "*"] }) length
#guard !derived (after { path := [.index "*"] }) high
-- The same field below an unknown tail, from the root and from the elements on.
#guard [[], [.index "*"]].all fun R =>
  let st := after { path := [.field "lo"], above := some R }
  derived st high && derived st length && !derived st low
-- The length is what a subscript is looked up by.
#guard !derived (after { path := [], word := some "len" }) length
#guard !derived (after { path := [], word := some "len" }) high
#guard !derived (after { path := [], word := some "len", above := some [] }) high

end Elements

/-! ## A measure's word, by the kind of the window [WIN-1]

A window stores its length, its capacity and, for a ring, its start in words.
Element `k` is slot `k` of a plain or a paged window, so finding it reads the
length, and a slot counted from the start of a ring, so finding it reads all
three. The page count is made from the length [MSR-1]. A loop that changes one
word keeps what does not read it. -/

namespace Windows

inductive Kind where
  | plain
  | ring
  | paged
  deriving DecidableEq

def wordAt : Kind → String → Option Nat
  | _, "len" => some Layout.len
  | _, "cap" => some Layout.cap
  | .ring, "head" => some Layout.head
  | _, _ => none
def word (w : Owned) (i : Nat) : Option Int :=
  match w.at? [i] with
  | some (.int _ _ z) => some z
  | _ => none
def measures : Kind → List String
  | .plain => ["len", "cap"]
  | .ring => ["len", "cap", "head"]
  | .paged => ["len", "cap", "pages.len"]
/-- What a lookup reads, by the kind. -/
def readsOf (k : Kind) (q : Option String) (m : String) : Bool :=
  match q with
  | none => m == "len" || (k == .ring && (m == "cap" || m == "head"))
  | some q => m == if q == "pages.len" then "len" else q

def rel (k : Kind) : RelSetting :=
  { RelProbe.setting with
    hasMeasure := fun t m => match t with
      | .arr _ => (measures k).contains m
      | _ => false
    measure := fun t m w => match t with
      | .arr _ =>
        if m == "pages.len" then if k == .paged then (word w Layout.len).map fun z => (z + 3) / 4 else none
        else (wordAt k m).bind (word w)
      | _ => none
    slot := fun t w z => match t with
      | .arr _ => do
        guard (0 ≤ z ∧ z < (← word w Layout.len))
        if k == .ring then return ((z + (← word w Layout.head)) % (← word w Layout.cap)).toNat else return z.toNat
      | _ => none }

/-- The setting in which a lookup may read what `reads` says. -/
def setting (k : Kind) (reads : Option String → String → Bool) : StateSetting :=
  { stSetting with
    listedLayout := fun _ => none
    toRelSetting := rel k
    measurePath := fun t _ m => match t with
      | .arr _ => (wordAt k m).map fun i => [i]
      | _ => none
    layoutSupport := fun t _ q => match t, q with
      | .arr _, .slot _ => if k == .ring then [[Layout.cap], [Layout.head]] else []
      | .arr _, .measure "pages.len" => [[Layout.len]]
      | _, _ => []
    lookupReads := fun _ => reads
    theoryContra := ObligationProblem.contra (rel k)
    theorySup := ObligationProblem.sup (rel k) }

/-! The laws of `StateLaws` on what a lookup reads, evaluated on windows of
each kind, and what they are for: a word that a lookup is said not to read may
hold any number, and the lookup finds what it did. -/

def window (es : List Int) (cap head : Int) : Owned :=
  .agg false 0 (Parts.ofList [some (u es.length), some (u cap), some (u head), some (projV es)])
def windows : List Owned := [window [] 4 0, window [5] 4 1, window [5, 6, 7] 4 3, window [1, 2, 3, 4, 5] 8 6]
def lawful (k : Kind) (reads : Option String → String → Bool) : Bool :=
  let σ := setting k reads
  let ty : σ.Ty := T.arr u64
  let lookups := none :: (measures k).map some
  (σ.element ty).isSome && !(σ.slotsPath ty).isEmpty && windows.all fun w =>
    lookups.all fun q => [-1, 0, 1, 2, 3, 4].all fun z =>
      let paths := layoutPaths σ ty w (.lookup z q)
      paths.all (pathsApart (σ.slotsPath ty)) &&
        (measures k).all fun m => match σ.measurePath ty w m with
          | none => true
          | some p => reads q m || paths.all (pathsApart p)
def steady (k : Kind) (reads : Option String → String → Bool) : Bool :=
  let σ := setting k reads
  let ty : σ.Ty := T.arr u64
  windows.all fun w => (measures k).all fun m => match σ.measurePath ty w m with
    | none => true
    | some p => [1, 2, 7].all fun c => match w.setAt p (some (u c)) with
      | none => false
      | some w' =>
        (reads none m || [0, 1, 2, 3].all fun z => σ.slot ty w z == σ.slot ty w' z) &&
          (measures k).all fun m' => reads (some m') m || σ.measure ty m' w == σ.measure ty m' w'

#guard [Kind.plain, .ring, .paged].all fun k => lawful k (readsOf k) && steady k (readsOf k)
#guard [Kind.plain, .ring, .paged].all fun k => lawful k fun _ _ => true
-- A ring said to find its elements as a plain window does.
#guard !lawful .ring (readsOf .plain) && !steady .ring (readsOf .plain)
-- A page count said not to read the length.
#guard !lawful .paged (fun q m => q.getD "len" == m) && !steady .paged (fun q m => q.getD "len" == m)

/-! `i < len(w), w[i] == 5, len(w) == 2, cap(w) == 4, head(w) == 1` and a page
count of 1 on entering, those that the kind has. -/

def facts (k : Kind) : List (String × Stated) :=
  ("element", .rel (eq (at_ "w" "i") (lit 5))) ::
    ([("len", 2), ("cap", 4), ("head", 1), ("pages.len", 1)].filter fun e => (measures k).contains e.1).map
      fun e => (e.1, .rel (eq (.measure (n "w") e.1) (lit e.2)))
def before (k : Kind) (reads : Option String → String → Bool) : State (setting k reads) :=
  stateAtEntry (setting k reads)
    { fn := "f", params := [("w", T.arr u64, false), ("i", u64, false)], ctx := {}
      contract := { params := ["w", "i"], result := "result", ensures := [],
                    requires := .rel (lt (n "i") (len (n "w"))) :: (facts k).map (·.2) } }
/-- The facts still derived at the header of a loop that changes the place. -/
def keptWith (k : Kind) (reads : Option String → String → Bool) (c : ChangedPlace) : List String :=
  let st := header (setting k reads) (fun _ _ => false) (before k reads) { name := "L", writes := [("w", c)] }
  ((facts k).filter fun e => derived st e.2).map (·.1)
def kept (k : Kind) : ChangedPlace → List String := keptWith k (readsOf k)
def measure (m : String) : ChangedPlace := { path := [], word := some m }
def elements : ChangedPlace := { path := [.index "*"] }

#guard [Kind.plain, .ring, .paged].all fun k =>
  (facts k).all (derived (before k (readsOf k)) ·.2) && kept k elements == measures k
#guard kept .plain (measure "cap") == ["element", "len"]
#guard kept .plain (measure "len") == ["cap"]
#guard kept .ring (measure "cap") == ["len", "head"]
#guard kept .ring (measure "head") == ["len", "cap"]
#guard kept .ring (measure "len") == ["cap", "head"]
#guard kept .paged (measure "cap") == ["element", "len", "pages.len"]
#guard kept .paged (measure "len") == ["cap"]
-- Below an unknown tail the window is not known, so any measure may be read.
#guard kept .plain { measure "cap" with above := some [] } == []
-- A setting that does not say what a lookup reads keeps no more.
#guard [Kind.plain, .ring, .paged].all fun k => (measures k).all fun m =>
  (keptWith k (fun _ _ => true) (measure m)).all (kept k (measure m)).contains
#guard keptWith .plain (fun _ _ => true) (measure "cap") == []
#guard keptWith .plain (fun _ _ => true) elements == ["len", "cap"]

end Windows

/-! ## A type that stores measures and has no elements

A `KeySet` stores its number of keys and their bytes in words, and has no part
a subscript selects [TYPE-12]. A loop that changes one of the two words keeps
the other. -/

namespace NoElements

def rel : RelSetting :=
  { RelProbe.setting with
    element := fun (t : T) => if t == T.wordStorage then none else tElement t
    hasMeasure := fun (t : T) m => t == T.wordStorage && (m == "len" || m == "bytes")
    measure := fun t m w => match t, m with
      | .wordStorage, "len" => Windows.word w 0
      | .wordStorage, "bytes" => Windows.word w 1
      | _, _ => none
    slot := fun _ _ _ => none }
def setting : StateSetting :=
  { stSetting with
    listedLayout := fun _ => none
    toRelSetting := rel
    measurePath := fun t _ m => match t, m with
      | .wordStorage, "len" => some [0]
      | .wordStorage, "bytes" => some [1]
      | _, _ => none
    lookupReads := fun _ k m => k.getD "len" == m
    theoryContra := ObligationProblem.contra rel
    theorySup := ObligationProblem.sup rel }

def before : State setting :=
  stateAtEntry setting
    { fn := "f", params := [("ks", T.wordStorage, false)], ctx := {}
      contract := { params := ["ks"], result := "result", ensures := [],
                    requires := [.rel (eq (.measure (n "ks") "len") (lit 2)), .rel (eq (.measure (n "ks") "bytes") (lit 37))] } }
def after (m : String) : State setting :=
  header setting (fun _ _ => false) before { name := "L", writes := [("ks", { path := [], word := some m })] }
#guard derived (after "bytes") (.rel (eq (.measure (n "ks") "len") (lit 2)))
#guard !derived (after "bytes") (.rel (eq (.measure (n "ks") "bytes") (lit 37)))
#guard derived (after "len") (.rel (eq (.measure (n "ks") "bytes") (lit 37)))
#guard !derived (after "len") (.rel (eq (.measure (n "ks") "len") (lit 2)))

/-- Two keys, 37 bytes, a capacity of 5, and the data of the keys, whose first
word is where a window has its slots. -/
def keys : Owned := .agg true 0 (Parts.ofList ([2, 37, 5, 0, 2].map fun z => some (u z)))
-- The word changes alone: no slot sequence lies beside it.
#guard ["len", "bytes"].all fun m =>
  let c : ChangedPlace := { path := [], word := some m }
  let ty : setting.Ty := T.wordStorage
  c.partsFrom setting false keys ty == [[if m == "len" then 0 else 1]] && (c.roomsFrom setting false keys ty).isEmpty

end NoElements

/-! ## `tests/programs/heap_run.wf`

The loop calls `place_back(window: &built.inner, ..)`, which changes the
window's length and elements and keeps its capacity [OP-17]. The call needs
`len < cap`, which follows from the loop's invariant `len == at` and from the
capacity of 4 the cell was made with. -/

#eval show IO Unit from do
  let text ← IO.FS.readFile "../tests/programs/heap_run.wf"
  let some src := PartialWrites.sourceOf text | throw (IO.userError "heap_run.wf has no source here")
  let c := Kernel.srcCode PartialWrites.prm (PartialWrites.sp src) src
  let word (m : String) : Term := .measure (.field (n "built") "inner") m
  let room : Stated := .rel (lt (word "len") (word "cap"))
  let is (m : String) (k : Int) : Stated := .rel (eq (word m) (lit k))
  let bodies := (statesOf c PartialWrites.derives).filter fun (p, _) =>
    p.fn == "main" && p.pos == [1, 0, 0] && p.phase == 0 && p.tag == ""
  let bad := bodies.flatMap fun (_, st) =>
    (if derived st (is "cap" 4) then [] else ["the capacity 4 is not derived"]) ++
    (if derived st room then [] else ["len < cap is not derived"]) ++
    (if derived st (is "cap" 5) then ["the capacity 5 is derived"] else []) ++
    (if derived st (is "len" 0) then ["the length 0 is derived"] else [])
  unless bodies.length == 1 && bad.isEmpty do
    throw (IO.userError s!"the body of heap_run.wf, {bodies.length} states: {bad}")

end HeaderFactsTesting
