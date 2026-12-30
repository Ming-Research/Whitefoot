import Fixtures.StateCounterexamples
import Fixtures.DeclaredPlaces

/-!
# Where a reference no binding holds may be used, by the specification

`EndedTemporaries.lean` judges lists of acts after one kind of write. Here the same
question is put to `SymCode.formedAt`, which acceptance asks of each point, on each kind of
edge a point has and after each kind of act that ends a reference.

What is expected is read off the specification. A reference ends as a proper prefix of its path is
written, as its target or an ancestor is moved, and as its root leaves scope, and one
that has ended is not used [REF-2]. An ordinary use, a second reference formed after
the write, an exchange that writes its other place first [OP-11] and an in-place update
through a run [OP-12] are uses of live ones.
-/

namespace EndedTemporariesTesting

open Kernel RelProbe StateProbe StateCounter

/-! ## The edges of a code -/

/-- `f(x: &Array)` writes `x^`, and what it calls writes nothing. -/
def σ : StateSetting := { cx with rowWrites := fun f => if f == "f" then [("x", { path := [] })] else [] }

def arrTy : T := T.ref (T.arr u64)

def sig : EntrySig σ :=
  { fn := "f", params := ([("x", arrTy, true)] : List (String × T × Bool)),
    ctx := { params := ([("x", arrTy)] : List (String × T)) },
    contract := { params := ["x"], result := "result", requires := [], ensures := [] } }

/-- A call that takes nothing and gives an integer. -/
def call : CallInfo σ :=
  { callee := "g", values := [], contract := { params := [], result := "made", requires := [], ensures := [] },
    result := "got", resultTy := u64, site := "call" }

/-- A loop that writes `x^`. -/
def loop : HeaderInfo := { name := "L", writes := [("x^", { path := [] })] }

def always : LocalInvariant := { name := "always", rel := .cmp .eq (lit 0) (lit 0), certificate := none }

/-- The edge that has the acts judged. -/
inductive Edge where
  | step | join | intoLoop | backedge | beforeCall | afterCall | invariant
  deriving Repr, DecidableEq

def Edge.all : List Edge := [.step, .join, .intoLoop, .backedge, .beforeCall, .afterCall, .invariant]

/-- The acts, then the end of each binding they make and leave in scope: every way to a
join has the roots the join has. -/
def ended (acts : List (Act σ)) : List (Act σ) :=
  let left := acts.filterMap fun
    | .leave root => some root
    | _ => none
  acts ++ acts.filterMap fun
    | .declare _ root _ _ => if left.contains root then none else some (.leave root)
    | _ => none

/-- A code whose point 3 has the edge with the acts. -/
structure Graph where
  edge : Edge
  acts : List (Act σ)

instance : SymCode Graph Nat σ where
  into g
    | 0 => .entry sig
    | 1 => .step 0 []
    | 3 => match g.edge with
      | .step => .step 0 g.acts
      | .join => .join "J" 0 [(0, ended g.acts), (1, [])]
      | .intoLoop => .header 0 g.acts loop
      | .backedge => .header 0 [] loop
      | .beforeCall => .continuation 0 g.acts call []
      | .afterCall => .continuation 0 [] call g.acts
      | .invariant => .invariant 0 g.acts always "always"
    | _ => .step 3 []
  order _ := [0, 1, 3, 4]
  nextInputs g p := if g.edge == .backedge && p == 3 then [(4, g.acts)] else []

/-- Whether each point's transfer is formed. -/
def formed (edge : Edge) (acts : List (Act σ)) : Bool :=
  let g : Graph := { edge, acts }
  [0, 1, 3, 4].all fun p => SymCode.formedAt g (fun _ _ => false) (stateAt g fun _ _ => false) p

def values : List (Act σ) :=
  [.lit "z" (arrV [5, 6]) (T.arr u64), .lit "i" (u 0) u64, .lit "j" (u 1) u64, .lit "w" (u 9) u64]

/-- `set x^ = z;`, and references to `x^`, to its first element and to a run of it. -/
def replaced : Act σ := .write "x^" [] (.value "z") "x1"
def whole : Act σ := .form "a" "x^" [] arrTy none
def element : Act σ := .form "b" "x^" [.index "i"] (T.ref u64) none
def run : Act σ := .formRange "run" "size" "x^" [] arrTy (.interval .contiguous "i" "j" none) (lit 1)
/-- `let q = r;`, `r` naming a reference value. -/
def bind (r : String) : Act σ := .declare "q" "q" r "q1"

/-- The edges on which the acts are not formed. -/
def refused (acts : List (Act σ)) : List Edge := Edge.all.filter fun e => !formed e (values ++ acts)

#guard refused [] == []
-- The array is replaced between the making of the reference and its binding.
#guard refused [element, replaced, bind "b"] == Edge.all
-- Bound first, or made after it.
#guard refused [element, bind "b", replaced] == []
#guard refused [replaced, element, bind "b"] == []

/-! ## What ends one -/

/-- `let k = w;`, and `&k`. -/
def kept : Act σ := .declare "k" "k" "w" "k1"
def toKept : Act σ := .form "b" "k" [] (T.ref u64) none

-- Its root leaves scope, or is moved.
#guard refused [kept, toKept, .leave "k", bind "b"] == Edge.all
#guard refused [kept, toKept, bind "b", .leave "k"] == []
#guard refused [kept, toKept, .write "k" [] .consumed "k2", bind "b"] == Edge.all
#guard refused [kept, toKept, bind "b", .write "k" [] .consumed "k2"] == []
-- What it lies in is replaced through another reference.
#guard refused [whole, element, .through "a" [] (.value "z") "x1", bind "b"] == Edge.all
#guard refused [whole, element, bind "b", .through "a" [] (.value "z") "x1"] == []

/-! ## What makes one -/

/-- Each way an edge comes by a reference value: the acts, with the value's name. -/
def made : List (List (Act σ) × String) := [
  ([element], "b"),
  ([run], "run"),
  ([whole, .refPart "p" "a" [.index "i"] (T.ref u64)], "p"),
  ([run, .slice "s" "count" "run" .contiguous "i" "j" arrTy (lit 1)], "s"),
  ([element, .declare "r" "r" "b" "r1", .read "c" "r" []], "c")]

#guard made.all fun (acts, name) => refused (acts ++ [replaced, bind name]) == Edge.all
#guard made.all fun (acts, name) => refused (acts ++ [bind name, replaced]) == []
-- Assigned to a variable that has a reference already.
def again : List (Act σ) := [element, bind "b", .form "b2" "x^" [.index "j"] (T.ref u64) none]
#guard refused (again ++ [replaced, .write "q" [] (.value "b2") "q2"]) == Edge.all
#guard refused (again ++ [.write "q" [] (.value "b2") "q2", replaced]) == []

/-! ## What a reference may be put in

A write that puts a reference in a binding is one of the binding, so the reference would end
as it was put there if it referred into it. No program of the specification writes one: a reference
variable holds no storage a reference is formed to, and its type has no parts [REF-1]. Each
such write is also one of a value that is not of its binding's type, so the condition is
asked for here by itself. -/

/-- Whether the condition on what a reference is put in holds of an act after others. -/
def placedWhole (acts : List (Act σ)) (act : Act σ) : Option Bool :=
  (stateAt { edge := .step, acts := [] : Graph } (fun _ _ => false) 0).map fun st => (st.applyAll (values ++ acts)).bindsWhole act

#guard placedWhole [kept, toKept] (.write "k" [] (.value "b") "k2") == some false
#guard placedWhole [kept, toKept, .form "h" "x^" [.index "i"] (T.ref u64) none, bind "h"] (.write "q" [] (.value "b") "q2") == some true
-- The state of a shared object, whose root an atomic statement names `k^`, takes a value
-- and no reference.
#guard placedWhole [element] (.write "k^" [] (.value "b") "k2") == some false
#guard placedWhole [element] (.write "k^" [] (.value "w") "k2") == some true
#guard placedWhole [element] (.write "k" [] (.value "b") "k2") == some true
-- A parameter is given a run of what it refers to, or that again.
#guard placedWhole [run] (.write "x" [] (.value "run") "x1") == some true
#guard placedWhole [whole] (.write "x" [] (.value "a") "x1") == some true

/-! ## What a point's state has -/

-- The referent of `x` is read at the place `x` was given, so no point has a state without it.
#guard !formed .step (values ++ [.leave "x"])
#guard formed .step (values ++ [kept, .leave "k"])

/-! ## Before a start

No edge into a point has the acts that evaluate what a started call is given, so
`unformedCalls` asks the same of them, and so does the check of the conformance cases
(`SrcCode.premiseProblems`). -/

/-- A code with one point, which starts `call` after the acts. -/
def started (acts : List (Act σ)) : SrcCode σ :=
  { table := [({ fn := "f", pos := [0] }, .entry sig)], nexts := [], order := [{ fn := "f", pos := [0] }], arrivals := [],
    starts := [({ fn := "f", pos := [0] }, values ++ acts, call)] }

/-- How many calls are not formed, and how many premises of the code fail. -/
def startProblems (acts : List (Act σ)) : Nat × Nat :=
  let c := started acts
  let states := statesOf c fun _ _ => false
  ((unformedCalls c states).length, (c.premiseProblems (fun _ _ => false) fun q => states.lookup q).1.length)

#guard startProblems [element, bind "b", replaced] == (0, 0)
#guard startProblems [element, replaced, bind "b"] == (1, 1)

/-! ## Uses the specification accepts -/

-- An exchange writes one place, then the other through the run its operand formed [OP-11].
#guard refused [run, .write "x^" [.index "j"] (.value "w") "x1", .through "run" [.index "i"] (.value "w") "x2"] == []
-- An in-place update writes its result through a run formed before the call [OP-12]: here
-- the one the edge before the call would form is formed again after it.
#guard refused [run, .through "run" [.index "i"] (.value "w") "x1", element, bind "b"] == []

/-! ## Programs of the specification

Each uses a reference in the statement that makes it, or binds it as a block, an arm or
a loop's turn ends. Each transfer of its code is formed. No conformance case the model
runs has a write through a run that no variable holds. -/

open Fixture DeclaredPlaces

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

/-- A program over `v`, which holds 1, 7 and 2, and what its bindings hold. -/
private structure Trial where
  what : String
  decls : String := ""
  body : List String
  holds : List (String × SPos × Int)

private def Trial.failures (t : Trial) : List String :=
  let text := program t.decls ((["let v = array_filled::<u64, 3>(value: 1_u64);", "set v[1_u64] = 7_u64;", "set v[2_u64] = 2_u64;"] ++
    t.body).map ("  " ++ ·))
  problems t.what text ++ unfinished t.what text ++ t.holds.filterMap fun (x, pos, n) =>
    if endHolds text x pos n then none else some s!"{t.what}: {x} never holds {n}"

private def reads := ["let a = v[0_u64];", "let b = v[1_u64];", "let c = v[2_u64];", "let e = c;"]
private def readsAfter := ["let x = v[0_u64];", "let y = v[1_u64];", "let z = v[2_u64];", "let e = z;"]
/-- What `reads` holds, from the statement `i`. -/
private def held (i : Nat) (a b c : Int) : List (String × SPos × Int) := [("a", [i], a), ("b", [i + 1], b), ("c", [i + 2], c)]

private def bumpDecl := fnText "bumped(current: u64) -> made: u64 pure" ["return current +wrap 1_u64;"]
private def markDecl := fnText "mark(part: &[u64]) -> made: unit writes(part)" ["set part^[0_u64] = 9_u64;", "return unit;"]

private def narrowDecl (body : List String) := fnText "narrow(part: &[u64]) -> made: unit writes(part)"
  (body ++ ["set part^[0_u64] = 9_u64;", "return unit;"])
private def tradeDecl := fnText "trade(a: &u64, b: &u64) -> made: unit writes(a), writes(b)"
  ["let t = a;", "set a = b;", "set b = t;", "set a^ = 8_u64;", "set b^ = 9_u64;", "return unit;"]

private def trials : List Trial := [
  { what := "a run given a run of itself, twice", holds := held 7 1 7 9
    body := ["let r = &v[0_u64..3_u64];", "set r = &r^[1_u64..3_u64];", "set r = &r^[1_u64..2_u64];", "set r^[0_u64] = 9_u64;"] ++ reads },
  { what := "a parameter given a run of itself, twice", holds := held 4 1 7 9
    decls := narrowDecl ["set part = &part^[1_u64..3_u64];", "set part = &part^[1_u64..2_u64];"]
    body := ["narrow(part: &v[0_u64..3_u64]);"] ++ reads },
  { what := "a parameter given a run of itself in a loop", holds := held 4 1 7 9
    decls := narrowDecl ["for (i in 0_u64..2_u64) {", "  set part = &part^[1_u64..part^.len];", "}"]
    body := ["narrow(part: &v[0_u64..3_u64]);"] ++ reads },
  { what := "two references that trade places", holds := [("x", [10], 9), ("y", [11], 8), ("z", [12], 2)]
    body := ["let a = &v[0_u64];", "let b = &v[1_u64];", "let t = a;", "set a = b;", "set b = t;"] ++
      ["set a^ = 8_u64;", "set b^ = 9_u64;"] ++ readsAfter },
  { what := "two parameters that trade places", decls := tradeDecl, holds := held 4 9 8 2
    body := ["trade(a: &v[0_u64], b: &v[1_u64]);"] ++ reads },
  { what := "an exchange with an element of a run", holds := held 4 7 1 2
    body := ["swap(first: &v[0_u64], second: &v[1_u64..3_u64][0_u64]);"] ++ reads },
  { what := "an exchange of an element of a run", holds := held 4 7 1 2
    body := ["swap(first: &v[1_u64..3_u64][0_u64], second: &v[0_u64]);"] ++ reads },
  { what := "an exchange of elements of two runs", holds := held 4 2 7 1
    body := ["swap(first: &v[0_u64..1_u64][0_u64], second: &v[1_u64..3_u64][1_u64]);"] ++ reads },
  { what := "an exchange of elements of runs at bindings, in a loop", holds := held 5 2 7 1
    body := ["let k = 1_u64;", "for (i in 0_u64..3_u64) {", "  swap(first: &v[0_u64..k][0_u64], second: &v[k..3_u64][k]);", "}"] ++ reads },
  { what := "an element of a run updated in place", decls := bumpDecl, holds := held 4 1 8 2
    body := ["set v[1_u64..3_u64][0_u64] = bumped(current: v[1_u64..3_u64][0_u64]);"] ++ reads },
  { what := "an element of a run set from one of another", holds := held 4 1 2 2
    body := ["set v[0_u64..2_u64][1_u64] = v[1_u64..3_u64][1_u64];"] ++ reads },
  { what := "a reference delivered past the block's own bindings", holds := held 6 1 9 2
    body := ["let r = if v[0_u64] == 1_u64 {", "  let t = 1_u64;", "  let s = t;", "  give &v[s];", "} else {", "  give &v[0_u64];", "}",
      "set r^ = 9_u64;", "let d = r^;"] ++ reads.take 3 ++ ["let e = d;"] },
  { what := "a run delivered past the block's own bindings and passed", decls := markDecl, holds := held 5 1 7 9
    body := ["let r = if v[0_u64] == 1_u64 {", "  let t = 2_u64;", "  give &v[t..3_u64];", "} else {", "  give &v[0_u64..1_u64];", "}",
      "mark(part: r);"] ++ reads },
  { what := "a reference bound again as a loop's turn ends", holds := held 6 9 9 9
    body := ["let r = &v[0_u64];", "for (i in 0_u64..3_u64) {", "  let t = i;", "  set r = &v[t];", "  set r^ = 9_u64;", "  set r = &v[t];", "}",
      "let d = 0_u64;"] ++ reads },
  { what := "two payloads bound through a reference", decls := choiceDecl, holds := held 6 5 4 2
    body := ["let m = Taken(amount: 5_u64, spare: 4_u64);", "let h = &m;", "match h^ {", "  Missing() => {", "  }",
      "  Taken(amount: p, spare: q) => {", "    set v[0_u64] = p^;", "    set v[1_u64] = q^;", "  }", "}"] ++ reads }]

#eval show IO Unit from do
  let bad := trials.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

/-- A run of an element of a run no variable holds, with a reference made for the element
between the two [REF-4]: its code alone. -/
private def nested := program "" (["let v = array_filled::<u64, 3>(value: 1_u64);",
  "let grid = array_filled::<Array<u64, 3>, 2>(value: v);", "let tail = &grid[0_u64..2_u64][1_u64][1_u64..3_u64];", "let e = 1_u64;"].map ("  " ++ ·))
#eval show IO Unit from do
  let bad := unfinished "a run below a run" nested
  unless bad.isEmpty do throw (IO.userError (" | ".intercalate bad))

/-! ## The elements a run may have [REF-4] -/

def runOf (es : List Place) : Option Held := some (.range (pl "obj").run es [])

/-- The slots of an array are elements of a run of it. -/
theorem slots_taken : TakesSlots σ (some (T.arr u64)) (some arrTy)
    (runOf [(pl "obj").below [Layout.slots, 0], (pl "obj").below [Layout.slots, 1]]) :=
  ⟨T.arr u64, u64, _, _, _, rfl, rfl, rfl, rfl, fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨0, rfl⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact ⟨1, rfl⟩
      · cases he⟩

/-- The word of its length, which is an integer as they are, is none. -/
theorem word_not_taken : ¬ TakesSlots σ (some (T.arr u64)) (some arrTy) (runOf [(pl "obj").below [Layout.len]]) := by
  rintro ⟨ty, _, b, es, ks, base, _, _, run, slots⟩
  cases run
  cases base
  obtain ⟨k, same⟩ := slots _ (.head _)
  exact absurd (show (1 : Nat) = 2 from congrArg (fun p : Place => p.path.length) same) (by decide)

end EndedTemporariesTesting
