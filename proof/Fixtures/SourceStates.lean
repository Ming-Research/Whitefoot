import Std.Data.HashMap
import Fixtures.FragmentRelations
import Fixtures.IntervalTheory

/-!
# The fragment's states over part L2's rows, by part L8's rules

A symbolic code (`SymCode`) for a source read from its derivation tree,
beside the construct table's rows of `Whitefoot/Rows.lean`, so that
`Runs.lean` can decide STATE-1 at every arrival of the runs of the older
model's fragment. Its points are the rows' points (`SourcePt`), and its
edges are the edges `sourceRowWith` takes, production by production: a
`let` binding a value or a call's result, a `set` of a binding or of an
element, its value a call's result at phase 1, an expression statement, a
`return` whose operand is a call, a conditional's two edges, at phase 1 when
its condition is a call, an ordinary loop's entry, `break` and `continue`.
Each edge becomes part L8's acts in the order the row makes its steps
(`withExpr`, `withAtom`, `withSteps`): a literal, a read of a binding or of an
element, its offset first, an operation row by the name the row gives it
with the type arguments a call writes, a construction without fields, a
binding's coming to exist, a write, a consuming read, a branch's edge, and a
call with its continuation. A loop's header, an invariant statement and a
join are points of their own, which the machine's walk passes without a
step (`Passed`). Every point's state is then `statesOf`'s, computed by the
library's rules (`stateAtEntry`, `State.perform`, `join`, `header`,
`callContinuation`, `State.localInvariant`).

The setting extends part L7's `fragmentSetting` with what chapter 11 reads:
the ranges of the fragment's integer types, the provisional rows'
(`Provisional.lean`) values as the rows' Result values, the exact `+` and
`-` rows' result facts, the comparison rows, the truth rows, and the stand-in
theory step and derivation of `IntervalTheory.lean`.

This stands in for the library's symbolic code over part L2's `Source`, with
part L5's operation rows, which the part that gives that code replaces,
proving its steps faithful to the rows (the construct table's half of
`Describes`). A construct the fragment's cases do not use (a counted loop, a
match, a value initializer, a delivery, a propagation, a result list, a
destructuring, a field place, a borrow, a construction with fields) has no
edge here, so a run that reached one would fail at an arrival with no edge of
the symbolic code. The fragment has one strand and no references, so no
version here is written through a reference or by a call's effect row, and
no header has a binder; `Runs.lean` reports such kinds as zero.
-/

namespace Fixture

open Kernel

/-! ## The setting -/

/-- An integer type's least and greatest value. -/
def srcRange : Whitefoot.Ty → Option (Int × Int)
  | .int t =>
    if t.signed then some (-((2 : Int) ^ (t.bits - 1)), (2 : Int) ^ (t.bits - 1) - 1)
    else some (0, (2 : Int) ^ t.bits - 1)
  | _ => none

/-- Whether a value is a value of a type. -/
def srcTyped : Owned → Whitefoot.Ty → Bool
  | .int b s z, .int t =>
    b == t.bits && s == t.signed &&
      match srcRange (.int t) with
      | some (lo, hi) => decide (lo ≤ z) && decide (z ≤ hi)
      | none => false
  | .agg false k .nil, .bool => decide (k ≤ 1)
  | .unit, .unit => true
  | .agg _ _ ps, .array _ n => ps.length == n
  | _, .named _ => true
  | _, _ => false

/-- An array's `len` is its length, a constant measure. -/
def srcMeasureFacts : Whitefoot.Ty → String → Term → Term → List Rel
  | .array _ n, "len", _, res => [.cmp .eq res (.lit 64 false n)]
  | _, _, _, _ => []

/-- The name a symbolic act gives an operation row: the row's spelling or
name, then the type arguments its call writes, if any. -/
def rowKey (row : String) (targs : List String) : String := " ".intercalate (row :: targs)

/-- An operation row's Result value at machine values: the provisional row
of the name and type arguments `rowKey` joined. -/
def rowApply (r : String) (ws : List Owned) : Option Owned :=
  match r.splitOn " " with
  | row :: targs => (operation row targs ws).toOption
  | [] => none

/-- The comparison a row spells. -/
def rowCmpOf : String → Option Cmp
  | "==" => some .eq
  | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

/-- The truth row a row names. -/
def rowTruthOf : String → Option TruthRow
  | "band" => some .band
  | "bor" => some .bor
  | "bxor" => some .bxor
  | "bnot" => some .bnot
  | _ => none

/-- A row's result facts: the exact `+` and `-` give that the result is the
sum or the difference. -/
def rowFactsOf : String → List Term → Term → List Rel
  | "+", [a, b], r => [.cmp .eq r (.add a b)]
  | "-", [a, b], r => [.cmp .eq r (.sub a b)]
  | _, _, _ => []

/-- What chapter 11 reads of the fragment, beside part L7's `fragmentSetting`. -/
def sourceStateSetting : StateSetting :=
  { toRelSetting := fragmentSetting
    truth := Whitefoot.Ty.bool
    typed := srcTyped
    range := srcRange
    rowCmp := rowCmpOf
    rowTruth := rowTruthOf
    rowFacts := rowFactsOf
    apply := rowApply
    measureFacts := srcMeasureFacts
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun _ => []
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := IntervalTheory.contra fragmentSetting
    theorySup := IntervalTheory.sup fragmentSetting }

abbrev SrcState := State sourceStateSetting
abbrev SrcAct := Act sourceStateSetting

/-- The stand-in derivation. -/
def srcDerives : SrcState → Obligation → Bool := IntervalTheory.derives sourceStateSetting

/-! ## Acts -/

/-- The type of a literal's value. -/
def litTy : Owned → Option Whitefoot.Ty
  | .int bits signed _ => some (oldInt bits signed)
  | .unit => some .unit
  | _ => none

mutual
/-- The acts that put an atom's value in the state, named `name`, with the
value's name: a literal; a place's read; a `move`'s read, which then leaves
its place without a value. -/
def atomActs (scope : List (String × String)) (name : String) : Nat → Tree → Option (List SrcAct × String)
  | 0, _ => none
  | fuel + 1, a =>
    match a.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok v => (litTy v).map fun ty => ([.lit name v ty], name)
      | .error _ => none
    | [.node "borrow_expr" _] => none
    | [.leaf _, p] =>
      (placeActs scope name fuel p).map fun (as, r, path) =>
        (as ++ [.read name r path, .write r path .consumed (name ++ " consumed")], name)
    | [p] => (placeActs scope name fuel p).map fun (as, r, path) => (as ++ [.read name r path], name)
    | _ => none

/-- The acts that evaluate a place's subscript offsets, with its root and
its path. -/
def placeActs (scope : List (String × String)) (name : String) : Nat → Tree →
    Option (List SrcAct × String × SPath)
  | 0, _ => none
  | fuel + 1, p =>
    match p.kids with
    | .node "pbase" [.leaf x] :: steps =>
      (List.lookup x.text scope).bind fun r =>
        (stepsActs scope name fuel 0 steps).map fun (as, path) => (as, r, path)
    | _ => none

/-- The acts of a place's steps from the `j`th: each a subscript, whose
offset is an atom. -/
def stepsActs (scope : List (String × String)) (name : String) : Nat → Nat → List Tree →
    Option (List SrcAct × SPath)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | fuel + 1, j, s :: rest =>
    match s.kids with
    | .leaf o :: a :: more =>
      if o.text == "[" && a.prod == "atom" && !hasNode more "range_tail" then
        match atomActs scope s!"{name} offset {j}" fuel a, stepsActs scope name fuel (j + 1) rest with
        | some (as, i), some (bs, path) => some (as ++ bs, SStep.index i :: path)
        | _, _ => none
      else none
    | _ => none
end

/-- Each single-result function of the source with its result's type. -/
def resultsOf (fis : List FnInfo) : List (String × Whitefoot.Ty) :=
  fis.filterMap fun fi =>
    match fi.results with
    | [(_, ty)] => some (fi.fn.name, ty)
    | _ => none

/-- The acts that put an expression's value in the state, named `name`, with
the value's name, in the order `withExpr` makes its steps: an atom; an infix
operation over its two atoms; a truth application or an operation row's
call over its atoms by position; a construction without fields. -/
def exprActs (src : Source) (fis : List FnInfo) (scope : List (String × String))
    (tys : List (String × Whitefoot.Ty)) (fuel : Nat) (name : String) (e : Tree) : Option (List SrcAct × String) :=
  let spelled := fun (n : Tree) => String.join (n.tokens.map (·.text))
  let operands := fun (as : List Tree) =>
    (as.zipIdx).mapM fun (a, i) => atomActs scope s!"{name} operand {i}" fuel a
  match e.kids with
  | [a, .node "infix_tail" [op, b]] => do
    let (as, x) ← atomActs scope s!"{name} lhs" fuel a
    let (bs, y) ← atomActs scope s!"{name} rhs" fuel b
    let ty ← exprTy src (resultsOf fis) tys e
    pure (as ++ bs ++ [.row name (spelled op) [x, y] ty], name)
  | [.node "atom" ak] => atomActs scope name fuel (.node "atom" ak)
  | [.node "truth_apply" (row :: rest)] => do
    let parts ← operands (rest.filter (·.prod == "atom"))
    pure (parts.flatMap (·.1) ++ [.row name (spelled row) (parts.map (·.2)) Whitefoot.Ty.bool], name)
  | [.node "call" ck] =>
    match resolveCall params src (.node "call" ck) with
    | .operation row => do
      let parts ← operands ((callArgs ck).map (·.2))
      let ty ← exprTy src (resultsOf fis) tys e
      pure (parts.flatMap (·.1) ++ [.row name (rowKey row (callTargs ck)) (parts.map (·.2)) ty], name)
    | .construction tag [] => do
      let ty ← exprTy src (resultsOf fis) tys e
      pure ([.lit name (Owned.agg false tag (Parts.ofList [])) ty], name)
    | _ => none
  | _ => none

/-- The write a `set` target makes of the value `v`. -/
def targetActs (scope : List (String × String)) (fuel : Nat) (name v : String) (p : Tree) : Option (List SrcAct) :=
  (placeActs scope name fuel p).map fun (as, r, path) => as ++ [.write r path (.value v) name]

/-- A function's contract as a call reads it: its requirements and its
postconditions with their measures read, a routed postcondition left out. -/
def contractOfFn (fi : FnInfo) : Contract :=
  let ws := fnRelations fi
  { params := fi.fn.params, result := fi.fn.results.headD "",
    requires := (ws.filter fun w => w.place == PlaceKind.requirement).filterMap (·.resolved),
    ensures := (ws.filter fun w => w.place == PlaceKind.postcondition).filterMap fun w =>
      w.resolved.map fun s => ({ route := none, body := s } : Ensures) }

/-- What a function's entry is given. -/
def sigOfFn (fi : FnInfo) : EntrySig sourceStateSetting :=
  { fn := fi.fn.name, params := fi.params.map fun (x, ty) => (x, ty, false), contract := contractOfFn fi, ctx := {} }

/-! ## Edges -/

/-- A call an edge makes: what the call is given, and the acts that take
its result. -/
structure SrcCallSite where
  info : CallInfo sourceStateSetting
  after : List SrcAct

/-- An edge of a row: from a point to the point it goes to, with what the
walk to it passes, its acts, the call it makes, and which way a branch
went. -/
structure SrcEdge where
  src : SourcePt
  k : Nat
  dst : SourcePt
  passed : List Passed
  acts : List SrcAct
  call : Option SrcCallSite := none
  branch : Option Bool := none

/-- The edges of a point's row, as `sourceRowWith` makes its steps. -/
def srcEdgesOf (src : Source) (fis : List FnInfo) (fi : FnInfo) (pt : SourcePt) : List SrcEdge :=
  let f := fi.fn
  match stmtAt f.body pt.pos with
  | none => []
  | some s0 =>
    let s := s0.stmt
    let scope := scopeAt f pt.pos
    let tys := fi.scopeTys pt.pos
    let fuel := s.tokens.length * 4 + 8
    let nm := fun (tag : String) => s!"{pt.pos}.{pt.phase} {tag}"
    let nm0 := fun (tag : String) => s!"{pt.pos}.0 {tag}"
    let next := followingWith f.body pt.pos
    let edge : Nat → Option Arrival → List SrcAct → Option SrcCallSite → Option Bool → List SrcEdge :=
      fun k q acts call b =>
        q.toList.map fun ((pos, phase), passed) =>
          ({ src := pt, k, dst := { fn := pt.fn, pos, phase }, passed, acts, call, branch := b } : SrcEdge)
    let again : Option Arrival := some ((pt.pos, 1), [])
    let expr? := fun (n : Tree) => n.kids.find? (·.prod == "expr")
    -- The call of `g` with its named arguments: the acts that evaluate
    -- them, and the call site, whose result is named at phase 0.
    let callSite : SourceFn → List (String × Tree) → List SrcAct → Option (List SrcAct × SrcCallSite) :=
      fun g as after =>
        let parts? : Option (List (String × List SrcAct × String)) :=
          as.mapM fun (n, a) => (atomActs scope (nm s!"argument {n}") fuel a).map fun (acts, v) => (n, acts, v)
        parts?.bind fun parts =>
          (fis.find? (·.fn.name == g.name)).bind fun gi =>
            (gi.results.head?).map fun (_, rty) =>
              (parts.flatMap (·.2.1),
               ({ info := { callee := g.name, contract := contractOfFn gi, values := parts.map fun (n, _, v) => (n, v),
                            ctx := { params := gi.params, results := gi.results },
                            result := nm0 "result", resultTy := rty, site := nm0 "call" },
                  after } : SrcCallSite))
    let callEdge := fun (q : Option Arrival) (g : SourceFn) (as : List (String × Tree)) (after : List SrcAct) =>
      match callSite g as after with
      | some (acts, cs) => edge 0 q acts (some cs) none
      | none => []
    let branches := fun (acts : List SrcAct) (c : String) (blocks : Nat) =>
      edge 0 (enterWith f.body pt.pos 0) (acts ++ [.branch c true (nm "true")]) none (some true) ++
        edge 1 (if blocks ≥ 2 then enterWith f.body pt.pos 1 else next)
          (acts ++ [.branch c false (nm "false")]) none (some false)
    match s.prod, pt.phase with
    | "let_stmt", 0 =>
      let plain := match formOf s with
        | some (_, "tuple") | some (_, "destructure") => false
        | _ => (valueForm? s).isNone
      match plain, s.kids, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind expr? with
      | true, _ :: .leaf x :: _, some e =>
        let root := binderName x.text pt.pos
        match callOf params src e with
        | some (g, as) => callEdge next g as [.declare x.text root (nm0 "result") (nm "version")]
        | none =>
          match exprActs src fis scope tys fuel (nm "value") e with
          | some (acts, v) => edge 0 next (acts ++ [.declare x.text root v (nm "version")]) none none
          | none => []
      | _, _, _ => []
    | "set_stmt", 0 =>
      match s.kids.find? (·.prod == "place"), expr? s with
      | some p, some e =>
        match callOf params src e with
        | some (g, as) => callEdge again g as []
        | none =>
          match exprActs src fis scope tys fuel (nm "value") e with
          | some (acts, v) =>
            match targetActs scope fuel (nm "written") v p with
            | some ws => edge 0 next (acts ++ ws) none none
            | none => []
          | none => []
      | _, _ => []
    | "set_stmt", 1 =>
      match s.kids.find? (·.prod == "place") with
      | some p =>
        match targetActs scope fuel (nm "written") (nm0 "result") p with
        | some ws => edge 0 next ws none none
        | none => []
      | none => []
    | "expr_stmt", 0 =>
      match s.kids with
      | c :: _ =>
        match callOf params src (.node "expr" [c]) with
        | some (g, as) => callEdge next g as []
        | none =>
          match exprActs src fis scope tys fuel (nm "value") (.node "expr" [c]) with
          | some (acts, _) => edge 0 next acts none none
          | none => []
      | [] => []
    | "return_stmt", 0 =>
      match s.kids.filter (·.prod == "expr") with
      | [e] =>
        match callOf params src e with
        | some (g, as) => callEdge again g as []
        | none => []
      | _ => []
    | "if_stmt", 0 =>
      let blocks := (blocksOf s).length
      match expr? s with
      | some c =>
        match callOf params src c with
        | some (g, as) => callEdge again g as []
        | none =>
          match exprActs src fis scope tys fuel (nm "condition") c with
          | some (acts, v) => branches acts v blocks
          | none => []
      | none => []
    | "if_stmt", 1 => branches [] (nm0 "result") (blocksOf s).length
    | "loop_stmt", 0 => edge 0 (enterWith f.body pt.pos 0) [] none none
    | "break_stmt", 0 =>
      match enclosingLoop f.body pt.pos (labelOf s.kids) with
      | some q => edge 0 (followingWith f.body q) [] none none
      | none => []
    | "continue_stmt", 0 =>
      match enclosingLoop f.body pt.pos (labelOf s.kids) with
      | some q =>
        if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then edge 0 (some ((q, 3), [])) [] none none
        else edge 0 (enterWith f.body q 0) [] none none
      | none => []
    | "invariant_stmt", 0 => edge 0 next [] none none
    | _, _ => []

/-- The statement positions of a function's body, each before the positions
in its own blocks. -/
def srcPositions (f : SourceFn) : List SPos :=
  positionsIn ((f.body.map (·.tokens.length)).sum + 1) f.body []

/-- The roots the `set`s in the block `b` of a function write, with the place:
a whole binding, or an element at a subscript standing for any value
[STATE-5]. -/
def srcSetsIn (f : SourceFn) (b : SPos) : List (String × SPath) :=
  let depth := (f.body.map (·.tokens.length)).sum + 1
  match blockAt f.body b with
  | none => []
  | some ss =>
    (positionsIn depth ss b).filterMap fun pos =>
      match stmtAt f.body pos with
      | some s0 =>
        let s := s0.stmt
        if s.prod != "set_stmt" then none
        else
          match (s.kids.find? (·.prod == "place")).map Tree.kids with
          | some (.node "pbase" [.leaf x] :: steps) =>
            (List.lookup x.text (scopeAt f pos)).map fun r => (r, steps.map fun _ => SStep.index "*")
          | _ => none
      | none => none

/-- What a loop's header is given: the places its body's `set`s write of
the roots in scope at the loop, and its invariants with their measures read.
A binding the body declares is no root at the header, so a `set` of it in a
loop nested in the body is no place the header lists [STATE-5]. -/
def srcHeaderOf (fi : FnInfo) (rels : List Written) (q : SPos) : Option HeaderInfo :=
  match stmtAt fi.fn.body q with
  | some s0 =>
    if s0.stmt.prod != "loop_stmt" then none
    else
      some { name := s!"L{q}",
             writes := (srcSetsIn fi.fn (q ++ [0])).filter fun (r, _) => (scopeAt fi.fn q).any (·.2 == r),
             invariants := (rels.filter fun w => w.place == PlaceKind.headerInvariant && w.pos == q).filterMap fun w =>
               w.resolved.map fun st =>
                 match st with
                 | .rel r => HeaderInvariant.rel w.name r
                 | .range c => .range c }
  | none => none

/-- An invariant statement as a local invariant, its measures read. -/
def srcLocalInv (rels : List Written) (pos : SPos) : Option LocalInvariant :=
  (rels.find? fun w => w.place == PlaceKind.localInvariant && w.pos == pos).bind fun w =>
    match w.resolved with
    | some (.rel r) => some { name := w.name, rel := r, certificate := none }
    | _ => none

/-! ## Points and the symbolic code -/

/-- A point of the symbolic code: a machine point (`tag` empty), or a point
the walk passes without a step: a function's entry, a call's continuation,
an invariant statement, a loop's header. -/
structure SPt where
  fn : String
  pos : SPos
  phase : Nat := 0
  tag : String := ""
  deriving DecidableEq, Repr, Hashable

def SPt.of (pt : SourcePt) : SPt := { fn := pt.fn, pos := pt.pos, phase := pt.phase }

instance : Hashable SourcePt := ⟨fun p => hash (SPt.of p)⟩

abbrev SrcInto := Into sourceStateSetting SPt

/-- The invariant statements a walk passes from `start`, each a point of its
own, up to a loop's header if it passes one: the points, the last one with
the acts still to make, and the loop and what the walk passes after its
header. -/
def passChain (rels : List Written) (base : SPt) (label : String) (start : SPt × List SrcAct) :
    List Passed → Nat → List (SPt × SrcInto) → List (SPt × SrcInto) × (SPt × List SrcAct) × Option (SPos × List Passed)
  | [], _, pts => (pts, start, none)
  | .header q :: rest, _, pts => (pts, start, some (q, rest))
  | .invariant ipos :: rest, j, pts =>
    match srcLocalInv rels ipos with
    | some inv =>
      let v : SPt := { base with tag := s!"{label} invariant {j}" }
      passChain rels base label (v, []) rest (j + 1) (pts ++ [(v, .invariant start.1 start.2 inv s!"invariant {ipos}")])
    | none => passChain rels base label start rest (j + 1) pts

/-- The state in which an invariant is read, before it enters the state.
The machine passes the point without stopping, so the edge keeps its
predecessor and the acts that reach it. -/
structure ReadSite where
  input : SPt × List SrcAct
  clauses : List Stated

def localReads (pts : List (SPt × SrcInto)) : List ReadSite :=
  pts.filterMap fun (_, into) =>
    match into with
    | .invariant p acts inv _ => some { input := (p, acts), clauses := [.rel inv.rel] }
    | _ => none

/-- How an arrival over an edge sets its activation's valuation: the join
input it is, the header it passes, and the value of its own a call's result
is, which the callee's return gives. -/
structure Arrive where
  src : SourcePt
  branch : Option Bool
  join : Option (String × Nat) := none
  header : Option HeaderInfo := none
  result : Option String := none
  /-- The local invariants and header batch before changing the header's
  own values, and the local invariants that follow that change. -/
  reads : List ReadSite := []
  afterHeader : List ReadSite := []

/-- Read the batch at the end of the incoming edge, before changing the
header's values. The fragment has no counted loops, so neither input
needs endpoint reads or a binder substitution. -/
def Arrive.withHeader (a : Arrive) (last : SPt × List SrcAct) : Option (HeaderInfo × List ReadSite) → Arrive
  | none => a
  | some (h, rest) =>
    { a with header := some h, reads := a.reads ++ [{ input := last, clauses := h.stated }], afterHeader := rest }

/-- The symbolic code of one source, and how each arrival sets its
activation's valuation, by the edge's source and target. -/
structure SrcPoints where
  table : List (SPt × SrcInto)
  nexts : List (SPt × List (SPt × List SrcAct))
  arrivals : List ((SourcePt × SourcePt) × List Arrive)
  entryReads : List (String × List ReadSite)

/-- All the functions' points in dependency order. -/
structure SrcCode extends SrcPoints where
  order : List SPt

/-- The longest common prefix of positions. -/
def commonPrefix : List SPos → SPos
  | [] => []
  | p :: ps => ps.foldl (fun acc q => (acc.zip q).takeWhile (fun (a, b) => a == b) |>.map (·.1)) p

/-- The point where a join's inputs fork: the innermost statement that holds
every input's source, at phase 1 for a conditional whose condition is a
call. -/
def forkOf (src : Source) (f : SourceFn) (srcs : List SourcePt) : Option SPt :=
  let pre := commonPrefix (srcs.map (·.pos))
  let pos := if pre.length % 2 == 1 then pre else pre.dropLast
  if pos.isEmpty then srcs.head?.map SPt.of
  else
    let phase := match stmtAt f.body pos with
      | some s0 =>
        let s := s0.stmt
        if s.prod == "if_stmt" && ((s.kids.find? (·.prod == "expr")).bind (callOf params src)).isSome then 1 else 0
      | none => 0
    some { fn := f.name, pos, phase }

/-- The machine points a function's runs can reach: its first point, and
each point an edge from a reachable point goes to. -/
def reachable (e0 : SourcePt) (edges : List SrcEdge) : List SourcePt :=
  let rec go : Nat → List SourcePt → List SourcePt
    | 0, seen => seen
    | n + 1, seen =>
      let more := ((edges.filter fun e => seen.contains e.src && !seen.contains e.dst).map (·.dst)).eraseDups
      if more.isEmpty then seen else go n (seen ++ more)
  go (edges.length + 1) [e0]

/-- The symbolic code of one function: its points with how each state
arises, its headers' next-header inputs, and how an arrival over each edge
from a point its runs reach sets the valuation. -/
def buildFn (src : Source) (fis : List FnInfo) (fi : FnInfo) : SrcPoints :=
  let f := fi.fn
  let rels := fnRelations fi
  let (e0, passed0) := entryWith f
  let pts : List SourcePt := (srcPositions f).flatMap fun pos =>
    [{ fn := f.name, pos }, { fn := f.name, pos, phase := 1 }]
  let all := pts.flatMap (srcEdgesOf src fis fi)
  let live := reachable e0 all
  let edges := all.filter fun e => live.contains e.src
  -- Each edge's chain: its continuation point, its invariant points, and its end.
  let chains : List (SrcEdge × List (SPt × SrcInto) × (SPt × List SrcAct) × Option (SPos × List Passed)) :=
    edges.map fun e =>
      let s := SPt.of e.src
      let (pts0, start) : List (SPt × SrcInto) × (SPt × List SrcAct) :=
        match e.call with
        | some cs =>
          let c : SPt := { s with tag := s!"call {e.k}" }
          ([(c, .continuation s e.acts cs.info cs.after)], (c, []))
        | none => ([], (s, e.acts))
      let (vs, last, hdr) := passChain rels s s!"edge {e.k}" start e.passed 0 pts0
      (e, vs, last, hdr)
  let chainPts := chains.flatMap fun (_, vs, _, _) => vs
  -- Loop headers, each entered by its loop statement's edge; the other edges
  -- that pass it are its next-header inputs.
  let entersOwn := fun (e : SrcEdge) (q : SPos) => e.src.pos == q && e.src.phase == 0
  let loops := (chains.filterMap fun (_, _, _, hdr) => hdr.map (·.1)).eraseDups
  let headerParts : List (List (SPt × SrcInto) × (SPt × List (SPt × List SrcAct)) × (SPos × HeaderInfo)) :=
    loops.filterMap fun q =>
      match srcHeaderOf fi rels q, chains.find? (fun (e, _, _, hdr) => entersOwn e q && (hdr.map (·.1)) == some q) with
      | some h, some (e, _, entering, some (_, rest)) =>
        let H : SPt := { fn := f.name, pos := q, tag := "header" }
        let (vs, last, _) := passChain rels H "header" (H, []) rest 0 []
        let nexts := chains.filterMap fun (e', _, last', hdr') =>
          if (hdr'.map (·.1)) == some q && !entersOwn e' q then some last' else none
        some ((H, (.header entering.1 entering.2 h : SrcInto)) :: vs ++ [(SPt.of e.dst, (.step last.1 last.2 : SrcInto))],
          (H, nexts), (q, h))
      | _, _ => none
  let headerPts := headerParts.flatMap (·.1)
  -- The entry, with the invariant statements before its first point.
  let E : SPt := { fn := f.name, pos := [], tag := "entry" }
  let (entryVs, entryLast, _) := passChain rels E "entry" (E, []) passed0 0 []
  let entryPts : List (SPt × SrcInto) :=
    (E, .entry (sigOfFn fi)) :: entryVs ++ [(SPt.of e0, .step entryLast.1 entryLast.2)]
  -- Every other machine point: a step from its one input, or a join.
  let targets := (chains.filterMap fun (e, _, _, hdr) =>
    if hdr.isNone && e.dst != e0 then some e.dst else none).eraseDups
  let joined : List ((SPt × SrcInto) × Option (SourcePt × String × List SrcEdge)) := targets.filterMap fun q =>
    let ins := chains.filter fun (e, _, _, hdr) => e.dst == q && hdr.isNone
    match ins with
    | [] => none
    | [(_, _, last, _)] => some ((SPt.of q, (.step last.1 last.2 : SrcInto)), none)
    | _ =>
      let j := s!"J{q.pos}.{q.phase}"
      match forkOf src f (ins.map fun (e, _, _, _) => e.src) with
      | some fk =>
        some ((SPt.of q, (.join j fk (ins.map fun (_, _, last, _) => last) : SrcInto)),
          some (q, j, ins.map fun (e, _, _, _) => e))
      | none => none
  let joinOf := fun (e : SrcEdge) =>
    (joined.filterMap (·.2)).findSome? fun (q, j, es) =>
      if q == e.dst then (es.findIdx? fun e' => e'.src == e.src && e'.k == e.k).map fun i => (j, i) else none
  let headers : List (SPos × HeaderInfo × List ReadSite) :=
    headerParts.map fun (pts, _, (q, h)) => (q, h, localReads pts)
  let arrives : List ((SourcePt × SourcePt) × Arrive) := chains.map fun (e, vs, last, hdr) =>
    let a : Arrive :=
      { src := e.src, branch := e.branch, join := joinOf e, reads := localReads vs,
        result := e.call.map fun (cs : SrcCallSite) => cs.info.result }
    ((e.src, e.dst), Arrive.withHeader a last (hdr.bind fun (q, _) => headers.lookup q))
  let grouped := (arrives.map (·.1)).eraseDups.map fun key => (key, (arrives.filter (·.1 == key)).map (·.2))
  { table := entryPts ++ chainPts ++ headerPts ++ joined.map (·.1), nexts := headerParts.map (·.2.1),
    arrivals := grouped, entryReads := [(f.name, localReads entryVs)] }

/-- The points in an order in which each follows the points its state is
computed from. -/
def topo (table : List (SPt × SrcInto)) : List SPt :=
  let known : Std.HashMap SPt Unit := table.foldl (fun m (q, _) => m.insert q ()) {}
  let rec go : Nat → Std.HashMap SPt Unit → Array SPt → List (SPt × SrcInto) → Array SPt
    | 0, _, done, _ => done
    | n + 1, placed, done, rest =>
      let (ready, wait) := rest.partition fun (_, i) => i.deps.all fun d => placed.contains d || !known.contains d
      if ready.isEmpty then done
      else go n (ready.foldl (fun m (q, _) => m.insert q ()) placed) (done ++ ready.toArray.map (·.1)) wait
  (go (table.length + 1) {} #[] table).toList

/-- The symbolic code of a source, its functions read by `fnInfos`. -/
def srcCode (src : Source) (fis : List FnInfo) : SrcCode :=
  let parts := fis.map (buildFn src fis)
  let table := parts.flatMap (·.table)
  { table, nexts := parts.flatMap (·.nexts), order := topo table, arrivals := parts.flatMap (·.arrivals),
    entryReads := parts.flatMap (·.entryReads) }

instance : SymCode SrcCode SPt sourceStateSetting where
  into c q := ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])
  order c := c.order
  nextInputs c q := (c.nexts.lookup q).getD []
  formed _ _ := none

/-- Every point's state, by part L8's rules with the stand-in derivation. -/
def srcStates (c : SrcCode) : Std.HashMap SPt SrcState :=
  (statesOf c srcDerives).foldl (fun m (q, st) => m.insert q st) {}

/-- What fails of the premises `StepStaysCovered` takes of a symbolic code
(`CodeFormed`) and of the states it computes, with the number of points
decided: the order lists each point once, after the points its state is
computed from, and every point whose state is computed from listed points
(`SymCode.orderedOn` over the table's points); the transfer into each point
is formed in the states before it (`Into.formedIn`: each act in the state
the acts before it leave, each join's inputs, each header with its
next-header inputs, each call); and each point's state is well formed. -/
def premiseProblems (c : SrcCode) : List String × Nat :=
  let states := srcStates c
  let lookup : SPt → Option SrcState := fun q => states[q]?
  let here := fun (q : SPt) => s!"{q.fn} at {q.pos}, phase {q.phase}"
  let order := if SymCode.orderedOn c (c.table.map (·.1)) then [] else ["the symbolic code's order is not ordered"]
  let each := c.order.flatMap fun q =>
    let nexts := (SymCode.nextInputs c q).filterMap fun (p, acts) => (lookup p).map (·.applyAll acts)
    let formed := if Into.formedIn srcDerives lookup nexts (SymCode.into c q) then []
      else [s!"{here q}: the transfer into it is not formed in the states before it"]
    let wf := match lookup q with
      | some st => if st.WellFormed then [] else [s!"{here q}: its state is not well formed"]
      | none => []
    formed ++ wf
  (order ++ each, c.order.length)

/-- The transfer that made a version, as the report names it: a function's
entry, a binding's coming to exist, a write, a write through a reference, a
join, a loop's header, or a call, whose result a binding or a write takes.
A write of a whole root gives the version whose content is the value written,
as a binding does [STATE-3], so `srcEdgesOf` names a `set`'s versions
`written` and a `let`'s `version`. -/
def kindOf (st : SrcState) (ver : String) : String :=
  match st.node? ver with
  | some ⟨_, .ver k, _⟩ =>
    match k with
    | .base => "entry"
    | .value x =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => if ver.endsWith " written" then "write" else "binding"
    | .write _ _ (.value x) | .slots _ _ _ (.value x) =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => "write"
    | .write _ _ .effect | .slots _ _ _ .effect | .region .. => "call"
    | .write _ _ _ | .slots .. => "write"
    | .cond _ _ _ => "write through a reference"
    | .joined _ _ => "join"
    | .header _ _ => "header"
  | _ => "none"

/-- The kinds `kindOf` names, in a report's order. -/
def kinds : List String := ["entry", "binding", "write", "write through a reference", "join", "header", "call"]

end Fixture
