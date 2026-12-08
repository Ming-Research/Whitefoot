import Std.Data.HashMap
import Fixtures.OldFragment
import Fixtures.OldRelations
import Fixtures.IntervalTheory

/-!
# The old fragment's states, by part L8's rules

A symbolic code (`SymCode`) for the programs of the older model's fragment,
beside the provisional rows of `OldFragment.lean`, so that `Runs.lean` can
decide STATE-1 at every arrival of their runs. Each edge of a row becomes
part L8's acts: a literal, a read of a binding or of one element, an
operation's row, a binding's coming to exist, a write, a branch's edge, and a
call with its continuation; a loop's header, an invariant statement and a
join are points of their own, which the machine's walk passes without a
step. Every point's state is then `statesOf`'s, computed by the library's
rules (`stateAtEntry`, `State.perform`, `join`, `header`, `callContinuation`,
`State.localInvariant`). The setting extends part L7's `oldSetting` with
what chapter 11 reads: the ranges of the fragment's integer types, the
older model's operations as the rows' Result values, the exact `+` and `-`
rows' result facts, the comparison rows, the truth rows, and the stand-in
theory step and derivation of `IntervalTheory.lean`. Like `OldFragment.lean`
it stands in for the construct table's rows until parts L2 and L5 give them.

The fragment has one strand, no references and no counted loops, so no
version here is written through a reference or by a call's effect row, and
no header has a binder; `Runs.lean` reports such kinds as zero.
-/

namespace Fixture

open Kernel

/-! ## The setting -/

/-- An integer type's least and greatest value. -/
def oldRange : Whitefoot.Ty → Option (Int × Int)
  | .int t =>
    if t.signed then some (-((2 : Int) ^ (t.bits - 1)), (2 : Int) ^ (t.bits - 1) - 1)
    else some (0, (2 : Int) ^ t.bits - 1)
  | _ => none

/-- Whether a value is a value of a type. -/
def oldTyped : Owned → Whitefoot.Ty → Bool
  | .int b s z, .int t =>
    b == t.bits && s == t.signed &&
      match oldRange (.int t) with
      | some (lo, hi) => decide (lo ≤ z) && decide (z ≤ hi)
      | none => false
  | .agg false k .nil, .bool => decide (k ≤ 1)
  | .unit, .unit => true
  | .agg _ _ ps, .array _ n => ps.length == n
  | _, .named _ => true
  | _, _ => false

/-- An array's `len` is its length, a constant measure. -/
def oldMeasureFacts : Whitefoot.Ty → String → Term → Term → List Rel
  | .array _ n, "len", _, res => [.cmp .eq res (.lit 64 false n)]
  | _, _, _, _ => []

/-- A row of the fragment's operations: its Result value at machine values,
the comparison or truth row it is, and its result facts. -/
structure RowDef where
  apply : List Owned → Option Owned
  cmp : Option Cmp := none
  truth : Option TruthRow := none
  facts : List Term → Term → List Rel := fun _ _ => []

/-- The row of an infix operation. -/
def infixName (op : Whitefoot.InfixOp) : String := "infix " ++ reprStr op

/-- The row of a table operation. -/
def opName (o : Whitefoot.TableOp) : String := "op " ++ reprStr o

/-- An infix operation's row: the older model's operation, its comparison,
and for the exact `+` and `-` that the result is the sum or the
difference. -/
def infixRow (op : Whitefoot.InfixOp) : RowDef :=
  { apply := fun ws =>
      match ws with
      | [x, y] =>
        match toValue x, toValue y with
        | some vx, some vy =>
          match Whitefoot.evalInfix op vx vy with
          | .ok v => some (infixResult op x y (ofValue v))
          | .error _ => none
        | _, _ => none
      | _ => none,
    cmp := match op with
      | .compare c => some (ofCmp c)
      | _ => none,
    facts := fun args r =>
      match op, args with
      | .arith .add .exact, [a, b] => [.cmp .eq r (.add a b)]
      | .arith .sub .exact, [a, b] => [.cmp .eq r (.sub a b)]
      | _, _ => [] }

/-- A table operation's row, the truth rows among them. -/
def opRow (o : Whitefoot.TableOp) : RowDef :=
  { apply := fun ws =>
      match ws.mapM toValue with
      | some vs =>
        match Whitefoot.evalOp o vs with
        | .ok v => some (ofValue v)
        | .error _ => none
      | none => none,
    truth := match o with
      | .band => some .band
      | .bor => some .bor
      | .bxor => some .bxor
      | .bnot => some .bnot
      | _ => none }

def modes : List Whitefoot.Mode := [.exact, .wrap, .defined]

/-- Every infix operation of the fragment. -/
def infixOps : List Whitefoot.InfixOp :=
  ([Whitefoot.ArithOp.add, .sub, .mul].flatMap fun o => modes.map fun m => .arith o m) ++
  ([Whitefoot.DivOp.div, .rem].flatMap fun o => modes.map fun m => .divide o m) ++
  [Whitefoot.CmpOp.eq, .ne, .lt, .le, .gt, .ge].map fun c => .compare c

/-- Every table operation of the fragment. -/
def tableOps : List Whitefoot.TableOp :=
  ([Whitefoot.UnaryOp.neg, .abs].flatMap fun u => modes.map fun m => .unary u m) ++ [.band, .bor, .bxor, .bnot]

/-- `exit_status` and `array_filled`, whose count is its second operand. -/
def callRows : List (String × RowDef) :=
  [("exit_status", { apply := fun ws =>
      match ws with
      | [.int 8 false c] => some (statusV c)
      | _ => none }),
   ("array_filled", { apply := fun ws =>
      match ws with
      | [x, .int _ _ n] => some (Owned.agg false 0 (Parts.ofList (List.replicate n.toNat (some x))))
      | _ => none })]

def rowDefs : List (String × RowDef) :=
  infixOps.map (fun op => (infixName op, infixRow op)) ++ tableOps.map (fun o => (opName o, opRow o)) ++ callRows

def rowDef (r : String) : Option RowDef := rowDefs.lookup r

/-- What chapter 11 reads of the old fragment, beside part L7's `oldSetting`. -/
def oldStateSetting : StateSetting :=
  { toRelSetting := oldSetting
    truth := Whitefoot.Ty.bool
    typed := oldTyped
    range := oldRange
    rowCmp := fun r => (rowDef r).bind (·.cmp)
    rowTruth := fun r => (rowDef r).bind (·.truth)
    rowFacts := fun r args res => ((rowDef r).map fun d => d.facts args res).getD []
    apply := fun r ws => (rowDef r).bind fun d => d.apply ws
    measureFacts := oldMeasureFacts
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun _ => []
    component := fun f => [f]
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 0)))
    theoryContra := IntervalTheory.contra oldSetting
    theorySup := IntervalTheory.sup oldSetting }

abbrev SO := State oldStateSetting
abbrev AO := Act oldStateSetting

/-- The stand-in derivation. -/
def oldDerives : SO → Obligation → Bool := IntervalTheory.derives oldStateSetting

/-! ## Acts -/

/-- The acts that put an atom's value in the state, named `name`, with the
value's name. -/
def atomActs (scope : List (String × String)) (name : String) : Whitefoot.Atom → Option (List AO × String)
  | .int t v => some ([.lit name (.int t.bits t.signed v) (Whitefoot.Ty.int t)], name)
  | .unit => some ([.lit name .unit Whitefoot.Ty.unit], name)
  | .var x => (scope.lookup x).map fun r => ([.read name r []], name)
  | .index x off =>
    match atomActs scope (name ++ " offset") off, scope.lookup x with
    | some (as, i), some r => some (as ++ [.read name r [.index i]], name)
    | _, _ => none

/-- The acts that put an expression's value in the state, named `name`, with
the value's name; a call of a function of the program is a continuation's. -/
def exprActs (p : Whitefoot.Program) (scope : List (String × String)) (tys : List (String × Whitefoot.Ty))
    (name : String) (e : Whitefoot.Expr) : Option (List AO × String) :=
  match e with
  | .atom a => atomActs scope name a
  | .bool b => some ([.lit name (Owned.bool b) Whitefoot.Ty.bool], name)
  | .infix a op b => do
    let (as, x) ← atomActs scope (name ++ " lhs") a
    let (bs, y) ← atomActs scope (name ++ " rhs") b
    let ty ← exprTy p tys e
    pure (as ++ bs ++ [.row name (infixName op) [x, y] ty], name)
  | .op o args => do
    let parts ← args.zipIdx.mapM fun (a, i) => atomActs scope s!"{name} operand {i}" a
    let ty ← exprTy p tys e
    pure (parts.flatMap (·.1) ++ [.row name (opName o) (parts.map (·.2)) ty], name)
  | .call path targs as =>
    match p.callee? path, targs, as with
    | some .exitStatus, [], [("code", a)] => do
      let (cs, c) ← atomActs scope (name ++ " code") a
      pure (cs ++ [.row name "exit_status" [c] (Whitefoot.Ty.named ["std", "process", "ExitStatus"])], name)
    | some .arrayFilled, [.ty (.int t), .nat n], [("value", a)] => do
      let (cs, c) ← atomActs scope (name ++ " value") a
      pure (cs ++ [.lit (name ++ " count") (.int 64 false n) (Whitefoot.Ty.int .u64),
        .row name "array_filled" [c, name ++ " count"] (Whitefoot.Ty.array t n)], name)
    | _, _, _ => none

/-- The write a `set` target makes of the value `v`. -/
def targetActs (scope : List (String × String)) (name v : String) : Whitefoot.Target → Option (List AO)
  | .var x => (scope.lookup x).map fun r => [.write r [] (.value v) name]
  | .index x off =>
    match atomActs scope (name ++ " offset") off, scope.lookup x with
    | some (as, i), some r => some (as ++ [.write r [.index i] (.value v) name])
    | _, _ => none

/-- A function's contract as a call reads it. -/
def contractOf (g : Whitefoot.FnDecl) : Contract :=
  { params := g.params.map (·.name), result := g.result,
    requires := g.requires.filterMap fun r => (ofOld r).map Stated.rel,
    ensures := g.ensures.filterMap fun r => (ofOld r).map fun q => { route := none, body := .rel q } }

/-- What a function's entry is given. -/
def sigOf (g : Whitefoot.FnDecl) : EntrySig oldStateSetting :=
  { fn := g.name, params := g.params.map fun q => (q.name, q.ty, false), contract := contractOf g, ctx := {} }

/-! ## Edges -/

/-- A call an edge makes: what the call is given, and the acts that take
its result. -/
structure CallSite where
  info : CallInfo oldStateSetting
  after : List AO

/-- An edge of a row: from a point to the point it goes to, with what the
walk to it passes, its acts, the call it makes, and which way a branch
went. -/
structure Edge where
  src : Pt
  k : Nat
  dst : Pt
  passed : List Passed
  acts : List AO
  call : Option CallSite := none
  branch : Option Bool := none

/-- The edges of a point's row, as `rowOfWith` makes its steps. -/
def edgesOf (p : Whitefoot.Program) (f : Whitefoot.FnDecl) (pt : Pt) : List Edge :=
  match stmtAt f.body pt.pos with
  | none => []
  | some s =>
    let scope := scopeAt f pt.pos
    let tys := scopeTysAt p f pt.pos
    let nm := fun (tag : String) => s!"{pt.pos}.{pt.phase} {tag}"
    let nm0 := fun (tag : String) => s!"{pt.pos}.0 {tag}"
    let next := followingWith f.body pt.pos
    let edge : Nat → Option (Whitefoot.Pos × List Passed) → List AO → Option CallSite → Option Bool →
        List Edge := fun k q acts call b =>
      q.toList.map fun (pos, passed) =>
        ({ src := pt, k, dst := { fn := pt.fn, pos }, passed, acts, call, branch := b } : Edge)
    let again : Option (Whitefoot.Pos × List Passed) := some (pt.pos, [])
    let toPhase1 := fun (es : List Edge) => es.map fun e => { e with dst := { e.dst with phase := 1 } }
    let callSite := fun (g : Whitefoot.FnDecl) (as : List (String × Whitefoot.Atom)) (after : List AO) =>
      let parts := as.filterMap fun (n, a) => (atomActs scope (nm s!"argument {n}") a).map fun (acts, v) => (n, acts, v)
      (parts.flatMap (·.2.1),
       ({ info := { callee := g.name, contract := contractOf g, values := parts.map fun (n, _, v) => (n, v),
                    result := nm0 "result", resultTy := g.resultTy, site := nm0 "call" },
          after } : CallSite))
    let branches := fun (acts : List AO) (c : String) =>
      edge 0 (enterWith f.body pt.pos 0) (acts ++ [.branch c true (nm "true")]) none (some true) ++
        edge 1 (enterWith f.body pt.pos 1) (acts ++ [.branch c false (nm "false")]) none (some false)
    match s, pt.phase with
    | .let_ x e, 0 =>
      let root := binderName x pt.pos
      match callOf p e with
      | some (g, as) =>
        let (acts, cs) := callSite g as [.declare x root (nm0 "result") (nm "version")]
        edge 0 next acts (some cs) none
      | none =>
        match exprActs p scope tys (nm "value") e with
        | some (acts, v) => edge 0 next (acts ++ [.declare x root v (nm "version")]) none none
        | none => []
    | .set t e, 0 =>
      match callOf p e with
      | some (g, as) =>
        let (acts, cs) := callSite g as []
        toPhase1 (edge 0 again acts (some cs) none)
      | none =>
        match exprActs p scope tys (nm "value") e with
        | some (acts, v) =>
          match targetActs scope (nm "written") v t with
          | some ws => edge 0 next (acts ++ ws) none none
          | none => []
        | none => []
    | .set t _, 1 =>
      match targetActs scope (nm "written") (nm0 "result") t with
      | some ws => edge 0 next ws none none
      | none => []
    | .call e, 0 =>
      match callOf p e with
      | some (g, as) =>
        let (acts, cs) := callSite g as []
        edge 0 next acts (some cs) none
      | none => edge 0 next ((exprActs p scope tys (nm "value") e).map (·.1) |>.getD []) none none
    | .ret e, 0 =>
      match callOf p e with
      | some (g, as) =>
        let (acts, cs) := callSite g as []
        toPhase1 (edge 0 again acts (some cs) none)
      | none => []
    | .if_ c _ _ _, 0 =>
      match callOf p c with
      | some (g, as) =>
        let (acts, cs) := callSite g as []
        toPhase1 (edge 0 again acts (some cs) none)
      | none =>
        match exprActs p scope tys (nm "condition") c with
        | some (acts, v) => branches acts v
        | none => []
    | .if_ _ _ _ _, 1 => branches [] (nm0 "result")
    | .loop _ _ _, 0 => edge 0 (enterWith f.body pt.pos 0) [] none none
    | .brk l, 0 =>
      match enclosingLoop f.body pt.pos l with
      | some q => edge 0 (followingWith f.body q) [] none none
      | none => []
    | .cont l, 0 =>
      match enclosingLoop f.body pt.pos l with
      | some q => edge 0 (enterWith f.body q 0) [] none none
      | none => []
    | _, _ => []

/-- The positions of a block's statements and of every statement nested in
them. -/
partial def stmtPositions (b : Whitefoot.Pos) : Nat → List Whitefoot.Stmt → List Whitefoot.Pos
  | _, [] => []
  | i, s :: rest =>
    let here := b ++ [i]
    let inner := match s with
      | .if_ _ thn els _ => stmtPositions (here ++ [0]) 0 thn ++ stmtPositions (here ++ [1]) 0 els
      | .loop _ _ body => stmtPositions (here ++ [0]) 0 body
      | _ => []
    here :: inner ++ stmtPositions b (i + 1) rest

/-- The roots a block's `set`s write, with the place: a whole binding, or
an element at a subscript standing for any value [STATE-5]. -/
partial def setsIn (f : Whitefoot.FnDecl) (b : Whitefoot.Pos) : Nat → List Whitefoot.Stmt → List (String × SPath)
  | _, [] => []
  | i, s :: rest =>
    let here := b ++ [i]
    let mine : List (String × SPath) := match s with
      | .set (.var x) _ => ((scopeAt f here).lookup x).toList.map fun r => (r, [])
      | .set (.index x _) _ => ((scopeAt f here).lookup x).toList.map fun r => (r, [SStep.index "*"])
      | .if_ _ thn els _ => setsIn f (here ++ [0]) 0 thn ++ setsIn f (here ++ [1]) 0 els
      | .loop _ _ body => setsIn f (here ++ [0]) 0 body
      | _ => []
    mine ++ setsIn f b (i + 1) rest

/-- What a loop's header is given: the places its body's `set`s write, and
its invariants. -/
def headerOf (f : Whitefoot.FnDecl) (q : Whitefoot.Pos) : Option HeaderInfo :=
  match stmtAt f.body q with
  | some (.loop _ invs body) =>
    some { name := s!"L{q}", writes := setsIn f (q ++ [0]) 0 body,
           invariants := invs.filterMap fun (n, r) => (ofOld r).map (HeaderInvariant.rel n) }
  | _ => none

/-- An invariant statement as a local invariant. -/
def localInv (f : Whitefoot.FnDecl) (pos : Whitefoot.Pos) : Option LocalInvariant :=
  match stmtAt f.body pos with
  | some (.invariant n r) => (ofOld r).map fun q => { name := n, rel := q, certificate := none }
  | _ => none

/-! ## Points and the symbolic code -/

/-- A point of the symbolic code: a machine point (`tag` empty), or a point
the walk passes without a step: a function's entry, a call's continuation,
an invariant statement, a loop's header. -/
structure SPt where
  fn : String
  pos : Whitefoot.Pos
  phase : Nat := 0
  tag : String := ""
  deriving DecidableEq, Repr, Hashable

def SPt.of (pt : Pt) : SPt := { fn := pt.fn, pos := pt.pos, phase := pt.phase }

instance : Hashable Pt := ⟨fun p => hash (SPt.of p)⟩

abbrev IntoO := Into oldStateSetting SPt

/-- The invariant statements a walk passes from `start`, each a point of its
own, up to a loop's header if it passes one: the points, the last one with
the acts still to make, and the loop and what the walk passes after its
header. -/
def passChain (f : Whitefoot.FnDecl) (base : SPt) (label : String) (start : SPt × List AO) :
    List Passed → Nat → List (SPt × IntoO) → List (SPt × IntoO) × (SPt × List AO) × Option (Whitefoot.Pos × List Passed)
  | [], _, pts => (pts, start, none)
  | .header q :: rest, _, pts => (pts, start, some (q, rest))
  | .invariant ipos :: rest, j, pts =>
    match localInv f ipos with
    | some inv =>
      let v : SPt := { base with tag := s!"{label} invariant {j}" }
      passChain f base label (v, []) rest (j + 1) (pts ++ [(v, .invariant start.1 start.2 inv s!"invariant {ipos}")])
    | none => passChain f base label start rest (j + 1) pts

/-- How an arrival over an edge sets its activation's valuation: the join
input it is, the header it passes, and the value of its own a call's result
is, which the callee's return gives. -/
structure Arrive where
  src : Pt
  branch : Option Bool
  join : Option (String × Nat) := none
  header : Option HeaderInfo := none
  result : Option String := none

/-- The symbolic code of one program, and how each arrival sets its
activation's valuation, by the edge's source and target. -/
structure OldCode where
  table : List (SPt × IntoO)
  nexts : List (SPt × List (SPt × List AO))
  order : List SPt
  arrivals : List ((Pt × Pt) × List Arrive)

/-- The longest common prefix of positions. -/
def commonPrefix : List Whitefoot.Pos → Whitefoot.Pos
  | [] => []
  | p :: ps => ps.foldl (fun acc q => (acc.zip q).takeWhile (fun (a, b) => a == b) |>.map (·.1)) p

/-- The point where a join's inputs fork: the innermost statement that holds
every input's source. -/
def forkOf (p : Whitefoot.Program) (f : Whitefoot.FnDecl) (srcs : List Pt) : Option SPt :=
  let pre := commonPrefix (srcs.map (·.pos))
  let pos := if pre.length % 2 == 1 then pre else pre.dropLast
  if pos.isEmpty then srcs.head?.map SPt.of
  else
    let phase := match stmtAt f.body pos with
      | some (.if_ c _ _ _) => if (callOf p c).isSome then 1 else 0
      | _ => 0
    some { fn := f.name, pos, phase }

/-- The machine points a function's runs can reach: its first point, and
each point an edge from a reachable point goes to. -/
def reachable (e0 : Pt) (edges : List Edge) : List Pt :=
  let rec go : Nat → List Pt → List Pt
    | 0, seen => seen
    | n + 1, seen =>
      let more := ((edges.filter fun e => seen.contains e.src && !seen.contains e.dst).map (·.dst)).eraseDups
      if more.isEmpty then seen else go n (seen ++ more)
  go (edges.length + 1) [e0]

/-- The symbolic code of one function: its points with how each state
arises, its headers' next-header inputs, and how an arrival over each edge
from a point its runs reach sets the valuation. -/
def buildFn (p : Whitefoot.Program) (f : Whitefoot.FnDecl) :
    List (SPt × IntoO) × List (SPt × List (SPt × List AO)) × List ((Pt × Pt) × List Arrive) :=
  let (e0, passed0) := entryWith f
  let pts : List Pt := (stmtPositions [] 0 f.body).flatMap fun pos =>
    [{ fn := f.name, pos }, { fn := f.name, pos, phase := 1 }]
  let all := pts.flatMap (edgesOf p f)
  let live := reachable e0 all
  let edges := all.filter fun e => live.contains e.src
  -- Each edge's chain: its continuation point, its invariant points, and its end.
  let chains : List (Edge × List (SPt × IntoO) × (SPt × List AO) × Option (Whitefoot.Pos × List Passed)) :=
    edges.map fun e =>
      let src := SPt.of e.src
      let (pts0, start) : List (SPt × IntoO) × (SPt × List AO) :=
        match e.call with
        | some cs =>
          let c : SPt := { src with tag := s!"call {e.k}" }
          ([(c, .continuation src e.acts cs.info cs.after)], (c, []))
        | none => ([], (src, e.acts))
      let (vs, last, hdr) := passChain f src s!"edge {e.k}" start e.passed 0 pts0
      (e, vs, last, hdr)
  let chainPts := chains.flatMap fun (_, vs, _, _) => vs
  -- Loop headers, each entered by its loop statement's edge; the other edges
  -- that pass it are its next-header inputs.
  let entersOwn := fun (e : Edge) (q : Whitefoot.Pos) => e.src.pos == q && e.src.phase == 0
  let loops := (chains.filterMap fun (_, _, _, hdr) => hdr.map (·.1)).eraseDups
  let headerParts : List (List (SPt × IntoO) × (SPt × List (SPt × List AO)) × (Whitefoot.Pos × HeaderInfo)) :=
    loops.filterMap fun q =>
      match headerOf f q, chains.find? (fun (e, _, _, hdr) => entersOwn e q && (hdr.map (·.1)) == some q) with
      | some h, some (e, _, entering, some (_, rest)) =>
        let H : SPt := { fn := f.name, pos := q, tag := "header" }
        let (vs, last, _) := passChain f H "header" (H, []) rest 0 []
        let nexts := chains.filterMap fun (e', _, last', hdr') =>
          if (hdr'.map (·.1)) == some q && !entersOwn e' q then some last' else none
        some ((H, (.header entering.1 entering.2 h : IntoO)) :: vs ++ [(SPt.of e.dst, (.step last.1 last.2 : IntoO))],
          (H, nexts), (q, h))
      | _, _ => none
  let headerPts := headerParts.flatMap (·.1)
  -- The entry, with the invariant statements before its first point.
  let E : SPt := { fn := f.name, pos := [], tag := "entry" }
  let (entryVs, entryLast, _) := passChain f E "entry" (E, []) passed0 0 []
  let entryPts : List (SPt × IntoO) :=
    (E, .entry (sigOf f)) :: entryVs ++ [(SPt.of e0, .step entryLast.1 entryLast.2)]
  -- Every other machine point: a step from its one input, or a join.
  let targets := (chains.filterMap fun (e, _, _, hdr) =>
    if hdr.isNone && e.dst != e0 then some e.dst else none).eraseDups
  let joined : List ((SPt × IntoO) × Option (Pt × String × List Edge)) := targets.filterMap fun q =>
    let ins := chains.filter fun (e, _, _, hdr) => e.dst == q && hdr.isNone
    match ins with
    | [] => none
    | [(_, _, last, _)] => some ((SPt.of q, (.step last.1 last.2 : IntoO)), none)
    | _ =>
      let j := s!"J{q.pos}.{q.phase}"
      match forkOf p f (ins.map fun (e, _, _, _) => e.src) with
      | some fk =>
        some ((SPt.of q, (.join j fk (ins.map fun (_, _, last, _) => last) : IntoO)),
          some (q, j, ins.map fun (e, _, _, _) => e))
      | none => none
  let joinOf := fun (e : Edge) =>
    (joined.filterMap (·.2)).findSome? fun (q, j, es) =>
      if q == e.dst then (es.findIdx? fun e' => e'.src == e.src && e'.k == e.k).map fun i => (j, i) else none
  let headers : List (Whitefoot.Pos × HeaderInfo) := headerParts.map fun (_, _, qh) => qh
  let arrives := chains.map fun (e, _, _, hdr) =>
    ((e.src, e.dst),
     ({ src := e.src, branch := e.branch, join := joinOf e,
        header := hdr.bind fun (q, _) => headers.lookup q,
        result := e.call.map fun (cs : CallSite) => cs.info.result } : Arrive))
  let grouped := (arrives.map (·.1)).eraseDups.map fun key => (key, (arrives.filter (·.1 == key)).map (·.2))
  (entryPts ++ chainPts ++ headerPts ++ joined.map (·.1), headerParts.map (·.2.1), grouped)

/-- The points a transfer computes a point's state from. -/
def depsOf : IntoO → List SPt
  | .entry _ => []
  | .step p _ => [p]
  | .join _ f ins => f :: ins.map (·.1)
  | .header e _ _ => [e]
  | .continuation p _ _ _ => [p]
  | .invariant p _ _ _ => [p]

/-- The points in an order in which each follows the points its state is
computed from. -/
def topo (table : List (SPt × IntoO)) : List SPt :=
  let known : Std.HashMap SPt Unit := table.foldl (fun m (q, _) => m.insert q ()) {}
  let rec go : Nat → Std.HashMap SPt Unit → Array SPt → List (SPt × IntoO) → Array SPt
    | 0, _, done, _ => done
    | n + 1, placed, done, rest =>
      let (ready, wait) := rest.partition fun (_, i) => (depsOf i).all fun d => placed.contains d || !known.contains d
      if ready.isEmpty then done
      else go n (ready.foldl (fun m (q, _) => m.insert q ()) placed) (done ++ ready.toArray.map (·.1)) wait
  (go (table.length + 1) {} #[] table).toList

/-- The symbolic code of a program. -/
def oldCode (p : Whitefoot.Program) : OldCode :=
  let parts := p.fns.map (buildFn p)
  let table := parts.flatMap (·.1)
  { table, nexts := parts.flatMap (·.2.1), order := topo table, arrivals := parts.flatMap (·.2.2) }

instance : SymCode OldCode SPt oldStateSetting where
  into c q := ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q [])
  order c := c.order
  nextInputs c q := (c.nexts.lookup q).getD []
  formed _ _ := none

/-- Every point's state, by part L8's rules with the stand-in derivation. -/
def oldStates (c : OldCode) : Std.HashMap SPt SO :=
  (statesOf c oldDerives).foldl (fun m (q, st) => m.insert q st) {}

/-- The transfer that made a version, as the report names it: a function's
entry, a binding's coming to exist, a write, a write through a reference, a
join, a loop's header, or a call, whose result a binding or a write takes.
A write of a whole root gives the version whose content is the value written,
as a binding does [STATE-3], so `edgesOf` names a `set`'s versions `written`
and a `let`'s `version`. -/
def kindOf (st : SO) (ver : String) : String :=
  match st.node? ver with
  | some ⟨_, .ver k, _⟩ =>
    match k with
    | .base => "entry"
    | .value x =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => if ver.endsWith " written" then "write" else "binding"
    | .write _ _ (.value x) =>
      match st.node? x with
      | some ⟨_, .val .own, _⟩ => "call"
      | _ => "write"
    | .write _ _ .effect => "call"
    | .write _ _ _ => "write"
    | .cond _ _ _ => "write through a reference"
    | .joined _ _ => "join"
    | .header _ _ => "header"
  | _ => "none"

/-- The kinds `kindOf` names, in a report's order. -/
def kinds : List String := ["entry", "binding", "write", "write through a reference", "join", "header", "call"]

end Fixture
