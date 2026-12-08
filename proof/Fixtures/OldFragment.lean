import Whitefoot
import WhitefootProof.Parser
import WhitefootProof.Interpreter

/-!
# The old fragment as code for the machine

A `Code` instance over the syntax tree the older model's parser reads, so that
the machine runs the conformance cases of that fragment (`Runs.lean`). A point
is a function, a statement's position in its body (`Whitefoot.Pos`) and a
phase: 0 for the statement itself, 1 for where a statement goes on once a
call it makes has returned. Every row here is provisional: it stands in for
the construct table's row and the operation table's row of chapters 4 and 8
until those tables have rows, and it computes integer operations with the
older model's `evalInfix` and `evalOp`. Contracts and invariants make no step:
a transfer passes over them, and `rowOfWith` gives, beside each point a row
goes to, the loop headers and invariant statements the walk to it passed, so
that `Runs.lean` can evaluate them where they are owed.
None of this is a definition of the specification's machine; it lives outside
the library `Whitefoot`, and goes when parts L2 and L5 give the rows.
-/

namespace Fixture

open Kernel

/-- A program of the old fragment. -/
structure Prog where
  program : Whitefoot.Program

/-- A point of a program. -/
structure Pt where
  fn : String
  pos : Whitefoot.Pos
  phase : Nat := 0
  deriving DecidableEq, Repr

/-- The statement at a position of a body. -/
def stmtAt : List Whitefoot.Stmt → Whitefoot.Pos → Option Whitefoot.Stmt
  | ss, [i] => ss[i]?
  | ss, i :: k :: rest =>
    match ss[i]? with
    | some (.if_ _ thn els _) =>
      if k == 0 then stmtAt thn rest else if k == 1 then stmtAt els rest else none
    | some (.loop _ _ body) => if k == 0 then stmtAt body rest else none
    | _ => none
  | _, [] => none

/-- The block at a block position: the body at `[]`, an `if`'s blocks at its
position followed by 0 and 1, a loop's body at its position followed by 0. -/
def blockAt (body : List Whitefoot.Stmt) (b : Whitefoot.Pos) : Option (List Whitefoot.Stmt) :=
  if b.isEmpty then some body
  else
    match b.getLast?, stmtAt body b.dropLast with
    | some 0, some (.if_ _ thn _ _) => some thn
    | some 1, some (.if_ _ _ els _) => some els
    | some 0, some (.loop _ _ lb) => some lb
    | _, _ => none

/-- The index of the first statement of a list that is not an invariant,
counting from `j`. -/
def firstRunnable : List Whitefoot.Stmt → Nat → Option Nat
  | [], _ => none
  | .invariant _ _ :: rest, j => firstRunnable rest (j + 1)
  | _ :: _, j => some j

/-- The indices of the invariants `firstRunnable` passes over, counting from
`j`. -/
def leadingInvariants : List Whitefoot.Stmt → Nat → List Nat
  | [], _ => []
  | .invariant _ _ :: rest, j => j :: leadingInvariants rest (j + 1)
  | _ :: _, _ => []

/-- What a transfer passes on its way to the statement it reaches, none of
which makes a step: a loop's header, entered at the start of its body, or an
invariant statement. -/
inductive Passed where
  | header (loop : Whitefoot.Pos)
  | invariant (pos : Whitefoot.Pos)
  deriving DecidableEq, Repr

/-- Whether the block at `b` is a loop's body. -/
def isLoopBody (body : List Whitefoot.Stmt) (b : Whitefoot.Pos) : Bool :=
  match b.getLast?, stmtAt body b.dropLast with
  | some 0, some (.loop _ _ _) => true
  | _, _ => false

/-- The position of the first statement to run at or after index `i` of the
block at `b`; at the end of a loop's body, its first statement again; at the
end of an `if`'s block, what follows the `if`; at the end of the body, none.
With it, in order, what the walk passes: the header of each loop whose body
it starts, and each invariant statement it skips, the trailing ones of a
block it leaves included. `fuel` bounds the levels climbed. -/
def resumeAtWith (body : List Whitefoot.Stmt) :
    Nat → Whitefoot.Pos → Nat → Option (Whitefoot.Pos × List Passed)
  | 0, _, _ => none
  | fuel + 1, b, i =>
    match blockAt body b with
    | none => none
    | some ss =>
      let header : List Passed :=
        if i == 0 && isLoopBody body b then [.header b.dropLast] else []
      let passed := header ++ (leadingInvariants (ss.drop i) i).map fun j => Passed.invariant (b ++ [j])
      match firstRunnable (ss.drop i) i with
      | some j => some (b ++ [j], passed)
      | none =>
        if b.isEmpty then none
        else
          let q := b.dropLast
          let after := fun (r : Option (Whitefoot.Pos × List Passed)) =>
            r.map fun (pos, more) => (pos, passed ++ more)
          match stmtAt body q with
          | some (.loop _ _ _) => after (resumeAtWith body fuel b 0)
          | some (.if_ _ _ _ _) => after (resumeAtWith body fuel q.dropLast (q.getLast?.getD 0 + 1))
          | _ => none

/-- The position alone. -/
def resumeAt (body : List Whitefoot.Stmt) (fuel : Nat) (b : Whitefoot.Pos) (i : Nat) :
    Option Whitefoot.Pos :=
  (resumeAtWith body fuel b i).map (·.1)

/-- Where control goes once the statement at `pos` completes normally, with
what it passes. -/
def followingWith (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) :
    Option (Whitefoot.Pos × List Passed) :=
  resumeAtWith body (pos.length + 4) pos.dropLast (pos.getLast?.getD 0 + 1)

/-- Where control goes on entering block `k` of the statement at `q`, with
what it passes. -/
def enterWith (body : List Whitefoot.Stmt) (q : Whitefoot.Pos) (k : Nat) :
    Option (Whitefoot.Pos × List Passed) :=
  resumeAtWith body (q.length + 6) (q ++ [k]) 0

/-- Where control goes once the statement at `pos` completes normally. -/
def following (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) : Option Whitefoot.Pos :=
  (followingWith body pos).map (·.1)

/-- Where control goes on entering block `k` of the statement at `q`. -/
def enter (body : List Whitefoot.Stmt) (q : Whitefoot.Pos) (k : Nat) : Option Whitefoot.Pos :=
  (enterWith body q k).map (·.1)

/-- The innermost loop around `pos`, or the one with the label. -/
def enclosingLoop (body : List Whitefoot.Stmt) (pos : Whitefoot.Pos) (label : Option String) :
    Option Whitefoot.Pos :=
  let ns := ((List.range pos.length).filter fun n => n % 2 == 1).reverse
  (ns.map fun n => pos.take n).find? fun q =>
    match stmtAt body q with
    | some (.loop l _ _) => label.isNone || label == l
    | _ => false

/-- The binding a `let` at a position declares: its name and position, so
that a name declared again in an inner block is another binding. -/
def binderName (x : String) (pos : Whitefoot.Pos) : String := x ++ "@" ++ toString pos

/-- The `let`s before index `i` of a block, newest first, onto `env`. -/
def letsBefore : List Whitefoot.Stmt → Whitefoot.Pos → Nat → Nat → List (String × String) →
    List (String × String)
  | [], _, _, _, env => env
  | s :: rest, b, j, i, env =>
    if j < i then
      let env := (match s with
        | .let_ x _ => (x, binderName x (b ++ [j])) :: env
        | _ => env)
      letsBefore rest b (j + 1) i env
    else env

/-- The bindings in scope at a position, by source name, newest first. -/
def scopeIn : List Whitefoot.Stmt → Whitefoot.Pos → Whitefoot.Pos → List (String × String) →
    List (String × String)
  | ss, b, [i], env => letsBefore ss b 0 i env
  | ss, b, i :: k :: rest, env =>
    let env := letsBefore ss b 0 i env
    match ss[i]? with
    | some (.if_ _ thn els _) =>
      if k == 0 then scopeIn thn (b ++ [i, 0]) rest env else scopeIn els (b ++ [i, 1]) rest env
    | some (.loop _ _ lb) => scopeIn lb (b ++ [i, 0]) rest env
    | _ => env
  | _, _, [], env => env

/-- The bindings in scope at a position of a function. -/
def scopeAt (f : Whitefoot.FnDecl) (pos : Whitefoot.Pos) : List (String × String) :=
  scopeIn f.body [] pos (f.params.reverse.map fun p => (p.name, p.name))

/-- The value of `std::process::ExitStatus` reporting a code. -/
def statusV (c : Int) : Owned := Owned.agg false 0 (.full (.int 8 false c) .nil)

/-- The code an exit status reports. -/
def statusOf : Held → Option Int
  | .owned (.agg _ _ (.full (.int _ _ c) .nil)) => some c
  | _ => none

/-- The older model's integer type of a width and signedness. -/
def intTy? (bits : Nat) (signed : Bool) : Option Whitefoot.IntTy :=
  [Whitefoot.IntTy.i8, .i16, .i32, .i64, .u8, .u16, .u32, .u64].find? fun t =>
    t.bits == bits && t.signed == signed

/-- A scalar or `Bool` as the older model's value, for its operations. -/
def toValue : Owned → Option Whitefoot.Value
  | .int bits signed v => (intTy? bits signed).map fun t => Whitefoot.Value.int t v
  | .unit => some .unit
  | .agg false 0 .nil => some (.bool false)
  | .agg false 1 .nil => some (.bool true)
  | _ => none

/-- The older model's value as a machine value. -/
def ofValue : Whitefoot.Value → Owned
  | .int t v => .int t.bits t.signed v
  | .bool b => Owned.bool b
  | .unit => .unit
  | .array t es => Owned.agg false 0 (Parts.ofList (es.map fun e => some (Owned.int t.bits t.signed e)))
  | .status c => statusV c

/-- Go on from an atom's value: a literal, or a read of a binding or of one
element of one. -/
def withAtom {Q : Type} (act : ActId) (scope : List (String × String)) :
    Whitefoot.Atom → (Owned → Row Q) → Row Q
  | .int t v, k => k (.int t.bits t.signed v)
  | .unit, k => k .unit
  | .var x, k =>
    match List.lookup x scope with
    | none => .outside s!"the name {x} is not in scope"
    | some r =>
      .read (Place.binding act r) fun h =>
        match h with
        | .owned v => k v
        | _ => .outside "a reference outside the fragment"
  | .index x off, k =>
    withAtom act scope off fun i =>
      match i, List.lookup x scope with
      | .int 64 false n, some r =>
        .read ⟨.binding act r, [n.toNat]⟩ fun h =>
          match h with
          | .owned v => k v
          | _ => .outside "a reference outside the fragment"
      | _, none => .outside s!"the name {x} is not in scope"
      | _, _ => .outside "a subscript offset is not a u64"

/-- Go on from the values of several atoms. -/
def withAtoms {Q : Type} (act : ActId) (scope : List (String × String)) :
    List Whitefoot.Atom → (List Owned → Row Q) → Row Q
  | [], k => k []
  | a :: as, k => withAtom act scope a fun v => withAtoms act scope as fun vs => k (v :: vs)

/-- Go on from the values of named arguments. -/
def withArgs {Q : Type} (act : ActId) (scope : List (String × String)) :
    List (String × Whitefoot.Atom) → (List (String × Held) → Row Q) → Row Q
  | [], k => k []
  | (n, a) :: rest, k =>
    withAtom act scope a fun v => withArgs act scope rest fun vs => k ((n, .owned v) :: vs)

/-- Go on from an operation's result; outside its domain the step is not
defined. -/
def fromEval {Q : Type} (e : Whitefoot.Eval Whitefoot.Value) (k : Owned → Row Q) : Row Q :=
  match e with
  | .ok v => k (ofValue v)
  | .error (.stuck _) => .outside "the domain of the operation's row does not hold"
  | .error (.illFormed w) => .outside w

/-- The value an infix operation gives: for `==` and `!=`, whose operands the
older model's row has found to agree, OP-16's value equality of the two
values; otherwise that row's value. -/
def infixResult (op : Whitefoot.InfixOp) (x y r : Owned) : Owned :=
  match op with
  | .compare .eq => Owned.bool (eqValue x y)
  | .compare .ne => Owned.bool (neqValue x y)
  | _ => r

/-- Go on from the value of an expression that calls no function of the
program. -/
def withExpr {Q : Type} (p : Whitefoot.Program) (act : ActId) (scope : List (String × String))
    (e : Whitefoot.Expr) (k : Owned → Row Q) : Row Q :=
  match e with
  | .atom a => withAtom act scope a k
  | .bool b => k (Owned.bool b)
  | .infix a op b =>
    withAtom act scope a fun x => withAtom act scope b fun y =>
      match toValue x, toValue y with
      | some vx, some vy => fromEval (Whitefoot.evalInfix op vx vy) fun r => k (infixResult op x y r)
      | _, _ => .outside "an operation on a value outside the fragment"
  | .op o as =>
    withAtoms act scope as fun xs =>
      match xs.mapM toValue with
      | some vs => fromEval (Whitefoot.evalOp o vs) k
      | none => .outside "an operation on a value outside the fragment"
  | .call path targs as =>
    match p.callee? path, targs, as with
    | some .exitStatus, [], [("code", a)] =>
      withAtom act scope a fun x =>
        match x with
        | .int 8 false c => k (statusV c)
        | _ => .outside "exit_status takes a u8 code"
    | some .arrayFilled, [.ty (.int t), .nat n], [("value", a)] =>
      withAtom act scope a fun x =>
        match x with
        | .int bits signed v =>
          if bits == t.bits && signed == t.signed then
            k (Owned.agg false 0 (Parts.ofList (List.replicate n (some (Owned.int bits signed v)))))
          else .outside "array_filled's value is not of its element type"
        | _ => .outside "array_filled's value is not an integer"
    | _, _, _ => .outside "a call that does not resolve, or a function call outside a call position"

/-- The function of the program an expression calls, with its arguments. -/
def callOf (p : Whitefoot.Program) : Whitefoot.Expr →
    Option (Whitefoot.FnDecl × List (String × Whitefoot.Atom))
  | .call path _ as =>
    match p.callee? path with
    | some (.fn g) => some (g, as)
    | _ => none
  | _ => none

/-- The first point of a function, with what the walk to it passes. -/
def entryWith (g : Whitefoot.FnDecl) : Pt × List Passed :=
  match resumeAtWith g.body 4 [] 0 with
  | some (pos, passed) => ({ fn := g.name, pos }, passed)
  | none => ({ fn := g.name, pos := [0] }, [])

/-- The first point of a function. -/
def entryOf (g : Whitefoot.FnDecl) : Pt := (entryWith g).1

/-- Go on from the place a `set` target names. -/
def withTarget {Q : Type} (act : ActId) (scope : List (String × String)) (t : Whitefoot.Target)
    (k : Place → Row Q) : Row Q :=
  match t with
  | .var x =>
    match List.lookup x scope with
    | some r => k (Place.binding act r)
    | none => .outside s!"the name {x} is not in scope"
  | .index x off =>
    withAtom act scope off fun i =>
      match i, List.lookup x scope with
      | .int 64 false n, some r => k ⟨.binding act r, [n.toNat]⟩
      | _, none => .outside s!"the name {x} is not in scope"
      | _, _ => .outside "a subscript offset is not a u64"

/-- The provisional row at a point, for an activation, each point it goes to
made by `mk` from the point and what the walk to it passes. -/
def rowOfWith {Q : Type} (mk : Pt → List Passed → Q) (p : Whitefoot.Program) (pt : Pt)
    (act : ActId) : Row Q :=
  match p.fn? pt.fn with
  | none => .outside s!"no function {pt.fn}"
  | some f =>
    match stmtAt f.body pt.pos with
    | none => .outside "a function body falls through"
    | some s =>
      let scope := scopeAt f pt.pos
      let tmp := Place.binding act "%result"
      let point := fun (q : Whitefoot.Pos × List Passed) => mk { fn := pt.fn, pos := q.1 } q.2
      let jump : Option (Whitefoot.Pos × List Passed) → Row Q := fun q =>
        match q with
        | some q => .finish (.goto (point q))
        | none => .outside "a function body falls through"
      let next := followingWith f.body pt.pos
      let branch : Owned → Row Q := fun v =>
        match v with
        | .agg false 1 .nil => jump (enterWith f.body pt.pos 0)
        | .agg false 0 .nil => jump (enterWith f.body pt.pos 1)
        | _ => .outside "an if condition that is not a Bool"
      let callTo : Whitefoot.FnDecl → List (String × Whitefoot.Atom) → Option Place → Option Q →
          Row Q := fun g as dest resume =>
        withArgs act scope as fun args =>
          match resume with
          | some r =>
            let (e, passed) := entryWith g
            .finish (.call (mk e passed) args dest r)
          | none => .outside "a function body falls through"
      let again : Q := mk { pt with phase := 1 } []
      match s, pt.phase with
      | .let_ x e, 0 =>
        let place := Place.binding act (binderName x pt.pos)
        match callOf p e with
        | some (g, as) => callTo g as (some place) (next.map point)
        | none => withExpr p act scope e fun v => .write place (.owned v) (jump next)
      | .set t e, 0 =>
        match callOf p e with
        | some (g, as) => callTo g as (some tmp) (some again)
        | none =>
          withExpr p act scope e fun v => withTarget act scope t fun q => .write q (.owned v) (jump next)
      | .set t _, 1 => .consume tmp fun h => withTarget act scope t fun q => .write q h (jump next)
      | .call e, 0 =>
        match callOf p e with
        | some (g, as) => callTo g as none (next.map point)
        | none => withExpr p act scope e fun _ => jump next
      | .ret e, 0 =>
        match callOf p e with
        | some (g, as) => callTo g as (some tmp) (some again)
        | none => withExpr p act scope e fun v => .finish (.ret (some v))
      | .ret _, 1 =>
        .consume tmp fun h =>
          match h with
          | .owned v => .finish (.ret (some v))
          | _ => .outside "a return of a reference"
      | .if_ c _ _ _, 0 =>
        match callOf p c with
        | some (g, as) => callTo g as (some tmp) (some again)
        | none => withExpr p act scope c branch
      | .if_ _ _ _ _, 1 =>
        .consume tmp fun h =>
          match h with
          | .owned v => branch v
          | _ => .outside "an if condition that is not a Bool"
      | .loop _ _ _, 0 => jump (enterWith f.body pt.pos 0)
      | .brk l, 0 =>
        match enclosingLoop f.body pt.pos l with
        | some q => jump (followingWith f.body q)
        | none => .outside "a break outside its loop"
      | .cont l, 0 =>
        match enclosingLoop f.body pt.pos l with
        | some q => jump (enterWith f.body q 0)
        | none => .outside "a continue outside its loop"
      | .invariant _ _, _ => jump next
      | _, _ => .outside "no row at this point"

/-- The provisional row at a point, for an activation. -/
def rowOf (p : Whitefoot.Program) (pt : Pt) (act : ActId) : Row Pt :=
  rowOfWith (fun q _ => q) p pt act

instance : Code Prog Pt where
  entry c :=
    match c.program.fn? "main" with
    | some f => entryOf f
    | none => { fn := "main", pos := [] }
  rowAt c pt act := rowOf c.program pt act

end Fixture
