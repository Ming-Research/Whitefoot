import Whitefoot
import WhitefootProof.Parser
import Fixtures.OldFragment

/-!
# The old fragment's relations in part L7's language

The older model's parser reads a contract clause, a loop header invariant and
an invariant statement as one comparison of two affine expressions over
typed integer literals, bindings and element subscripts. `ofOld` gives it as
a relation of chapter 10, and `oldSetting` gives the relation language what
the old fragment's types give it: integer types, `Bool` with its two
variants, and `Array<T, N>` with its slots `0` to `N - 1` and its `len`
measure. The fragment has no references, no named consts, no struct or enum
types of its own and no operation rows in its relations, so those parts of
the setting are empty, and every reference is valid. A `let` declares no
type, so the type of each binding is the type of its initializer.
`Runs.lean` uses these to judge the formation of every relation of the
fragment's accept and run cases and to evaluate each owed instance during
their runs.
-/

namespace Fixture

open Kernel

/-- The older model's integer types by name. -/
def intTyNames : List (String × Whitefoot.IntTy) :=
  [("i8", .i8), ("i16", .i16), ("i32", .i32), ("i64", .i64),
   ("u8", .u8), ("u16", .u16), ("u32", .u32), ("u64", .u64)]

/-- The type of a width and signedness. -/
def oldInt (bits : Nat) (signed : Bool) : Whitefoot.Ty :=
  match intTyNames.find? fun (_, t) => t.bits == bits && t.signed == signed with
  | some (_, t) => .int t
  | none => .named ["int", toString bits, toString signed]

/-- The number of slots of an array value. -/
def slotsOf : Owned → Option Nat
  | .agg _ _ ps => some ps.length
  | _ => none

/-- What the old fragment's types give the relation language. -/
def oldSetting : RelSetting where
  Ty := Whitefoot.Ty
  sameTy a b := a == b
  named x :=
    if x == "bool" then some .bool
    else (List.lookup x intTyNames).map Whitefoot.Ty.int
  int := oldInt
  isInteger
    | .int _ => true
    | _ => false
  isEquality
    | .int _ | .bool | .unit => true
    | _ => false
  variants
    | .bool => some ["False", "True"]
    | _ => none
  field _ _ := none
  payloadField _ _ _ := none
  accessible _ _ := true
  referent _ := none
  element
    | .array t _ => some (.int t)
    | _ => none
  slot
    | .array _ n, w, z =>
      if decide (0 ≤ z) && decide (z < (n : Int)) && (slotsOf w).isSome then some z.toNat else none
    | _, _, _ => none
  hasMeasure ty m :=
    match ty with
    | .array _ _ => m == "len"
    | _ => false
  measure
    | .array _ n, "len", _ => some (n : Int)
    | _, _, _ => none
  History := Unit
  refValid _ _ := true
  rowType _ _ _ := none
  rowTotal _ _ := false
  rowQuery _ := false
  rowValue _ _ _ _ := none
  constant _ := none
  Carried := Unit
  carries _ := []

/-- An atom of the old fragment as a term. -/
def ofAtom : Whitefoot.Atom → Option Term
  | .int t v => some (.lit t.bits t.signed v)
  | .unit => none
  | .var x => some (.name x)
  | .index x off => (ofAtom off).map (Term.index (.name x))

/-- An affine expression of the old fragment as a term. -/
def ofAffine : Whitefoot.Affine → Option Term
  | .atom a => ofAtom a
  | .add a b => do pure (.add (← ofAffine a) (← ofAffine b))
  | .sub a b => do pure (.sub (← ofAffine a) (← ofAffine b))
  | .mul a b => do pure (.mul (← ofAffine a) (← ofAffine b))

/-- A comparison of the old fragment. -/
def ofCmp : Whitefoot.CmpOp → Cmp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

/-- A relation of the old fragment as a relation of chapter 10. -/
def ofOld (r : Whitefoot.Relation) : Option Rel := do
  pure (.cmp (ofCmp r.op) (← ofAffine r.lhs) (← ofAffine r.rhs))

/-- The type of an atom, given the types of the bindings in scope. -/
def atomTy (env : List (String × Whitefoot.Ty)) : Whitefoot.Atom → Option Whitefoot.Ty
  | .int t _ => some (.int t)
  | .unit => some .unit
  | .var x => List.lookup x env
  | .index x _ =>
    match List.lookup x env with
    | some (.array t _) => some (.int t)
    | _ => none

/-- The type of an initializer, given the types of the bindings in scope. -/
def exprTy (p : Whitefoot.Program) (env : List (String × Whitefoot.Ty)) :
    Whitefoot.Expr → Option Whitefoot.Ty
  | .atom a => atomTy env a
  | .bool _ => some .bool
  | .infix _ (.compare _) _ => some .bool
  | .infix _ (.arith _ .defined) _ => some .bool
  | .infix _ (.divide _ .defined) _ => some .bool
  | .infix a _ _ => atomTy env a
  | .op (.unary _ .defined) _ => some .bool
  | .op (.unary _ _) (a :: _) => atomTy env a
  | .op (.unary _ _) [] => none
  | .op _ _ => some .bool
  | .call path targs _ =>
    match p.callee? path, targs with
    | some (.fn g), _ => some g.resultTy
    | some .exitStatus, _ => some (.named ["std", "process", "ExitStatus"])
    | some .arrayFilled, [.ty (.int t), .nat n] => some (.array t n)
    | _, _ => none

/-- The types of the `let`s before index `i` of a block, newest first, onto
`env`. -/
def letTysBefore (p : Whitefoot.Program) :
    List Whitefoot.Stmt → Nat → Nat → List (String × Whitefoot.Ty) → List (String × Whitefoot.Ty)
  | [], _, _, env => env
  | s :: rest, j, i, env =>
    if j < i then
      let env := (match s with
        | .let_ x e =>
          match exprTy p env e with
          | some t => (x, t) :: env
          | none => env
        | _ => env)
      letTysBefore p rest (j + 1) i env
    else env

/-- The types of the bindings in scope at a position, by source name, newest
first, as `scopeIn` gives the bindings. -/
def scopeTysIn (p : Whitefoot.Program) :
    List Whitefoot.Stmt → Whitefoot.Pos → List (String × Whitefoot.Ty) → List (String × Whitefoot.Ty)
  | ss, [i], env => letTysBefore p ss 0 i env
  | ss, i :: k :: rest, env =>
    let env := letTysBefore p ss 0 i env
    match ss[i]? with
    | some (.if_ _ thn els _) => if k == 0 then scopeTysIn p thn rest env else scopeTysIn p els rest env
    | some (.loop _ _ lb) => scopeTysIn p lb rest env
    | _ => env
  | _, [], env => env

/-- The types of the bindings in scope at a position of a function. -/
def scopeTysAt (p : Whitefoot.Program) (f : Whitefoot.FnDecl) (pos : Whitefoot.Pos) :
    List (String × Whitefoot.Ty) :=
  scopeTysIn p f.body pos (f.params.reverse.map fun q => (q.name, q.ty))

/-- The parameters of a function with their types. -/
def paramTys (f : Whitefoot.FnDecl) : List (String × Whitefoot.Ty) :=
  f.params.map fun q => (q.name, q.ty)

/-- What chapter 9 gives a requirement or a postcondition of a function. -/
def contractCtx (f : Whitefoot.FnDecl) : PlaceCtx oldSetting :=
  { params := paramTys f, results := [(f.result, f.resultTy)] }

/-- What a loop header invariant or an invariant statement at a position
reads: the bindings live there, the parameters among them apart. A name is
a parameter where no `let` in scope declares it again. -/
def liveCtx (p : Whitefoot.Program) (f : Whitefoot.FnDecl) (pos : Whitefoot.Pos) :
    PlaceCtx oldSetting :=
  let binders := scopeAt f pos
  let isParam := fun (b : String × Whitefoot.Ty) =>
    List.lookup b.1 binders == some b.1 && f.params.any (·.name == b.1)
  let scope := scopeTysAt p f pos
  { params := scope.filter isParam, live := scope.filter (!isParam ·) }

/-- A relation of the old fragment, where it is written: its function, the
place, the position of its loop or its invariant statement (the body for a
contract clause), its name or number there, and the relation. -/
structure Written where
  fn : Whitefoot.FnDecl
  place : PlaceKind
  pos : Whitefoot.Pos
  name : String
  rel : Whitefoot.Relation

/-- The text that names a written relation in a report. -/
def Written.key (w : Written) : String :=
  let kind := match w.place with
    | .requirement => "requires"
    | .postcondition => "ensures"
    | .headerInvariant => "loop header invariant"
    | .localInvariant => "invariant statement"
    | .typeInvariant => "type invariant"
  s!"{w.fn.name}: {kind} {w.name}" ++ (if w.pos.isEmpty then "" else s!" at {w.pos}")

/-- The header invariants and invariant statements of the block at `b`, from
its statement at index `i`, in source order. -/
partial def blockRelations (f : Whitefoot.FnDecl) (b : Whitefoot.Pos) :
    Nat → List Whitefoot.Stmt → List Written
  | _, [] => []
  | i, s :: rest =>
    let here := b ++ [i]
    let inner : List Written :=
      match s with
      | .loop _ invs body =>
        invs.map (fun (n, r) =>
            ({ fn := f, place := .headerInvariant, pos := here, name := n, rel := r } : Written)) ++
          blockRelations f (here ++ [0]) 0 body
      | .if_ _ thn els _ => blockRelations f (here ++ [0]) 0 thn ++ blockRelations f (here ++ [1]) 0 els
      | .invariant n r => [{ fn := f, place := .localInvariant, pos := here, name := n, rel := r }]
      | _ => []
    inner ++ blockRelations f b (i + 1) rest

/-- Every relation a function writes: its requirements, its postconditions,
its loop header invariants and its invariant statements. -/
def fnRelations (f : Whitefoot.FnDecl) : List Written :=
  (f.requires.zipIdx.map fun (r, i) =>
      ({ fn := f, place := .requirement, pos := [], name := toString i, rel := r } : Written)) ++
    (f.ensures.zipIdx.map fun (r, i) =>
      ({ fn := f, place := .postcondition, pos := [], name := toString i, rel := r } : Written)) ++
    blockRelations f [] 0 f.body

/-- The place context a written relation is formed in. -/
def Written.ctx (p : Whitefoot.Program) (w : Written) : PlaceCtx oldSetting :=
  match w.place with
  | .requirement | .postcondition => contractCtx w.fn
  | _ => liveCtx p w.fn w.pos

/-- Whether a written relation is formed at its place [REL-5], and the
failure if not. -/
def Written.formation (p : Whitefoot.Program) (w : Written) : Except String Unit :=
  match ofOld w.rel with
  | none => .error "a relation over a value that is not an integer"
  | some r =>
    match statedFailure oldSetting (w.ctx p) w.place (.rel r) with
    | none => .ok ()
    | some e => .error s!"condition {e.condition}: {e.form}"

end Fixture
