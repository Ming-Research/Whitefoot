module

/-!
# What the module judgments read (part L13)

Chapter 5's judgments read a program through a view of its records: the
graph records, the directory tree the host gives, and for each source record
its items, aliases, the paths and field selections it writes, the names its
public signatures mention, and what each function writes of calls and types.
The view is the interface between this part and the parts that derive and
type a record: part L2's derivation and part L3's and L6's typing project
their trees to it. Each declaration holds its typing results separately for
each module whose records include the file [PROG-2, MOD-2].

The view also holds what chapter 6's rules read of a record as it is
written (part L3): each declaration's capability modifier and `opaque`, its
written types and generic list, an interface's members, a binding's
entries, a const's written value, and a function body's statements. Each
fact is held once: the tokens MOD-15 compares are rendered from the written
types (`TyW.toks`), and the local names TYPE-6 and MOD-4 read are written by
one walk (`DeclView.localDecls`).

Sites are positions in the bound unit (DIAG-1): a record and a byte
span in it. Which rejection a check reports among several is DIAG-4's choice,
which `Select` in `Composition.lean` stands for.
-/

@[expose] public section


namespace Kernel

/-- A declaration's capability modifier [TYPE-2]: none, `nocopy` or `nodrop`,
at most one of them, as the grammar writes it [GRAM-2]. -/
inductive Modifier where
  | none
  | nocopy
  | nodrop
  deriving DecidableEq, Repr, Inhabited

end Kernel

namespace Kernel.Modules

/-- A directory the host reaches, as the components of its path from a
point the reader chooses. Two bindings reach one package exactly when they
reach one `DirId` [MOD-11]. -/
abbrev DirId := List String

/-- A file: its directory and its name. -/
abbrev FileId := DirId × String

/-- A position in the bound unit: a record and a half-open byte span. -/
structure Site where
  file : FileId
  start : Nat := 0
  stop : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The first component of a written path: `pkg`, `std`, an IDENT (a bound
package name or a module alias of the record), or none, for a name written
alone, which the record's own scope resolves. -/
inductive Root where
  | pkg
  | std
  | ident (name : String)
  | here
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A written path: its root and the components after it, the final name
included. -/
structure Path where
  root : Root
  comps : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A module's identity: its package, which is the package's root directory
[MOD-11], and the path below that root that its graph row registers. -/
structure ModId where
  pkg : DirId
  path : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Graph records -/

/-- A `package_decl`: `package name = "location";`. -/
structure Binding where
  name : String
  location : String
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `module_row`: the module it registers and its written dependencies. -/
structure Row where
  path : Path
  deps : List (Path × Site)
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An `entry_decl`, with whether it writes `no_heap`. -/
structure EntryDecl where
  name : String
  path : Path
  noHeap : Bool := false
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A graph record as `graph_file` derives it [MOD-1, GRAM-2]. -/
structure GraphRecord where
  bindings : List Binding := []
  rows : List Row := []
  entries : List EntryDecl := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The directory tree the host gives: its directories, its regular files,
and each entry that is a symbolic link to a directory with the directory the
host reaches through it. A package's location is followed through this tree
as the host follows it [MOD-11]. -/
structure Host where
  dirs : List DirId := []
  files : List FileId := []
  links : List (DirId × DirId) := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Source records -/

/-- The kind of a top-level declaration. An opaque struct is a struct. -/
inductive DeclKind where
  | func
  | struct
  | enum
  | interface
  | binding
  | constDecl
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The lookup domain a position selects: a type name, a callee, or a value.
TYPE-6 (part L3) defines the domains and which compete; this part uses the
three that its paths select. -/
inductive Domain where
  | typeName
  | callable
  | value
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The domain a declaration of this kind is looked up in. -/
def DeclKind.domain : DeclKind → Domain
  | .func => .callable
  | .constDecl => .value
  | _ => .typeName

/-- A token of a written signature as MOD-15 compares it: a written path, a
binder or local name (a parameter, a generic parameter, a contract-local
binder or a contract definition), or any other token as written. A generic
literal is its text through the `_` and then the type its suffix names. -/
inductive STok where
  | path (p : Path)
  | binder (name : String)
  | lit (text : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A clause of a contract block, in written order. -/
inductive Clause where
  | requires (expr : List STok)
  | ensures (expr : List STok)
  | define (name : String) (expr : List STok)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A term of a const argument: a bare decimal literal or a name [CONST-1]. -/
inductive CTerm where
  | num (n : Nat)
  | name (s : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A const argument as CONST-1's fence writes it: a term, or one operation
over two terms, with the operator's bare spelling, its mode word (empty when
it has none) and the second term. -/
structure ConstW where
  left : CTerm
  op : Option (String × String × CTerm) := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A token of a written type in prefix order [GRAM-3]: a primitive type's
keyword; a type name or type path with how many type arguments follow it; a
const argument; a function argument with the counts of the trailing and
qualifying arguments, the qualifier's items appearing first; or the
brackets of a contiguous run, `[T]`, followed by
its element type, which a reference parameter writes after its marker. -/
inductive WTok where
  | prim (kw : String)
  | name (q : Path) (arity : Nat)
  | const (c : ConstW)
  | fnArg (q : Path) (arity : Nat) (qualifierArity : Nat := 0)
  | run
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A written type, a type argument or a function argument, in prefix
order. `Box<T>` is `[.name ⟨.here, ["Box"]⟩ 1, .name ⟨.here, ["T"]⟩ 0]`. -/
abbrev TyW := List WTok

/-- Whether a written path is one name written alone. -/
def Path.single? (q : Path) : Option String :=
  match q.root, q.comps with
  | .here, [n] => some n
  | _, _ => none

/-- A const argument's tokens for MOD-15: a name of a generic binder in
`gens` is that binder. -/
def ConstW.toks (gens : List String) (c : ConstW) : List STok :=
  let term : CTerm → STok := fun
    | .num n => .lit (toString n)
    | .name s => if gens.contains s then .binder s else .path ⟨.here, [s]⟩
  [term c.left] ++
    match c.op with
    | none => []
    | some (o, mode, r) => [.lit (o ++ mode), term r]

/-- A type name's token: a name written alone with no arguments that is one
of the generic binders `gens` is that binder, and any other name a path. -/
def nameTok (gens : List String) (q : Path) (k : Nat) : STok :=
  match q.single? with
  | some n => if k == 0 && gens.contains n then .binder n else .path q
  | none => .path q

/-- A function parameter `n` among the binders a signature is read with. No
name starts with `#`, so a type name or a value of the same spelling is not
this binder. -/
def functionBinder (n : String) : String := "#" ++ n

/-- A function argument's callable: a name written alone that is one of the
function parameters among `gens` is that binder, and any other callable is a
path. -/
def callableTok (gens : List String) (q : Path) : STok :=
  match q.single? with
  | some n => if gens.contains (functionBinder n) then .binder (functionBinder n) else .path q
  | none => .path q

/-- A written type's tokens as MOD-15 compares them: a name written alone
that is one of the generic binders in scope, `gens`, is that binder, so that
two signatures that rename a type, const or function parameter consistently
correspond; every other name or path is a path, and a primitive keyword is
itself. A type
with arguments carries their number, so the prefix order stays readable. -/
def TyW.toks (gens : List String) (t : TyW) : List STok :=
  t.flatMap fun
    | .prim kw => [.lit kw]
    | .name q k => nameTok gens q k :: (if k == 0 then [] else [.lit s!"<{k}>"])
    | .const c => c.toks gens
    | .fnArg q k a => [.lit "fn", callableTok gens q] ++
        (if a == 0 then [] else [.lit s!"qualifier<{a}>"]) ++
        (if k == 0 then [] else [.lit s!"<{k}>"])
    | .run => [.lit "[]"]

/-- A parameter: its name, its kind (`""` for value mode, `"&"` for a
reference kind [TYPE-8]) and its written type, the referent's for a
reference, a contiguous run being `.run` followed by its element type. -/
structure Param where
  name : String
  kind : String := ""
  ty : TyW
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A function signature that a generic list or an interface writes, `fn_sig`
[GRAM-2]: its parameters, results, effect row, whether it waits, whether it
is repeatable [REP-1], and its contract. It has no generic list of its own. -/
structure FnSigW where
  params : List Param := []
  results : List Param := []
  row : List STok := []
  waits : Bool := false
  repeatable : Bool := false
  clauses : List Clause := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A parameter of a generic list, `gparam` [GRAM-2]: a type parameter
(`kind` empty) with its bound as written, a TYPEID or a capability bound; a
const parameter (`"const"`) with its written integer type; a function
parameter (`"fn"`) with its signature, when the view holds it; or a group
introduction (`"interface"`) with the interface's path and the arguments it
writes for the interface's header parameters: in `binders` those that are one
name, one literal or one primitive type's keyword, in order, and in `others`
every other argument at its position, which is no fresh binder [FN-3]. -/
structure Generic where
  name : String
  kind : String := ""
  bound : Option String := none
  ty : TyW := []
  fnSig : Option FnSigW := none
  group : Option Path := none
  /-- The group path after `interface` when its span differs from the
  declaration's and the record has no separate use for it. -/
  groupSite : Option Site := none
  binders : List String := []
  others : List (Nat × TyW) := []
  /-- The complete written parameter, including its signature or group arguments. -/
  site : Option Site := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The binders a generic list declares, in order: each parameter's name and
each group introduction's binders. -/
def genericBinders (gs : List Generic) : List String :=
  gs.flatMap fun g => if g.kind == "interface" then g.binders else [g.name]

/-- A function's complete signature and contract, `doc` left out. -/
structure Sig where
  params : List Param := []
  results : List Param := []
  generics : List Generic := []
  row : List STok := []
  waits : Bool := false
  repeatable : Bool := false
  clauses : List Clause := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A field of a struct, or a payload field of an enum variant, with its
written type; a payload field names its variant. -/
structure FieldView where
  name : String
  isPublic : Bool := false
  readonly : Bool := false
  ty : TyW := []
  variant : Option String := none
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether a field is a payload field of a variant. -/
def FieldView.payload (f : FieldView) : Bool := f.variant.isSome

/-- A declaration's identity: its module and its name, or a prelude
declaration's name. -/
inductive DeclRef where
  | decl (m : ModId) (name : String)
  | prel (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-! Lean's derived `BEq` compares a constructor's fields as
`a1 == b1 && (a2 == b2 && ...)`, one field as `a1 == b1`, and two different
constructors as `false`. -/

theorem modId_eq_of_beq {a b : ModId} (h : (a == b) = true) : a = b := by
  rcases a with ⟨p1, q1⟩
  rcases b with ⟨p2, q2⟩
  have h2 : (p1 == p2 && q1 == q2) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [h2.1, h2.2]

theorem modId_beq_refl (a : ModId) : (a == a) = true := by
  rcases a with ⟨p1, q1⟩
  exact (show (p1 == p1 && q1 == q1) = true by simp)

instance : LawfulBEq ModId where
  eq_of_beq h := modId_eq_of_beq h
  rfl := modId_beq_refl _

theorem declRef_eq_of_beq {a b : DeclRef} (h : (a == b) = true) : a = b := by
  cases a with
  | decl m1 n1 =>
    cases b with
    | decl m2 n2 =>
      have h2 : (m1 == m2 && n1 == n2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.1, h2.2]
    | prel n2 =>
      have h2 : (DeclRef.decl m1 n1 == DeclRef.prel n2) = false := rfl
      rw [h2] at h
      cases h
  | prel n1 =>
    cases b with
    | decl m2 n2 =>
      have h2 : (DeclRef.prel n1 == DeclRef.decl m2 n2) = false := rfl
      rw [h2] at h
      cases h
    | prel n2 =>
      have h2 : (n1 == n2) = true := h
      rw [eq_of_beq h2]

theorem declRef_beq_refl (a : DeclRef) : (a == a) = true := by
  cases a with
  | decl m n => exact (show (m == m && n == n) = true by simp)
  | prel n => exact (show (n == n) = true by simp)

instance : LawfulBEq DeclRef where
  eq_of_beq h := declRef_eq_of_beq h
  rfl := declRef_beq_refl _

/-- A part of a type as typing gives it: a type parameter of the enclosing
function, by position, or a type former, named by its identity, with how many
arguments follow it in prefix order. -/
inductive TyTok where
  | param (k : Nat)
  | head (name : String) (arity : Nat)
  /-- A const argument's value, which a const parameter's position takes in
  an instance as a type parameter's position takes a type. -/
  | const (n : Nat)
  /-- A const argument that is no value yet: a const item's name, with no
  argument, or an operation, followed by its two operands. -/
  | constTerm (name : String) (args : Nat)
  /-- A function argument inside a nominal type that is a function parameter
  of the enclosing declaration, counted among its function parameters alone. -/
  | fnParam (k : Nat)
  /-- A function argument inside a nominal type: a function, how many type and
  const arguments follow it, its types first, and how many function arguments
  follow those. A declaration's identity stands here rather than its text, so
  no other head can equal it. -/
  | fn (r : DeclRef) (tys fns : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A type in prefix order. The type `Box<T>` written in a function with one
type parameter is `[head "Box" 1, param 0]`. A generic declaration's
parameters are numbered in one sequence, its type parameters first and then
its const parameters, so an instance's actuals are its type arguments and
then its const arguments. -/
abbrev TyRef := List TyTok

/-- A function-kind argument: a function-kind formal of the enclosing
function, by position; or a function with its type arguments, type then
const, and its own function-kind arguments, at any depth, which typing
resolved where the argument is written, in a call's list or in a binding's
entry (FN-2, FN-3, part L3). -/
inductive FnArg where
  | formal (k : Nat)
  | ref (r : DeclRef) (tys : List TyRef) (fns : List FnArg)
  deriving Repr, Inhabited

mutual
/-- Equality of function-kind arguments, constructor by constructor: Lean's
`DecidableEq` deriving does not cover a nested inductive (`Ty.beq`). -/
def FnArg.decEq : (a b : FnArg) → Decidable (a = b)
  | .formal k, .formal k' =>
    if h : k = k' then isTrue (by subst h; rfl) else isFalse (fun e => h (FnArg.formal.inj e))
  | .ref r tys fns, .ref r' tys' fns' =>
    if hr : r = r' then
      if ht : tys = tys' then
        match FnArg.decEqList fns fns' with
        | isTrue hf => isTrue (by subst hr; subst ht; subst hf; rfl)
        | isFalse hf => isFalse (fun e => hf (FnArg.ref.inj e).2.2)
      else isFalse (fun e => ht (FnArg.ref.inj e).2.1)
    else isFalse (fun e => hr (FnArg.ref.inj e).1)
  | .formal _, .ref .. => isFalse (fun e => nomatch e)
  | .ref .., .formal _ => isFalse (fun e => nomatch e)

def FnArg.decEqList : (a b : List FnArg) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => nomatch e)
  | _ :: _, [] => isFalse (fun e => nomatch e)
  | a :: as, b :: bs =>
    match withPtrEqDecEq a b (fun _ => FnArg.decEq a b) with
    | isFalse h1 => isFalse (fun e => h1 (List.cons.inj e).1)
    | isTrue h1 =>
      match FnArg.decEqList as bs with
      | isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h2 => isFalse (fun e => h2 (List.cons.inj e).2)
end

instance : DecidableEq FnArg := FnArg.decEq

/-- What an operation call is, for PROG-5's heap-allocating operations: a
construction record [OP-13], a row that grows a window [OP-10], or any other
operation. -/
inductive OpKind where
  | construction
  | growsWindow
  | other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The callee of a call a body writes: a function-kind formal of the
enclosing function, by position; a function path with the type arguments and
function-kind arguments typing gives it, each function-kind argument with its
own at any depth; or an operation with its declared result type before any
type argument is substituted. -/
inductive Callee where
  | formal (k : Nat)
  | func (p : Path) (tys : List TyRef) (fns : List FnArg)
  | op (kind : OpKind) (result : TyRef)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A call a function's body writes, in every branch. -/
structure CallView where
  callee : Callee
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Where a name or field selection is written [MOD-5]. -/
inductive Role where
  | body
  | contract
  | invariant
  | certificateStep
  | effectRow
  | fnFormal
  | signature
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What a use writes. `path` is a name or qualified path in the domain its
position selects; the field forms name the struct or enum whose fields they
select, which typing gives (TYPE-2, part L3), and the fields they name. -/
inductive UseKind where
  | path (domain : Domain) (p : Path)
  | field (owner : DeclRef) (variant : Option String) (name : String)
  | construct (owner : DeclRef) (variant : Option String) (named : List String)
  | destructure (owner : DeclRef) (variant : Option String) (named : List String) (rest : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Use where
  kind : UseKind
  role : Role := .body
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## What chapter 6 reads of a written declaration (part L3) -/

/-- A token of a const item's written value, `cvalue` [CONST-2], in prefix
order: a numeric literal's value with its suffix keyword (empty when it has
none), a float literal's text and suffix, the unit literal, a STRING, an
IDENT, a list of `n` cvalues, or a construction of a written type name with
its type arguments written bare, its variant for an enum, and its field
names, each followed by its cvalue in order. -/
inductive CVTok where
  | num (n : Int) (suffix : String)
  | float (text : String) (suffix : String)
  | unitLit
  | str (text : String)
  | ident (name : String)
  | list (n : Nat)
  | construct (q : Path) (targs : List TyW) (variant : Option String) (fields : List String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An entry of a binding, `fn_bind` [GRAM-2]: the member it binds, the
function it selects, and the arguments to the function and its qualifier. -/
structure BindEntry where
  member : String
  fn : Path
  targs : List TyW := []
  site : Site
  qualifier : List TyW := []
  qualifierSite : Option Site := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A member of an interface: its name, its signature and its site. -/
structure MemberView where
  name : String
  sig : FnSigW
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

mutual
/-- A step of a written place, `psuffix` [GRAM-5]: a field suffix (a field,
a measure, a window part or the page selector, which the base's type tells
apart), a payload step, a subscript with its offset atom, a range step with
its two bounds, or the referent step `^`. -/
inductive PStep where
  | field (name : String)
  | payload (variant field : String)
  | index (i : AtomW)
  | range (lo hi : AtomW)
  | referent
  deriving Repr, Inhabited

/-- A written place: its base name and its steps, in order. -/
structure PlaceW where
  base : String
  steps : List PStep := []
  site : Site
  deriving Repr, Inhabited

/-- An atom [GRAM-5]: a literal with its suffix (a written type, empty for
the unit literal), a place read, a `move` of a place, or a borrow `&place`. -/
inductive AtomW where
  | lit (text : String) (suffix : TyW) (site : Site)
  | read (p : PlaceW)
  | move (p : PlaceW)
  | borrow (p : PlaceW)
  deriving Repr, Inhabited
end

mutual
/-- Equality of steps, places and atoms, constructor by constructor: Lean's
`DecidableEq` deriving does not cover mutual types. -/
def PStep.decEq : (a b : PStep) → Decidable (a = b)
  | .field a, .field b => if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .payload a c, .payload b d =>
    if h : a = b ∧ c = d then isTrue (by rw [h.1, h.2]) else isFalse (by simpa using h)
  | .index a, .index b =>
    match AtomW.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .range a c, .range b d =>
    match AtomW.decEq a b, AtomW.decEq c d with
    | isTrue h, isTrue k => isTrue (by rw [h, k])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse k => isFalse (by simp [k])
  | .referent, .referent => isTrue rfl
  | .field _, .payload .. | .field _, .index _ | .field _, .range .. | .field _, .referent
  | .payload .., .field _ | .payload .., .index _ | .payload .., .range .. | .payload .., .referent
  | .index _, .field _ | .index _, .payload .. | .index _, .range .. | .index _, .referent
  | .range .., .field _ | .range .., .payload .. | .range .., .index _ | .range .., .referent
  | .referent, .field _ | .referent, .payload .. | .referent, .index _ | .referent, .range .. => isFalse nofun

def PStep.decEqList : (a b : List PStep) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match PStep.decEq a b, PStep.decEqList as bs with
    | isTrue h, isTrue k => isTrue (by rw [h, k])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse k => isFalse (by simp [k])
  | [], _ :: _ | _ :: _, [] => isFalse nofun

def PlaceW.decEq : (a b : PlaceW) → Decidable (a = b)
  | ⟨a, as, s⟩, ⟨b, bs, t⟩ =>
    match PStep.decEqList as bs with
    | isTrue k =>
      if h : a = b ∧ s = t then isTrue (by rw [h.1, h.2, k])
      else isFalse (by simp; intro x _ y; exact h ⟨x, y⟩)
    | isFalse k => isFalse (by simp [k])

def AtomW.decEq : (a b : AtomW) → Decidable (a = b)
  | .lit a t s, .lit b u r =>
    if h : a = b ∧ t = u ∧ s = r then isTrue (by rw [h.1, h.2.1, h.2.2]) else isFalse (by simpa using h)
  | .read a, .read b | .move a, .move b | .borrow a, .borrow b =>
    match PlaceW.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .lit .., .read _ | .lit .., .move _ | .lit .., .borrow _ | .read _, .lit .. | .read _, .move _
  | .read _, .borrow _ | .move _, .lit .. | .move _, .read _ | .move _, .borrow _ | .borrow _, .lit ..
  | .borrow _, .read _ | .borrow _, .move _ => isFalse nofun
end

instance : DecidableEq PStep := PStep.decEq
instance : DecidableEq PlaceW := PlaceW.decEq
instance : DecidableEq AtomW := AtomW.decEq

/-- A written call [GRAM-5]: its callee, the type arguments written bare
after a type name (`Pair<u8>(...)`, `E<u8>::V(...)`), the member or variant
after the callee's `::`, the type arguments written after `::` (`f::<u8>(...)`),
its arguments, each with its field or parameter name (empty in an atom
list), and its site. An operation's callee is its spelling. -/
structure CallW where
  /-- The starting marker alone, wherever the call occurs [WAIT-3]. -/
  spawnSite : Option Site := none
  callee : Path
  bare : List TyW := []
  member : Option String := none
  targs : List TyW := []
  args : List (String × AtomW) := []
  /-- The callee path alone for a call without a type argument list,
  when neither the call's site nor a separate use gives its span.
  With a list, its application head has a span in `argumentSites`. -/
  calleeSite : Option Site := none
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An expression [GRAM-5]: an atom, an infix operation over two atoms, or
a call. -/
inductive ExprW where
  | atom (a : AtomW)
  | infix (op : String) (l r : AtomW) (site : Site)
  | call (c : CallW)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An arm of a match: a variant with its field binders and whether it ends
in `..`, an integer literal, a const's name, or `else`; and the scope of its
body. -/
inductive ArmHead where
  | variant (name : String) (binds : List (String × String)) (rest : Bool)
  | lit (text : String) (suffix : TyW)
  | name (s : String)
  | otherwise
  deriving Repr, BEq, DecidableEq, Inhabited

structure ArmW where
  head : ArmHead
  inner : Nat
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One handle in written order. Its initializer is outside the scope of
all the state bindings, including the ones written earlier [SHARE-2]. -/
structure HandleW where
  name : String
  site : Site
  source : PlaceW
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A statement [GRAM-4], as chapter 6's rules read it. A statement that opens
blocks names each by `inner`, so the block's statements are those whose scope
is the statement's scope followed by `inner`.

- `letE x e`: `let x = e;`, an ordinary initializer; `letProp x e`: `let x =
  propagate e;`; `letValue x inner`: a value initializer whose deliveries are
  the `give` statements of its block.
- `letList xs c`: `let (x, y) = c;`.
- `letDestr q bare binds rest src moved`: a struct destructuring of `src`.
- `assign target e`: `set target = e;`, with whether the target's root is
  live where it is written, which liveness gives [LIV-1, part L4].
- `call c`: an expression statement.
- `ret es`, `give e`.
- `loop label inner`, `forLoop label x lo hi inner`, `brk label`, `cont
  label`.
- `ifS e inner other`: a conditional with its two blocks.
- `matchS e arms`. -/
inductive StmtKind where
  | letE (name : String) (e : ExprW)
  | letProp (name : String) (e : ExprW)
  | letValue (name : String) (inner : Nat)
  | letList (names : List String) (c : CallW)
  | letDestr (q : Path) (bare : List TyW) (binds : List (String × String)) (rest : Bool) (src : PlaceW)
      (moved : Bool)
  | assign (target : PlaceW) (e : ExprW) (rootLive : Bool)
  | call (c : CallW)
  | ret (es : List ExprW)
  | give (e : ExprW)
  | loop (label : Option String) (inner : Nat)
  | forLoop (label : Option String) (binder : String) (lo hi : AtomW) (inner : Nat)
  | brk (label : Option String)
  | cont (label : Option String)
  | ifS (e : ExprW) (inner other : Nat)
  | atomicS (handles : List HandleW) (inner : Nat)
  /-- The optional guard has its own point at the start of the inner scope. -/
  | guardS (e : ExprW)
  | matchS (e : ExprW) (arms : List ArmW)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A statement and the block it is in: the path of block indices from the
function's body, `[]`. -/
structure StmtW where
  scope : List Nat := []
  kind : StmtKind
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- DIAG-1 spans within an argument. A symbolic expression is evaluated
at the type argument of its concrete instantiation [CONST-1]. -/
structure ArgumentSites where
  argument : Site
  left : Option Site := none
  right : Option Site := none
  operator : Option Site := none
  instanceSite : Option Site := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The result of typing a declaration in one module (part L3). -/
structure DeclTyping where
  /-- Body calls with their type and function-kind arguments [FN-2, FN-6]. -/
  calls : List CallView := []
  /-- Parameter, result and value types, including released values [MOD-17]. -/
  types : List TyRef := []
  /-- Every type the declaration writes, each type argument included [PROG-5]. -/
  written : List (TyRef × Site) := []
  /-- Field selections, constructions and destructurings with their owners [MOD-5]. -/
  uses : List Use := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A proof or row root at its written occurrence. Locals refer to their
declaring statement and block, even in a proof at the end of that block. -/
inductive SelectionBase where
  | parameter (p : Param)
  /-- The result a route selects by its variant alone, among all the results
  [REL-5]. The type of each decides which one it is. -/
  | routed (results : List Param) (variant : String)
  | localAt (i : Nat) (scope : List Nat)
  | invariantSelf
  | constant
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SelectionStep where
  | field (variant : Option String) (name : String) (site : Site)
  | deref
  | index
  | range
  deriving Repr, BEq, DecidableEq, Inhabited

structure SelectionW where
  role : Role
  base : SelectionBase
  name : String
  site : Site
  steps : List SelectionStep
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A top-level declaration other than an alias. -/
structure DeclView where
  functionNameSite : Option Site := none
  kind : DeclKind
  name : String
  isPublic : Bool := false
  /-- A function item writes its body. -/
  body : Bool := false
  /-- A function declaration ends in its `doc` entry. -/
  doc : Bool := false
  variants : List String := []
  fields : List FieldView := []
  header : Sig := {}
  /-- The written names MOD-14 reads alongside typed selections from clauses
  and rows. These include the names that the parameter
  and result types, bounds, effect row, contract clauses and function-kind
  formals of a function, the type of a field or the type of a const write,
  each with the field it belongs to when it is a field's type. -/
  clientNames : List (Use × Option (Option String × String)) := []
  selections : List SelectionW := []
  typing : List (ModId × DeclTyping) := []
  /-- A struct's or enum's capability modifier, and whether a struct is
  `opaque` [TYPE-2]. -/
  modifier : Modifier := .none
  isOpaque : Bool := false
  /-- An interface's members, in source order [FN-3]. -/
  members : List MemberView := []
  /-- A binding's written interface application and its entries [FN-3]. -/
  bindsTo : Option (Path × List TyW) := none
  entries : List BindEntry := []
  /-- Spans within a written site for raw function arguments [FN-3].
  Index the fn tokens in prefix order within each item, taking written
  types, formal and member signatures, entry arguments, the binding
  application and initializer constructors in that order. A token
  sharing its item's site omits it. -/
  rawArgSites : List (Nat × Site) := []
  /-- The application in a raw function argument's member qualifier,
  indexed by the same raw token ordinal as `rawArgSites`. -/
  rawQualifierSites : List (Nat × Site) := []
  /-- Written application or type number in `constRoots`, then token
  offset in prefix order. A separately stored application head occupies
  offset zero. Only spans equal to the enclosing span may be omitted. -/
  argumentSites : List ((Nat × Nat) × ArgumentSites) := []
  /-- A const item's written type and value [CONST-2]. -/
  constTy : TyW := []
  cvalue : List CVTok := []
  /-- A function's body, its statements in written order. -/
  stmts : List StmtW := []
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the declaration writes a generic list. -/
def DeclView.generic (d : DeclView) : Bool := !d.header.generics.isEmpty

/-- No results are available for a module that has not typed this declaration. -/
def DeclView.typingIn (d : DeclView) (m : ModId) : DeclTyping :=
  (d.typing.lookup m).getD {}

/-- The construct that declares a local name below a declaration's own name,
by TYPE-6's sorts: a generic list's type, const or function parameter, a
parameter of a function parameter's signature, a parameter, a result binder,
a contract definition, a local binding of any statement form (a binder, a
binder list's binder or a destructuring's binder), an arm's field binder, a
counted loop's binder and a loop's label. A group introduction's binder takes
the sort of the parameter it is written for. -/
inductive LocalSort where
  | typeParam
  | constParam
  | fnParam
  | sigParam
  | param
  | result
  | contractDef
  | binding
  | armBinder
  | atomicBinder
  | loopBinder
  | label
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Where a local name is declared: the declaration's header, its contract
included; the signature of the `k`-th entry of its generic list, its contract
included; or statement `i` of its body, in block `scope`, an arm's or a
loop's names belonging to its block `inner`. -/
inductive LocalPos where
  | header
  | sig (k : Nat)
  | stmt (i : Nat) (scope : List Nat) (inner : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A local name a declaration declares below its own name [TYPE-6]: its
spelling, the domain it is looked up and competes in (none for a label,
which no domain of this part holds), the construct that declares it, where,
for a destructuring's or an arm's binder its field and the binders before it,
and its site. -/
structure LocalName where
  name : String
  domain : Option Domain
  sort : LocalSort
  pos : LocalPos
  field : Option (String × List String) := none
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether a spelling is a TYPEID, which starts with an uppercase letter
[GRAM-1]. -/
def isTypeId (s : String) : Bool :=
  match s.toList.head? with
  | some c => c.isUpper
  | none => false

/-- GRAM-5 writes a member after the TYPEID of its group. A module path
ending in an ordinary function has no such qualifier. -/
def Path.memberQualifier? (q : Path) : Option Path :=
  if q.comps.length < 2 then none
  else if q.comps.dropLast.getLast?.any isTypeId then some { q with comps := q.comps.dropLast }
  else none

/-- The sort and domain of a group introduction's binder. The binder is
written for one header parameter of the interface: a type binder for a type
parameter and a const binder for a const parameter [FN-3], and a type
parameter is a TYPEID and a const parameter an IDENT [GRAM-2], so its
spelling gives which. -/
def groupBinder (b : String) : LocalSort × Domain :=
  if isTypeId b then (.typeParam, .typeName) else (.constParam, .value)

/-- The name a contract clause defines, if it is a definition. -/
def Clause.defined : Clause → Option String
  | .define n _ => some n
  | _ => none

/-- Every local name a declaration declares below its own name, in written
order: its generic list, a group introduction's binders included; the
parameters and contract definitions of each function parameter's signature;
its parameters, its result binders and its contract's definitions; and the
binders, binder lists, destructurings, counted-loop binders, labels and arm
field binders of its body. This is the one statement of which construct
declares which name: TYPE-6's locals (part L3) and the local names MOD-4
reads (`RecordView.locals`) are both built from it. -/
def DeclView.localDecls (d : DeclView) : List LocalName :=
  let numbered {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).zip l
  let hdr (name : String) (domain : Domain) (sort : LocalSort) : LocalName :=
    { name, domain := some domain, sort, pos := .header, site := d.site }
  let gens := d.header.generics.flatMap fun g =>
    if g.kind == "interface" then g.binders.map fun b => hdr b (groupBinder b).2 (groupBinder b).1
    else if g.kind == "const" then [hdr g.name .value .constParam]
    else if g.kind == "fn" then [hdr g.name .callable .fnParam]
    else [hdr g.name .typeName .typeParam]
  let sigs := (numbered d.header.generics).flatMap fun (k, g) =>
    match g.fnSig with
    | some s =>
      let one (name : String) (sort : LocalSort) : LocalName :=
        { name, domain := some .value, sort, pos := .sig k, site := d.site }
      s.params.map (one ·.name .sigParam) ++ (s.clauses.filterMap Clause.defined).map (one · .contractDef)
    | none => []
  let ps := d.header.params.map fun x => hdr x.name .value .param
  let rs := d.header.results.map fun x => hdr x.name .value .result
  let defs := (d.header.clauses.filterMap Clause.defined).map fun n => hdr n .value .contractDef
  let body := (numbered d.stmts).flatMap fun (i, s) =>
    let one (x : String) (sort : LocalSort) (inner : Nat) : LocalName :=
      { name := x, domain := some .value, sort, pos := .stmt i s.scope inner, site := s.site }
    let fields (bs : List (String × String)) (sort : LocalSort) (inner : Nat) (site : Site) : List LocalName :=
      (numbered bs).map fun (k, (fld, b)) =>
        { name := b, domain := some .value, sort, pos := .stmt i s.scope inner,
          field := match sort with
            | .armBinder => some (fld, (bs.take k).map (·.2))
            | _ => none,
          site }
    let labelOf (l : Option String) (inner : Nat) : List LocalName :=
      match l with
      | some x => [{ name := x, domain := none, sort := .label, pos := .stmt i s.scope inner, site := s.site }]
      | none => []
    match s.kind with
    | .letE x _ | .letProp x _ | .letValue x _ => [one x .binding 0]
    | .letList xs _ => xs.map (one · .binding 0)
    | .letDestr _ _ bs _ _ _ => fields bs .binding 0 s.site
    | .forLoop l x _ _ inner => one x .loopBinder inner :: labelOf l inner
    | .loop l inner => labelOf l inner
    | .atomicS hs inner => hs.map fun h => { (one h.name .atomicBinder inner) with site := h.site }
    | .matchS _ arms => arms.flatMap fun a =>
      match a.head with
      | .variant _ bs _ => fields bs .armBinder a.inner a.site
      | _ => []
    | _ => []
  gens ++ sigs ++ ps ++ rs ++ defs ++ body

/-- An alias: its IDENT or TYPEID, whether that is a TYPEID, and its path. -/
structure AliasView where
  name : String
  upper : Bool
  path : Path
  /-- The right-hand path when its span differs from the alias's [MOD-10]. -/
  pathSite : Option Site := none
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A record's items in written order. -/
inductive ItemView where
  | heap (site : Site)
  | aliasItem (a : AliasView)
  | decl (d : DeclView)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The tokens MOD-13 reads at a no-row frontier of a call: a projection of
the record's tokens onto the classes it tells apart. -/
inductive Tok where
  | pkg
  | std
  | ident (s : String)
  | colons
  | lparen
  | other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A no-row frontier [GRAM-1] at a decision of a `call` that an `expr` or
`affine_factor` derives, or of its `callee` or `callee_path`: the tokens from
the call's first token through the end of the record, and how many of them
the call consumed. Part L2's derivation finds these. -/
structure Frontier where
  tokens : List Tok
  consumed : Nat
  /-- Whether the frontier was met in the complete derivation stage rather
  than in segment judgment's segment derivation step. -/
  complete : Bool := false
  site : Site
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One source record. -/
structure RecordView where
  items : List ItemView := []
  /-- Written uses. Typing supplies additional uses in each declaration. -/
  uses : List Use := []
  frontiers : List Frontier := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The local declarations of the record's declarations that may shadow a
name of the record's scope, each with its domain: every local name, a result
binder included, but a label, which no domain of this part holds [TYPE-6]. -/
def RecordView.locals (r : RecordView) : List (String × Domain) :=
  (r.items.filterMap fun
    | .decl d => some d
    | _ => none).flatMap fun d =>
      d.localDecls.filterMap fun l => l.domain.map (l.name, ·)

/-- Which program the build checks: a source bundle, its records in order
[PROG-2], or the module program whose graph record is in a directory
[MOD-1]. -/
inductive Main where
  | bundle (records : List FileId)
  | graph (root : DirId)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A program as the module judgments read it: the host's tree, the
standard library's root, the graph record each directory holds, the view of
each source record, and what the build checks. -/
structure Program where
  host : Host
  stdRoot : DirId
  graphs : List (DirId × GraphRecord)
  records : List (FileId × RecordView)
  main : Main
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the module judgments take from other parts, fixed before any
program. -/
structure Params where
  /-- Whether a type's own storage is on the heap: its row of the type
  property table [TYPE-12] (part L3). -/
  ownStorageOnHeap : TyRef → Bool
  /-- The parts a value of a type holds as itself, a field, a payload field
  or an element, private fields included: TYPE-12's Parts cell (part L3). -/
  partStep : TyRef → List TyRef

/-! ## Rejections -/

/-- The stages of DIAG-4 in their order, the target stage left out: it adds
no source rejection. DIAG-4 orders rejections by them. -/
inductive Stage where
  | graphFormation
  | segmentDerivation
  | completeDerivation
  | canonicalRendering
  | contractPresence
  | declarationPlacement
  | moduleForms
  | inventory
  | resolution
  | signatureClosure
  | interfaceCorrespondence
  | semantic
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A stage's place in DIAG-4's order, from 1. -/
def Stage.index : Stage → Nat
  | .graphFormation => 1
  | .segmentDerivation => 2
  | .completeDerivation => 3
  | .canonicalRendering => 4
  | .contractPresence => 5
  | .declarationPlacement => 6
  | .moduleForms => 7
  | .inventory => 8
  | .resolution => 9
  | .signatureClosure => 10
  | .interfaceCorrespondence => 11
  | .semantic => 12

/-- A rejection: the rule it cites, its site, and its payload. -/
structure Rejection where
  rule : String
  site : Site
  payload : List String := []
  /-- What the rule states of the repair the rejection carries, when its
  Rejection line names one; DIAG-5 selects its alternatives. -/
  repair : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

end Kernel.Modules
