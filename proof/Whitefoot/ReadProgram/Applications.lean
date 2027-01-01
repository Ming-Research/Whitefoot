module

public import Whitefoot.Delivery
public import Whitefoot.Prelude.LinkedSource
public import Whitefoot.ReadProgram.Callables

/-!
# The functions with no source body that a program calls (FN-2, FN-6, PRE-1)

A call of a prelude function or of a host module's has no function of the
source. Each instance of a prelude function that a body calls is one
application, whose name is `instanceName`'s as every other instance's is, and a
host function has the name of its own instance. The rows, the states and the
boundaries all find it by that name. Chapter 6 gives the arguments a call
supplies, those it infers for a window operation among them [OP-10].

A call in a clause is erased and has no row, so none is listed for it.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst FileId ModId DeclView CallW)
open ReadRecords (Unread child? nodeSpan)

/-- The relations' setting of the program's types and constants, which is all
that reading the measure of a clause asks for. -/
def Built.relationInput (b : Built) : ChapterInput where
  inv := b.inv
  symbolicLayout _ := (1, 1)
  order := {}
  consts := constantTable b.constants
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  constructed _ _ := none
  rowRefs _ := []
  component _ := []
  Carried := Empty
  carries _ := []
  carriedClause := Empty.elim
  accessible _ _ := true
  partDepth := 0

/-- The names of the program's constants in the source. -/
def Built.constantNames (b : Built) : List String := b.constants.map (constantName ·.id)

/-- The boundary chapter 9 reads of a function of the program. -/
def Built.boundary? (b : Built) (c : Callable) : Option (Boundary Ty RelClause) :=
  c.boundary b.relationInput.relSetting some b.constantNames

/-! ## The calls -/

/-- A call of a function with no source body: the function it is written in,
the offset of its callee in the source, and what it names. -/
structure OuterCall where
  site : Modules.Site
  caller : String
  offset : Nat
  called : (Prelude.Application × Prelude.Specialization) ⊕ Callable

/-- The function that ends the execution where its permitted histories have it
[HOST-2]. -/
def endsExecution (p : Modules.Program) (r : DeclRef) : Bool := r == .decl ⟨p.stdRoot, ["process"]⟩ "exit_now"

/-- The instance of a prelude function a call makes at the instance `i` of the
declaration that writes it, with what the prelude says of the function there. -/
def applicationOf (b : Parts) (cx : TCtx) (i : Inst) (pt : Nat) (c : CallW) (n : String) :
    Option (Prelude.Application × Prelude.Specialization) := do
  let f ← Prelude.function? n
  let (xs, φ) ← (Id.run ((Prelude.callArgs cx (some pt) c n (expandParams f.scope f.header.generics)).run {})).1
  let (σ, ρ) ← instanceArgs b.inv (typeBinders cx.sc.d.header.generics).length i.tys
  let ψ ← instanceFns b.inv i.fns
  let types := (XArg.types xs).map (·.subst σ ρ ψ)
  let consts := (XArg.consts xs).map (·.subst ρ)
  let fns ← instsOf (φ.map (·.subst σ ρ ψ))
  let id := b.name ⟨.prel n, types.map (Ty.toTyRef 0) ++ consts.map (CArg.toTyRef 0), fns⟩
  let s ← Prelude.specializationOf n types consts b.inv
  return ({ id, name := n, types, consts }, { s with fn := { s.fn with name := id } })

/-- Both first matches used by unitCalls, retaining the file and
declaration of the caller. -/
def linkedOffset (b : Built) (tree : Option Tree) (f : Modules.FileId)
    (d : Modules.DeclView) (site : Modules.Site) : Option Nat :=
  let nodes := ((declarationNode b.parts.trees f d).map Tree.subtrees).getD []
  let callees := (((tree.map Tree.subtrees).getD []).filter (·.prod == "callee")).filterMap fun n =>
    n.tokens.head?.map fun t => ((b.spread.back t.start t.stop).2.1, t.start)
  ((nodes.find? fun n => n.prod == "call" && nodeSpan f n == site).bind
    (child? · "callee")).bind fun n => n.tokens.head?.bind fun t => callees.lookup t.start

/-- The calls the body of one unit writes, `tree` being its declaration in the
source. -/
def unitCalls (b : Built) (u : Piece) (tree : Option Tree) : List (OuterCall ⊕ Unread) :=
  match u.inst with
  | none => []
  | some i =>
    match Modules.definitionOf b.parts.raw i.fn with
    | none => []
    | some (m, f, d) =>
      let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d
      let cx := (typeDecl sc b.parts.inv).2
      d.writtenCalls.filterMap fun (pt, c) =>
        let unread (form : ReadRecords.Form) : Option (OuterCall ⊕ Unread) := some (.inr { site := c.site, form })
        let offset := linkedOffset b tree f d c.site
        match calleeOf sc (some pt) c, offset with
        | some (.prelude "swap"), _ => none
        | some (.prelude n), some offset =>
          match applicationOf b.parts cx i pt c n with
          | some a => some (.inl { site := c.site, caller := u.name, offset, called := .inl a })
          | none => unread .unreadApplication
        | some (.source m' _ d'), some offset =>
          if (Modules.definitionOf b.parts.raw (.decl m' d'.name)).isSome then none else
            match b.callables.filter fun h => h.inst.fn == .decl m' d'.name with
            | [h] => some (.inl { site := c.site, caller := u.name, offset, called := .inr h })
            | _ => unread .unreadApplication
        | some (.formal _), _ | some (.member ..), _ => unread .boundCall
        | some (.construct ..), _ | some (.op _), _ => none
        | _, _ => unread .unreadApplication

/-- What the program reads of its calls of functions with no source body: each
such call, each application once with its boundary, and what is unread. -/
structure Outer where
  calls : List OuterCall
  apps : List (Prelude.Application × Prelude.Specialization)
  unread : List Unread

def outerOf (b : Built) : Outer :=
  let found := b.units.flatMap fun (u, tree) => unitCalls b u tree
  let calls := found.filterMap Sum.getLeft?
  let named := calls.filterMap (·.called.getLeft?)
  { calls
    apps := named.foldr (init := []) fun a as => if as.any (·.1.id == a.1.id) then as else a :: as
    unread := found.filterMap Sum.getRight? }

/-- A host function as chapter 9 and the rows hold one [HOST-3]. -/
def Built.hostFn (b : Built) (c : Callable) : Option (Fn Ty RelClause) :=
  (b.boundary? c).map fun boundary => { name := c.name, boundary, body := none, host := true }

/-- The ordinal of a supplied definition in the linked code. -/
def Outer.indexOf? (o : Outer) (name : String) : Option Nat :=
  o.apps.findIdx? (·.1.id == name)

/-- The linked name of one occurrence, keyed by caller and callee token. -/
def Outer.link (o : Outer) (b : Built) (c : OuterCall) : Option ((String × Nat) × Prelude.CallName) :=
  match c.called with
  | .inl a => (o.indexOf? a.1.id).map fun i => ((c.caller, c.offset), .supplied i)
  | .inr h => (b.hostFn h).map fun fn => ((c.caller, c.offset), .host fn (endsExecution b.parts.raw h.inst.fn))
/-- What each call names, as the linked source takes it. -/
def Outer.names (o : Outer) (b : Built) : List ((String × Nat) × Prelude.CallName) :=
  o.calls.filterMap (o.link b)

/-- An application by its name in the source. -/
def Outer.app? (o : Outer) (fn : String) : Option (Prelude.Application × Prelude.Specialization) :=
  o.apps.find? (·.1.id == fn)

end Kernel.ReadProgram
