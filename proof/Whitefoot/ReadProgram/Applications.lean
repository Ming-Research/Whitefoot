module

public import Whitefoot.Arrivals
public import Whitefoot.Delivery
public import Whitefoot.OwnStatements
public import Whitefoot.Prelude.LinkedSource
public import Whitefoot.ReadProgram.Bound
public import Whitefoot.Realizes
public import Whitefoot.StateSources

/-!
# The functions with no source body that a program calls (FN-2, FN-6, PRE-1)

A call of a prelude function or of a host module's has no function of the
source. Each instance of a prelude function that a body calls is one
application, whose name is `instanceName`'s as every other instance's is, and a
host function has the name of its own instance. The rows, the states and the
boundaries all find it by that name. Chapter 6 gives the arguments a call
supplies, those it infers for a window operation among them [OP-10].

A call through a function parameter or a bound member runs the function that
the instance of its caller was given for it, and is judged by the formal
[FN-5]. Where that function has no body in the source, the call is one of its
instance as a direct call is. Each such call is listed with its formal, and is
read only where the listed bindings lead from the formal to the function.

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

/-- A call through a formal: the function it is written in, the offset of its
callee in the source, the formal it is judged by and the function it runs. -/
structure FormalCall where
  site : Modules.Site
  caller : String
  offset : Nat
  formal : String
  target : String
  deriving BEq

/-- What a call through a formal bound to a function calls where the source has
no body of it, and nothing where it has one. The outer option is none where
the function does not read. -/
def boundCallee (b : Built) : FnTy → Option (Option ((Prelude.Application × Prelude.Specialization) ⊕ Callable))
  | .param _ => none
  | .fn r ts cs fs =>
    match r with
    | .prel n => (suppliedAt b.parts n ⟨ts, cs, fs⟩).map fun a => some (.inl a)
    | _ =>
      if (Modules.definitionOf b.parts.raw r).isSome then some none else
        match b.callables.filter fun h => h.inst.fn == r with
        | [h] => some (some (.inr h))
        | _ => none

/-- A host function a formal is bound to is listed and has no source body. -/
theorem bound_host {b : Built} {t : FnTy} {h : Callable}
    (got : boundCallee b t = some (some (.inr h))) :
    h ∈ b.callables ∧ Modules.definitionOf b.parts.raw h.inst.fn = none := by
  unfold boundCallee at got
  split at got
  · cases got
  split at got
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
  · split at got
    · cases got
    · rename_i missing
      split at got
      · rename_i a unique
        cases got
        have kept := List.mem_filter.mp (unique.symm ▸ (show h ∈ [h] by simp))
        exact ⟨kept.1, by rw [eq_of_beq kept.2]; simpa using missing⟩
      · cases got

/-- The name of a function a formal is bound to. -/
def boundName (b : Parts) : FnTy → Option String
  | .param _ => none
  | .fn r ts cs fs =>
    match r with
    | .prel n => (suppliedAt b n ⟨ts, cs, fs⟩).map (·.1.id)
    | _ => ((⟨ts, cs, fs⟩ : ClosedArgs).instAt r).map b.name

/-- The formal a call in the body of an instance goes through, and the function
it runs. -/
def throughAt (b : Built) (i : Inst) (pt : Nat) (c : CallW) : Option (FormalAt × FnTy) :=
  (functionWriter b.parts i).bind (·.through pt c)

/-- Where the calls of a declaration are written: its nodes in the record, and
each callee of its source by the offset it has in the record. -/
structure CalleePlaces where
  file : FileId
  nodes : List Tree
  callees : List (Nat × Nat)

def calleePlaces (b : Built) (tree : Option Tree) (f : FileId) (d : DeclView) : CalleePlaces where
  file := f
  nodes := ((declarationNode b.parts.trees f d).map Tree.subtrees).getD []
  callees := (((tree.map Tree.subtrees).getD []).filter (·.prod == "callee")).filterMap fun n =>
    n.tokens.head?.map fun t => ((b.spread.back t.start t.stop).2.1, t.start)

/-- The offset in the source of a call's callee. -/
def CalleePlaces.offset? (s : CalleePlaces) (c : CallW) : Option Nat :=
  ((s.nodes.find? fun n => n.prod == "call" && nodeSpan s.file n == c.site).bind (child? · "callee")).bind fun n =>
    n.tokens.head?.bind fun t => s.callees.lookup t.start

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
      let places := calleePlaces b tree f d
      d.writtenCalls.filterMap fun (pt, c) =>
        let unread (form : ReadRecords.Form) : Option (OuterCall ⊕ Unread) := some (.inr { site := c.site, form })
        match calleeOf sc (some pt) c, places.offset? c with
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
        | some (.formal _), some offset | some (.member ..), some offset =>
          match (throughAt b i pt c).bind fun x => boundCallee b x.2 with
          | some none => none
          | some (some k) => some (.inl { site := c.site, caller := u.name, offset, called := k })
          | none => unread .unlistedBinding
        | some (.construct ..), _ | some (.op _), _ => none
        | _, _ => unread .unreadApplication

/-- The calls through a formal that the body of one unit writes. -/
def unitFormals (b : Built) (u : Piece) (tree : Option Tree) : List FormalCall :=
  match u.inst with
  | none => []
  | some i =>
    match Modules.definitionOf b.parts.raw i.fn with
    | none => []
    | some (_, f, d) =>
      let places := calleePlaces b tree f d
      d.writtenCalls.filterMap fun (pt, c) => do
        let (x, a) ← throughAt b i pt c
        return { site := c.site, caller := u.name, offset := ← places.offset? c, formal := x.name
                 target := ← boundName b.parts a }

/-- Whether a name is none that the readers make themselves. -/
def plainParam (x : String) : Bool :=
  (referentBinding x).isNone && !declaredInBody x && !isEntryName x && !machineName x

/-- Whether a signature's parameters have distinct plain names [TYPE-6]. The
inventory of a declaration's names holds none of an interface member's. -/
def Callable.namesFormed (c : Callable) : Bool :=
  decide (c.params.map Prod.fst).Nodup && (c.params.map Prod.fst).all plainParam

/-- Whether the listed bindings lead from the formal of a call to the function
it runs, and the formal has a declaration of its own with distinct names. -/
def FormalCall.linked (b : Built) (links : List (String × String)) (c : FormalCall) : Bool :=
  (b.callable? c.formal).any Callable.namesFormed && c.formal != c.target && leadsTo links c.formal c.target

/-- The calls through a formal of the program. -/
def formalCalls (b : Built) : List FormalCall := b.units.flatMap fun (u, tree) => unitFormals b u tree

/-- The links of the listed bindings, for a program with such a call. -/
def callLinks (b : Built) (through : List FormalCall) : List (String × String) :=
  if through.isEmpty then [] else bindingLinks b.parts (bindingsWritten b)

theorem callLinks_of {b : Built} {through : List FormalCall} {c : FormalCall} (mem : c ∈ through) :
    callLinks b through = bindingLinks b.parts (bindingsWritten b) := by
  cases through with
  | nil => cases mem
  | cons => rfl

/-- What the program reads of its calls of functions with no source body: each
such call, each application once with its boundary, and what is unread. `bound`
holds the applications that a binding names, whether or not a call does.
`formals` holds the calls through a formal, whatever they run. -/
structure Outer where
  calls : List OuterCall
  apps : List (Prelude.Application × Prelude.Specialization)
  unread : List Unread
  bound : List (Prelude.Application × Prelude.Specialization) := []
  formals : List FormalCall := []

def outerOf (b : Built) : Outer :=
  let found := b.units.flatMap fun (u, tree) => unitCalls b u tree
  let calls := found.filterMap Sum.getLeft?
  let named := calls.filterMap (·.called.getLeft?)
  let through := formalCalls b
  let links := callLinks b through
  { calls
    apps := named.foldr (init := []) fun a as => if as.any (·.1.id == a.1.id) then as else a :: as
    unread := found.filterMap Sum.getRight? ++
      (through.filter (!·.linked b links)).map (fun c => { site := c.site, form := .unlistedBinding })
    bound := b.supplied
    formals := through }

theorem outerOf_bound (b : Built) : (outerOf b).bound = b.supplied := rfl

private theorem formal_linked {b : Built} (read : (outerOf b).unread = []) {c : FormalCall}
    (mem : c ∈ (outerOf b).formals) : c.linked b (callLinks b (formalCalls b)) = true := by
  have here : c ∈ formalCalls b := mem
  have none_ := List.filter_eq_nil_iff.1
    (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 read).2) c here
  simpa using none_

/-- In a program with nothing unread, the formal of each call through one has a
declaration whose parameters have distinct plain names. -/
theorem formals_named {b : Built} (read : (outerOf b).unread = []) {c : FormalCall}
    (mem : c ∈ (outerOf b).formals) :
    ∃ d, b.callable? c.formal = some d ∧ d.namesFormed = true := by
  have linked := formal_linked read mem
  unfold FormalCall.linked at linked
  have named := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp linked).1).1
  cases found : b.callable? c.formal with
  | none => rw [found] at named; simp at named
  | some d => rw [found] at named; exact ⟨d, rfl, named⟩

/-- In a program with nothing unread, a chain of listed bindings leads from the
formal a call is judged by to the function the call runs [FN-5, REL-6]. -/
theorem formals_chained {b : Built} (read : (outerOf b).unread = []) {c : FormalCall}
    (mem : c ∈ (outerOf b).formals) :
    (b.callable? c.formal).isSome = true ∧ c.formal ≠ c.target ∧
      Chain (bindingLinks b.parts (bindingsWritten b)) c.formal c.target := by
  have here : c ∈ formalCalls b := mem
  have linked := formal_linked read mem
  rw [callLinks_of here] at linked
  unfold FormalCall.linked at linked
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at linked
  obtain ⟨d, found, _⟩ := formals_named read mem
  exact ⟨by rw [found]; rfl, linked.1.2, leadsTo_chain linked.2⟩

/-- A host function as chapter 9 and the rows hold one [HOST-3]. -/
def Built.hostFn (b : Built) (c : Callable) : Option (Fn Ty RelClause) :=
  (b.boundary? c).map fun boundary => { name := c.name, boundary, body := none, host := true }

/-- The ordinal of a supplied definition in the linked code. -/
def Outer.indexOf? (o : Outer) (name : String) : Option Nat :=
  o.apps.findIdx? (·.1.id == name)

/-- The formal a call of the function `caller` goes through, by the offset of its
callee. -/
def Outer.formal? (o : Outer) (caller : String) (offset : Nat) : Option String :=
  (o.formals.find? fun c => c.caller == caller && c.offset == offset).map (·.formal)

/-- The formal a call of the function `caller` goes through, by its site. -/
def Outer.formalSite? (o : Outer) (caller : String) (site : Modules.Site) : Option String :=
  (o.formals.find? fun c => c.caller == caller && c.site == site).map (·.formal)

/-- The declarations of the formals that calls go through, each once. No call
runs one: it states the boundary its calls are judged by [FN-5]. -/
def Outer.formalDecls (o : Outer) (b : Built) : List Callable :=
  (o.formals.map (·.formal)).eraseDups.filterMap b.callable?

/-- What each call names, as the linked source takes it. -/
def Outer.names (o : Outer) (b : Built) : List ((String × Nat) × Prelude.CallName) :=
  o.calls.filterMap fun c =>
    match c.called with
    | .inl a => (o.indexOf? a.1.id).map fun i => ((c.caller, c.offset), .supplied i)
    | .inr h => (b.hostFn h).map fun fn => ((c.caller, c.offset), .host fn (endsExecution b.parts.raw h.inst.fn))

/-- An application by its name in the source. -/
def Outer.app? (o : Outer) (fn : String) : Option (Prelude.Application × Prelude.Specialization) :=
  (o.apps ++ o.bound).find? (·.1.id == fn)

end Kernel.ReadProgram
