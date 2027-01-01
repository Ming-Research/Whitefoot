module

public import Whitefoot.ReadProgram.Boundaries

/-!
# The source with the declarations its calls find outside it

A call of a library or host function finds no declaration among the source's
own. The source carries one for each such name, read from the application or
the host interface the call resolved to, so every reading of the source meets
the same declaration. A type in it takes the name that the source gives that
type.
-/

@[expose] public section


namespace Kernel.ReadProgram

/-- A type's identity in the assembled source, which declares every nominal
type of the program and of the host modules under its encoded name. -/
def encodedId : DeclId → DeclId
  | .prelude n => .prelude n
  | .host p => .program bundleModule (nominalName (.host p))
  | .program m n => .program bundleModule (nominalName (.program m n))

mutual
/-- A type as the assembled source reads it. The functions among a nominal's
arguments keep the identity the program gives them. -/
def encodedTy : Ty → Ty
  | .named d ts cs fs => .named (encodedId d) (encodedTys ts) cs fs
  | .run paged e => .run paged (encodedTy e)
  | .int bits signed => .int bits signed
  | .float bits => .float bits
  | .unit => .unit
  | .param k => .param k

def encodedTys : List Ty → List Ty
  | [] => []
  | t :: ts => encodedTy t :: encodedTys ts
end

def encodedMT : MT → MT
  | .owned t => .owned (encodedTy t)
  | .ref (.one t) => .ref (.one (encodedTy t))
  | .ref (.run paged e) => .ref (.run paged (encodedTy e))
  | .unread isRef => .unread isRef

def encodedDecl (d : LinkedDecl) : LinkedDecl :=
  { d with params := d.params.map fun p => (p.1, p.2.1, encodedTy p.2.2)
           results := d.results.map encodedTy }

/-- The declaration of an application of a prelude function, with the
arguments it is applied to, which its value depends on. -/
def suppliedLink (app : Prelude.Application × Prelude.Specialization) : Option LinkedDecl :=
  (Prelude.linkedDecl app.2.fn app.2.contract (some app.1.name)
    (app.1.consts.flatMap fun a => (Prelude.constTerm a).names)).map fun d =>
      { encodedDecl d with actuals := some (encodedTys app.1.types, app.1.consts) }

/-- The declaration of a host function, with the contract its interface
writes. -/
def hostLink (b : Built) (o : Outer) (name : String) : Option LinkedDecl := do
  let c ← b.callable? name
  let fn ← b.hostFn c
  let (sig, _, _) ← declarationOf? b o (chapterInput b o (rowInputs b o (selectedOf b))).chapterSetting some name
  return encodedDecl (← Prelude.linkedDecl fn sig.contract none)

def OuterCall.name (c : OuterCall) : String :=
  match c.called with
  | .inl a => a.1.id
  | .inr h => h.name

/-- Each name a call finds outside the source, once, with its declaration. -/
def linkedCalls (b : Built) (o : Outer) : List (String × LinkedDecl) :=
  (o.apps.filterMap fun a => (suppliedLink a).map (a.1.id, ·)) ++
    ((o.calls.filterMap (·.called.getRight?)).map Callable.name).eraseDups.filterMap fun n =>
      (hostLink b o n).map (n, ·)

/-- The program as every reader takes it. -/
def builtOf (g : Given) (src : SourceProgram) : Built :=
  let b := assembledOf g src
  { b with source := { b.source with linked := linkedCalls b (outerOf b) } }

/-- The calls whose declaration was not read. The source must not leave one
out silently, for then the call would seem to touch nothing. -/
def Built.unlinked (b : Built) (o : Outer) : List ReadRecords.Unread :=
  o.calls.filterMap fun c =>
    if (b.source.linked.lookup c.name).isSome then none
    else some { site := c.site, form := .unreadApplication }

/-- Linking adds declarations beside the program's own and changes none. -/
theorem builtOf_source (g : Given) (src : SourceProgram) :
    (builtOf g src).source =
      { sourceOf g src with linked := linkedCalls (assembledOf g src) (outerOf (assembledOf g src)) } := rfl

theorem builtOf_fns (g : Given) (src : SourceProgram) : (builtOf g src).source.fns = (sourceOf g src).fns := rfl

theorem builtOf_decls (g : Given) (src : SourceProgram) :
    (builtOf g src).source.decls = (sourceOf g src).decls := rfl

/-- The linked declarations are those of the calls the reader resolves. -/
theorem builtOf_outer (g : Given) (src : SourceProgram) : outerOf (builtOf g src) = outerOf (assembledOf g src) := rfl

end Kernel.ReadProgram
