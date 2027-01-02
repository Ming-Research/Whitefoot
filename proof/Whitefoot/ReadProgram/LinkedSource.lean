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

/-- The declaration of a function formal that a call goes through. Its contract
names the constants by their values, which the assembled source does not hold. -/
def formalLink (b : Built) (o : Outer) (σ : StateSetting) (toTy : MT → Option σ.Ty) (c : Callable) : Option LinkedDecl := do
  let sig ← signatureOf b o σ toTy c
  let params ← c.params.mapM fun (x, t) =>
    match t with
    | .owned t => some (x, PassMode.owned, t)
    | .ref (.one t) => some (x, .ref, t)
    | .ref (.run p e) => some (x, .rangeRef, .run p e)
    | .unread _ => none
  let results ← c.results.mapM fun x => MT.ownedTy? x.2
  let values := b.constants.filterMap fun k => k.int?.map fun n => (constantName k.id, tK n)
  let contract := { sig.contract with
    requires := sig.contract.requires.map (·.substMany values)
    ensures := sig.contract.ensures.map fun e => { e with body := e.body.substMany values } }
  return encodedDecl
    { params, results, waits := c.waits, effects := c.row.map fun e => (e.entry.cat == .writes, e.entry.root, e.region)
      contract, operation := none, formal := true }

/-- The formals that calls go through, each with its declaration. -/
def formalLinks (b : Built) (o : Outer) : List (String × LinkedDecl) :=
  match o.formalDecls b with
  | [] => []
  | cs =>
    let I := chapterInput b o (rowInputs b o (selectedOf b))
    cs.filterMap fun c => (formalLink b o I.chapterSetting some c).map (c.name, ·)

/-- Each name a call finds outside the source, once, with its declaration. -/
def linkedCalls (b : Built) (o : Outer) : List (String × LinkedDecl) :=
  (o.apps.filterMap fun a => (suppliedLink a).map (a.1.id, ·)) ++
    (((o.calls.filterMap (·.called.getRight?)).map Callable.name).eraseDups.filterMap fun n =>
      (hostLink b o n).map (n, ·)) ++ formalLinks b o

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

/-- Resolving calls uses the records and the names of the assembled program.
Adding the declarations found by that resolution leaves its inputs unchanged. -/
private theorem outerOf_source (b : Built) (s : Source) :
    outerOf { b with source := s } = outerOf b := by
  cases b
  rfl

/-- The linked declarations are those of the calls the reader resolves. -/
theorem builtOf_outer (g : Given) (src : SourceProgram) : outerOf (builtOf g src) = outerOf (assembledOf g src) := by
  exact outerOf_source (assembledOf g src)
    { (assembledOf g src).source with linked := linkedCalls (assembledOf g src) (outerOf (assembledOf g src)) }

open Modules (Inst)

theorem builtOf_passed (g : Given) (src : SourceProgram) :
    (builtOf g src).passed = passedBy (calledOf g src) src (bindingsWritten (calledOf g src)) := by
  dsimp only [builtOf]
  unfold assembledOf
  exact Built.binding_passed ..

theorem builtOf_supplied (g : Given) (src : SourceProgram) :
    (builtOf g src).supplied = suppliedBy (partsOf g src) (bindingsWritten (calledOf g src)) := by
  dsimp only [builtOf]
  unfold assembledOf
  exact Built.binding_supplied ..

/-- A name of one of the program's own functions finds that function. -/
theorem builtOf_own {g : Given} {src : SourceProgram} {fn : String} {c : Callable}
    (own : (builtOf g src).callables.find? (·.name == fn) = some c) : (builtOf g src).callable? fn = some c := by
  exact Built.own_lookup own

/-- The name of a formal is no instance's, and starts as one does. -/
theorem FormalAt.name_chars (x : FormalAt) :
    x.name.toList = '@' :: ReadRecords.safeFrame (ReadRecords.instanceChars x.owner x.ordinalChars) := by
  unfold FormalAt.name
  rw [String.toList_ofList]

theorem FormalAt.name_apart (x : FormalAt) (b : Parts) (i : Inst) : x.name ≠ b.name i := by
  have other : x.name ≠ ReadRecords.instanceName i := by
    intro e
    have chars := congrArg String.toList e
    rw [x.name_chars, ReadRecords.instanceName_chars] at chars
    have same := ReadRecords.safeFrame_inj (ReadRecords.instance_unmarked x.owner)
      (ReadRecords.instance_unmarked i) (List.cons.inj chars).2
    have tail := (ReadRecords.instance_injective _ _ _ _ same).2
    exact List.cons_ne_nil _ _ tail
  unfold Parts.name
  split
  · unfold ReadRecords.unitName
    split
    · intro e
      have chars := congrArg String.toList e
      rw [x.name_chars] at chars
      cases chars
    · exact other
  · exact other

/-- Where a name the setting finds comes from: a function of the program that
has a declaration, at an instance, or a formal. -/
theorem named_declaration {g : Given} {src : SourceProgram} {c : Callable} (mem : c ∈ (builtOf g src).named) :
    (∃ i m f d body tree, declarationOf (partsOf g src).raw i.fn = some (m, f, d) ∧
      callableAt (partsOf g src) i m f d body tree = some c) ∨ ∃ x : FormalAt, c = x.callable (partsOf g src) src := by
  rcases List.mem_append.1 mem with own | passed
  · obtain ⟨i, _, got⟩ := List.mem_filterMap.1 own
    obtain ⟨⟨m, f, d⟩, decl, read⟩ := Option.bind_eq_some_iff.1 got
    exact .inl ⟨i, m, f, d, _, _, decl, read⟩
  · rw [builtOf_passed] at passed
    unfold passedBy at passed
    rcases List.mem_append.1 (oneOfEach_mem (List.mem_filter.1 passed).1) with formal | function
    · obtain ⟨x, _, eq⟩ := List.mem_map.1 formal
      exact .inr ⟨x, eq.symm⟩
    · obtain ⟨i, _, got⟩ := List.mem_filterMap.1 function
      obtain ⟨⟨m, f, d⟩, decl, read⟩ := Option.bind_eq_some_iff.1 got
      exact .inl ⟨i, m, f, d, _, _, decl, read⟩

theorem named_origin {g : Given} {src : SourceProgram} {c : Callable} (mem : c ∈ (builtOf g src).named) :
    (∃ i m f d body tree, declarationOf (partsOf g src).raw i.fn = some (m, f, d) ∧
      callableAt (partsOf g src) i m f d body tree = some c) ∨ ∃ x : FormalAt, c.name = x.name := by
  rcases named_declaration mem with h | ⟨x,rfl⟩
  · exact .inl h
  · exact .inr ⟨x,rfl⟩

theorem suppliedAt_origin {b : Parts} {n : String} {args : ClosedArgs} {a : Prelude.Application}
    {s : Prelude.Specialization} (h : suppliedAt b n args = some (a, s)) :
    (∃ i : Inst, i.fn = .prel a.name ∧ a.id = b.name i) ∧
      ∃ z, Prelude.specializationOf a.name a.types a.consts b.inv = some z ∧ s.fn.boundary = z.fn.boundary := by
  unfold suppliedAt at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z, hz, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨⟨_, rfl, rfl⟩, z, hz, rfl⟩

theorem supplied_origin {g : Given} {src : SourceProgram} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (builtOf g src).supplied) :
    (∃ i : Inst, i.fn = .prel a.name ∧ a.id = (partsOf g src).name i) ∧
      ∃ z, Prelude.specializationOf a.name a.types a.consts (partsOf g src).inv = some z ∧
        s.fn.boundary = z.fn.boundary := by
  rw [builtOf_supplied] at mem
  unfold suppliedBy at mem
  obtain ⟨⟨n, args⟩, _, got⟩ := List.mem_filterMap.1 (oneOfEach_mem mem)
  exact suppliedAt_origin got

end Kernel.ReadProgram
