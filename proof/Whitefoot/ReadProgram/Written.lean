module

public import Whitefoot.StateProof.JoinParts
public import Whitefoot.ReadProgram.Aggregates
public import Whitefoot.ReadProgram.Functions

/-! # Checks performed at a written statement -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open ReadBodies

/-- A statement has a vertex in the traversal used by FN-11. A structural
vertex can exist without an execution point, so use the body reading only
once the vertex is known to be reachable. -/
def AtStatement (b : Built) (calls : CallReading) (fn : SourceFn) (pos : SPos) (P : Prop) : Prop :=
  ∃ f body i, calls.functions.fn? fn.name = some f ∧ f.body = some body ∧ i ∈ body.statements ∧
    (∃ reading site s, calls.readings.lookup fn.name = some reading ∧ (i,site) ∈ reading.sites ∧
      s ∈ statementsOf fn ∧ (pos = s.1 ∨ pos = s.1 ++ [0,0]) ∧ b.siteOf (evaluatedNode s.2) = some site) ∧
    (i ∈ reachableVertices body → P)

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "src" => b.source

local instance writtenDecEq : DecidableEq Ty := Ty.decEq

theorem AtStatement.read {calls : CallReading} {fn : SourceFn} {pos : SPos} {P : Prop}
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates)
    (written : AtStatement b calls fn pos P) : P := by
  letI := b.typeSys
  obtain ⟨f,body,i,hf,hb,mem,_,read⟩ := written
  exact read (statementReached ok hf hb mem)

/-- A successful subcomputation of the body reader. -/
def Finishes {α : Type} (action : Rd Ty α) : Prop :=
  ∃ before after result, action.run before = .ok (result, after)

private theorem firstRead {α β : Type} {action : Rd Ty α} {next : α → Rd Ty β}
    (h : Finishes (action >>= next)) : Finishes action ∧ ∃ a, Finishes (next a) := by
  obtain ⟨before,after,result,eq⟩ := h
  rw [StateT.run_bind] at eq
  cases e : action.run before with
  | error why => rw [e] at eq; cases eq
  | ok pair =>
    rcases pair with ⟨a,m⟩
    rw [e] at eq
    exact ⟨⟨_,_,_,e⟩,a,m,after,result,eq⟩

private theorem readEach {α β : Type} {action : α → Rd Ty β} {xs : List α}
    (h : Finishes (xs.mapM action)) : ∀ a ∈ xs, Finishes (action a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨head,_,rest⟩ := firstRead h
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact head
    · exact ih (firstRead rest).1 x tail

theorem binders {names : List String} {xs : List (String × String)}
    (h : Finishes (patternOf names xs)) : ∀ x ∈ xs, x.1 ∈ names := by
  unfold patternOf at h
  intro x mem
  have part := readEach (firstRead h).1 x mem
  rcases x with ⟨fld,y⟩
  have read := (firstRead part).1
  cases eq : indexIn fld names with
  | none =>
    rw [eq] at read
    obtain ⟨_,_,_,impossible⟩ := read
    cases impossible
  | some i => exact List.mem_of_getElem? (StateProof.Parts.indexIn_get eq)

theorem constructionNames {a : At Ty} {e : Tree} {ck : List Tree} {k : Nat} {names : List String}
    (form : e.kids = [.node "call" ck])
    (resolved : resolveCall a.inp.prm a.inp.src (.node "call" ck) = .construction k names)
    (done : Finishes (valueOf a e)) : (callArgs ck).map Prod.fst = names.map some := by
  simp only [valueOf,form,resolved] at done
  split at done
  · obtain ⟨_,_,_,impossible⟩ := done
    cases impossible
  · rename_i ok
    simpa using ok

theorem StateReading.nullary (calls : CallReading)
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates)
    (visited : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ ck k, x.2.kids = [.node "call" ck] →
      resolveCall p src (.node "call" ck) = .construction k [] →
      AtStatement b calls f x.1 (∃ a : At Ty, a.inp.prm = p ∧ a.inp.src = src ∧ Finishes (valueOf a x.2)))
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (ck : List Tree) (tag : Nat) (kids : x.2.kids = [.node "call" ck])
    (res : resolveCall p src (.node "call" ck) = .construction tag []) : callArgs ck = [] := by
  obtain ⟨a,params,source,done⟩ := AtStatement.read b ok (visited f hf x hx ck tag kids res)
  have h := constructionNames (a := a) (k := tag) (names := []) kids (by rw [params,source,res]) done
  simpa using h

/-- The argument spans and the target of a boundary call. The last
offset is shared with the place even under a move or borrow marker. -/
def BoundaryCall (t : CallTarget) (args : List Tree) : Prop :=
  ∃ (c : Modules.CallW) (fn : Boundary Ty RelClause), ∃ concrete read value site,
    (args.map fun a => (b.siteOf a).map (·.stop)) = c.args.map (fun arg => some arg.2.site.stop) ∧
    t.params = fn.params.map (fun q => (q.name,q.mode)) ∧
    callAt I.cells concrete t.name fn c read value = some site

theorem StateReading.instanceArguments (calls : CallReading)
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates)
    (visited : ∀ ⦃pt : SourcePt⦄ ⦃f : SourceFn⦄ ⦃pi : PosInfo⦄ ⦃marked : Option String⦄ ⦃e : Tree⦄
      ⦃t : CallTarget⦄ ⦃as : List Tree⦄, (src).fn? pt.fn = some f → posInfo f pt.pos = some pi →
        InstanceExpression p src pt pi marked e → instanceOf? p src pt.fn marked e = some (t,as) →
        AtStatement b calls f pt.pos (BoundaryCall b I t as)) :
    InstanceArgumentsWritten src p := by
  intro pt f pi marked e t args hf hi at_ inst
  obtain ⟨c,fn,concrete,read,value,site,spans,params,call⟩ :=
    AtStatement.read b ok (visited hf hi at_ inst)
  have count : args.length = c.args.length := by simpa using congrArg List.length spans
  rw [count,params,List.length_map]
  apply Decidable.byContradiction; intro bad
  have no : (c.args.length == fn.params.length) = false := by simpa using bad
  unfold callAt at call
  rw [no] at call
  cases call

theorem PlacesRead.destructured (calls : CallReading)
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates) (L : DistinctNames I)
    (visited : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, hasNode x.2.stmt.kids "fieldbind_list" = true →
      x.2.stmt.prod = "let_stmt" → ∀ q k names ty, x.2.stmt.kids.find? (·.prod == "place") = some q →
      p.callee src (destructuredPath x.2.stmt) = .construction k names →
      (sp).exprTy f x.1 (placeExpr q) = some ty → AtStatement b calls f x.1
        ((∃ t, ty = MT.owned t ∧ k = 0 ∧ DeclaredFields I t names) ∧
          Finishes (patternOf names (fieldsBound x.2.stmt.kids))))
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ statementsOf f)
    (has : hasNode x.2.stmt.kids "fieldbind_list" = true) (let_ : x.2.stmt.prod = "let_stmt")
    (q : Tree) (k : Nat) (names : List String) (ty : MT) (place : x.2.stmt.kids.find? (·.prod == "place") = some q)
    (resolved : p.callee src (destructuredPath x.2.stmt) = .construction k names)
    (typed : (sp).exprTy f x.1 (placeExpr q) = some ty) :
    StructRead I.chapterSetting ty k names ∧ ∀ y ∈ fieldsBound x.2.stmt.kids, y.1 ∈ names := by
  obtain ⟨⟨t,rfl,rfl,fields⟩,done⟩ := AtStatement.read b ok
    (visited f hf x hx has let_ q k names ty place resolved typed)
  exact ⟨fields.structureRead L, binders done⟩


theorem PlacesRead.arms (calls : CallReading)
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates) (L : DistinctNames I)
    (visited : ∀ f ∈ (src).fns, ∀ x ∈ statementsOf f, ∀ arm ∈ armsOf x.2, ∀ n k names e ty,
      firstLeaf? arm.kids = some n → n.shape = .upper → p.arm src arm = some (k,names) →
      (evaluatedNode x.2).kids.find? (·.prod == "expr") = some e →
      (sp).exprTy f x.1 (dispatchedExpr e) = some ty → AtStatement b calls f x.1
        ((∃ t, ty = MT.owned t ∧ DeclaredVariant I t n.text k names) ∧
          Finishes (patternOf names (armBinders arm))))
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ statementsOf f)
    (arm : Tree) (ha : arm ∈ armsOf x.2) (n : Tok) (k : Nat) (names : List String) (e : Tree) (ty : MT)
    (first : firstLeaf? arm.kids = some n) (upper : n.shape = .upper)
    (read : p.arm src arm = some (k,names))
    (expr : (evaluatedNode x.2).kids.find? (·.prod == "expr") = some e)
    (typed : (sp).exprTy f x.1 (dispatchedExpr e) = some ty) :
    VariantRead I.chapterSetting ty n.text k names ∧ ∀ y ∈ armBinders arm, y.1 ∈ names := by
  obtain ⟨⟨t,rfl,variant⟩,done⟩ := AtStatement.read b ok
    (visited f hf x hx arm ha n k names e ty first upper read expr typed)
  exact ⟨(variant.read L).2,binders done⟩

theorem PlacesRead.constructions (calls : CallReading)
    (ok : letI := b.typeSys; Accepted calls.functions calls.nodeStates) (L : DistinctNames I)
    (visited : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ ck k names ty, x.2.kids = [.node "call" ck] →
      resolveCall p src (.node "call" ck) = .construction k names → (sp).exprTy f x.1 x.2 = some ty →
      AtStatement b calls f x.1 (∃ t, ty = MT.owned t ∧
        (k = 0 ∧ DeclaredFields I t names ∨ DeclaredVariant I t (calleeVariant ck) k names)))
    (f : SourceFn) (hf : f ∈ (src).fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (ck : List Tree) (k : Nat) (names : List String) (ty : MT) (kids : x.2.kids = [.node "call" ck])
    (res : resolveCall p src (.node "call" ck) = .construction k names) (read : (sp).exprTy f x.1 x.2 = some ty) :
    StructRead I.chapterSetting ty k names ∨
      ((∀ g ∈ names, I.field ty g = none) ∧ VariantRead I.chapterSetting ty (calleeVariant ck) k names) := by
  obtain ⟨t,rfl,⟨rfl,struct⟩ | variant⟩ := AtStatement.read b ok
    (visited f hf x hx ck k names ty kids res read)
  · exact .inl (struct.structureRead L)
  · exact .inr (variant.read L)

end Kernel.ReadProgram.Laws
