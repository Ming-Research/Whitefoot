module

public import Whitefoot.ReadProgram.Equations
public import Whitefoot.ReadProgram.BorrowProjection
public import Whitefoot.ReadProgram.Released

@[expose] public section


namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "I" => r.input
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source
local notation "sp" => r.params

def answerOf (fn : String) : Option MT :=
  match r.built.callable? fn with
  | some c => some (c.result r.built.parts).2
  | none => (r.outer.app? fn).bind fun (_, s) => s.fn.boundary.results.head?.map .owned

theorem callAnswer {fn : String} {d : DeclaredFn σ} (found : (sp).declared fn = some d) :
    answerOf r fn = some d.resultTy := by
  change (match r.built.callable? fn with
    | some c => declaredOf r.built r.outer σ some c
    | none => (r.outer.app? fn).bind fun (a,s) => suppliedOf σ some a s) = some d at found
  unfold answerOf
  split at found
  · rename_i c h
    unfold declaredOf at found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,eq,found⟩ := Option.bind_eq_some_iff.mp found
    cases eq; cases found; rfl
  · rename_i h
    obtain ⟨⟨a,s⟩,app,found⟩ := Option.bind_eq_some_iff.mp found
    erw [app]
    change suppliedOf σ some a s = some d at found
    unfold suppliedOf Prelude.Specialization.declared at found
    dsimp only at found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    split at found <;> try contradiction
    rename_i x results
    cases found
    change s.fn.boundary.results = [x] at results
    change s.fn.boundary.results.head?.map MT.owned = some (.owned x)
    rw [results]; rfl

/-- The result of a call that goes through a formal. -/
def throughOf (f : SourceFn) (call : Tree) : Option MT :=
  ((sp).formalAt f.name call).map (·.2.resultTy)

theorem expressionAt {f : SourceFn} {bt : BodyTypes Ty}
    (body : bodyAt r.built f = some bt) (pos : SPos) (e : Tree) :
    (sp).exprTy f pos e = expressionType p (answerOf r) (throughOf r f) src bt f pos e := by
  change (bodyAt r.built f).bind (fun t => expressionType p (answerOf r) (throughOf r f) src t f pos e) = _
  rw [body]; rfl

theorem literalAnswer {tok : Tok} {v : Owned} (h : literalValue tok = .ok v) :
    (literalType v).isSome = true := by
  unfold literalValue at h
  split at h <;> try contradiction
  all_goals try (cases h; rfl)
  · split at h <;> cases h; rfl
  · split at h <;> try contradiction
    rename_i val eq
    cases h
    unfold floatLiteralValue? at eq
    simp only at eq
    split at eq <;> cases eq <;> rfl

/-- A binding has a type at its declaration. Multiple deliveries use
the same lookup in the body, including the same binder position. -/
def localAnswer (bt : BodyTypes Ty) (f : SourceFn) (key : String) : Option MT := do
  let x ← (key.splitOn "@").head?
  let pos ← bindingPosition f x key
  return modeOf (← bt.binding pos x)

def BindingSources (f : SourceFn) (bt : BodyTypes Ty) : Prop :=
  ∀ key t, (key,t) ∈ bindingTypes src p sp f →
    ∃ m, t = some m ∧
      (localAnswer bt f key = some m ∨
       (localAnswer bt f key = none ∧
        ((bindingTypes src p sp f).map Prod.fst).count key = 1))

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "I" => r.input
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source
local notation "sp" => r.params
local notation "roots" => rootFor r.built r.outer p I
local notation "pages" => pageOf I

private theorem singleName {key : String} {xs : List (String × Option MT)} {a c : Option MT}
    (one : (xs.map Prod.fst).count key = 1) (left : (key,a) ∈ xs) (right : (key,c) ∈ xs) :
    a = c := by
  induction xs with
  | nil => cases left
  | cons x xs ih =>
    rw [List.map_cons,List.count_cons] at one
    by_cases h : x.1 = key
    · have absent : key ∉ xs.map Prod.fst := List.count_eq_zero.mp (by simpa [h] using one)
      have only (t : Option MT) (mem : (key,t) ∈ x :: xs) : (key,t) = x :=
        (List.mem_cons.mp mem).resolve_right fun m => absent (List.mem_map.mpr ⟨_,m,rfl⟩)
      exact (Prod.mk.inj ((only a left).trans (only c right).symm)).2
    · apply ih (by simpa [h] using one)
      · exact (List.mem_cons.mp left).resolve_left fun e => h (congrArg Prod.fst e.symm)
      · exact (List.mem_cons.mp right).resolve_left fun e => h (congrArg Prod.fst e.symm)

theorem BindingSources.unique {bt : BodyTypes Ty} {f : SourceFn} (h : BindingSources r f bt)
    {key : String} {a c : Option MT} (left : (key,a) ∈ bindingTypes src p sp f)
    (right : (key,c) ∈ bindingTypes src p sp f) : a = c := by
  obtain ⟨u,rfl,hu⟩ := h _ _ left
  obtain ⟨v,rfl,hv⟩ := h _ _ right
  rcases hu with eq | ⟨_,one⟩
  · rcases hv with eq' | ⟨_,one⟩
    · exact eq.symm.trans eq'
    · exact singleName one left right
  · exact singleName one left right

theorem noOpDecl {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {ck : List Tree} {name : String}
    (resolved : resolveCall p src (.node "call" ck) = .operation name) :
    (sp).declared name = none := by
  obtain ⟨tc,released⟩ := releases read
  rw [released] at resolved
  unfold resolveCall at resolved
  split at resolved <;> try contradiction
  rename_i c _
  obtain ⟨op,family⟩ := rowSpelling r.built r.outer (selectedOf r.built)
    (calleePath (c.tokens.length * 4 + 8) c) name resolved
  unfold Parallel.params
  rw [(parallelSource read).2.1,(parallelSource read).1]
  exact operationUndeclared g program _ _ family

/-- A record lookup for the left atom and the enclosing infix at its
generic type. Checked operations only need the latter for presence. -/
def InfixRead (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (e a op : Tree) : Prop :=
  ∃ v, bt.expr pos e = some v ∧
    (if op.prod == "compare_op" then v = (Ty.bool,.own)
     else match OpFamily.ofSpelling? (String.join (op.tokens.map (·.text))) with
      | some (.op o) =>
        if o.isQuery then v = (Ty.bool,.own)
        else if o.isChecked then True
        else (sp).exprTy f pos (atomExpr a) = some (modeOf v)
      | _ => (sp).exprTy f pos (atomExpr a) = some (modeOf v))

/-- Type supplied by the actual atom lookup, including the synthetic
prefixes which have no atom of their own in the original record. -/
def atomAnswer (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (ak : List Tree) :=
  expressionType p (answerOf r) (throughOf r f) src bt f pos (.node "expr" [.node "atom" ak])

inductive StorageAnswer (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) : List Tree → MT → Prop
  | move {tok q v} (read : bt.atom pos (.node "atom" [.leaf tok,q]) = some v) :
      StorageAnswer bt f pos [.leaf tok,q] (modeOf v)
  | place {ks u} (read : storageType bt f pos (.node "place" ks) = some u) :
      StorageAnswer bt f pos [.node "place" ks]
        (match descriptorBorrow? ((p).storage src) (.node "place" ks), u with
         | some d, .owned (.run false el) =>
           match d.selector with
           | .page _ => u
           | _ => .owned el
         | _, _ => u)

theorem StorageAnswer.answer {bt : BodyTypes Ty} {f : SourceFn} {pos : SPos} {ak : List Tree} {u : MT}
    (h : StorageAnswer r bt f pos ak u) : atomAnswer r bt f pos ak = some u := by
  cases h with
  | move read => simp [atomAnswer,expressionType,Tree.kids,read]
  | @place ks t read =>
    unfold storageType at read
    simp only [atomAnswer,expressionType,Tree.kids,read]
    cases d : descriptorBorrow? ((p).storage src) (.node "place" ks) with
    | none => rfl
    | some desc =>
      cases t <;> try rfl
      rename_i ty
      cases ty <;> try rfl
      rename_i paged el
      rcases desc with ⟨_,_,sel,_⟩
      cases paged <;> cases sel <;> rfl

/-- The type cells visited between a binding or a range and its use.
A page consumes the selector and the subscript together. -/
inductive PathCells : MT → SPath → MT → Prop
  | done (t) : PathCells t [] t
  | step {t k u rest v} (plain : selectsPage σ t k = false)
      (cell : reachTy σ t k = some u) (next : PathCells u rest v) : PathCells t (k :: rest) v
  | count {t} (page : selectsPage σ t (.field "pages") = true)
      (has : (σ).hasMeasure t MeasureCell.pageCount.name = true) :
      PathCells t [.field "pages",.field "len"] ((σ).int 64 false)
  | page {t i el rest v} (size : (I).cells.pageSize t ≠ 0)
      (page : selectsPage σ (.owned t) (.field "pages") = true)
      (cell : (I).element (.owned t) = some (.owned el))
      (next : PathCells (.owned (.run false el)) rest v) :
      PathCells (.owned t) (.field "pages" :: .index i :: rest) v

theorem PathCells.answer {t v : MT} {path : SPath} (h : PathCells r t path v) :
    @reachedPath σ pages t path = some v := by
  induction h with
  | done => rfl
  | step plain cell _ ih =>
    erw [reachedPath.eq_def]
    simp only [plain,Bool.false_eq_true,ite_false,cell,Option.bind_some]
    exact ih
  | count page has =>
    erw [reachedPath,ite_eq_left page]
    simp [has] <;> rfl
  | @page t i el rest v size page cell _ ih =>
    have eq : pages (.owned t) = some (.owned (.run false el)) := by
      simp [pageOf,size,cell]
    erw [reachedPath,ite_eq_left page]
    simp only [eq]
    exact ih

def RunOrigin (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (ak : List Tree) (q : Tree) : Prop :=
  ∀ formed run base last tail lastRun path, runWithin? q = some formed → runBorrow? formed = some run →
    placeParts f pos run.base = some base →
    runSuffix? formed (q.kids.drop formed.kids.length) = some (last, tail) → runBorrow? last = some lastRun →
    tail.any selectsMany = false → wildPath tail = some path →
    ∃ ref t u, (sp).exprTy f pos (borrowOf last) = some ref ∧ (σ).referent ref = some t ∧
      PathCells r t path u ∧ StorageAnswer r bt f pos ak u

def PlaceOrigin (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (ak : List Tree) (q : Tree) : Prop :=
  match placeParts f pos q with
  | some (key,held,path) =>
    ∃ a t, (key,some a) ∈ bindingTypes src p sp f ∧ @startTy σ (some a) held = some t ∧
      ∃ u, PathCells r t path u ∧ StorageAnswer r bt f pos ak u
  | none => RunOrigin r bt f pos ak q

/-- A concrete source of the infix information. The syntax and body
witness identifies the original judgment and the left operand. -/
theorem integerInfix {bt : BodyTypes Ty} {f : SourceFn} {pos : SPos} {e a op : Tree}
    {o : Op} {res : Ty → Ty} {cx : TCtx} {pt : Point} {l u : Modules.AtomW} {site : Modules.Site}
    {m : MT} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (arith : op.prod ≠ "compare_op")
    (family : OpFamily.ofSpelling? (String.join (op.tokens.map (·.text))) = some (.op o))
    (ordinary : o ≠ .lt ∧ o ≠ .le ∧ o ≠ .gt ∧ o ≠ .ge)
    (shape : integerResult o = some res)
    (record : exprMT cx pt (.infix (String.join (op.tokens.map (·.text))) l u site) = some m)
    (expr : bt.expr pos e = held (m.subst ts cs fs))
    (left : operandTy sp f pos a = (exprMT cx pt (.atom l)).map (MT.subst ts cs fs)) :
    InfixRead r bt f pos e a op := by
  obtain ⟨ty,atom,answer⟩ := recordedResult family shape record ts cs fs
  rw [answer] at expr
  rw [atom] at left
  refine ⟨(res (ty.subst ts cs fs), .own),expr,?_⟩
  simp only [beq_iff_eq,arith,ite_false,family]
  unfold operandTy at left
  cases o <;> cases shape <;> first | exact left | rfl | trivial | simp_all [Op.isQuery]

open Modules

private theorem bindResult {α β : Type} (x : TM α) (k : α → TM β) (s : TState) :
    (Id.run ((x >>= k).run s)).1 = (Id.run ((k (Id.run (x.run s)).1).run (Id.run (x.run s)).2)).1 := rfl

private theorem comparisonResult {cx : TCtx} {pt : Point} {l u : AtomW} {site : Site}
    {name : String} {o : Op} {m : MT}
    (family : OpFamily.ofSpelling? name = some (.op o))
    (cmp : o = .eq ∨ o = .ne ∨ o = .lt ∨ o = .le ∨ o = .gt ∨ o = .ge)
    (record : exprMT cx pt (.infix name l u site) = some m) : m = .owned Ty.bool := by
  unfold exprMT at record
  rw [exprTy,bindResult,bindResult] at record
  split at record <;> try contradiction
  split at record
  · cases record
  obtain ⟨out,lookup,rfl⟩ := Option.map_eq_some_iff.mp record
  by_cases eq : o = .eq ∨ o = .ne
  · have rows : o.rows = [rowEq] := by rcases eq with rfl | rfl <;> rfl
    have admits : rowEq.admits = admitsEq := rfl
    simp [opRowType,family,Op.select?,rows,admits,admitsEq] at lookup
    exact congrArg MT.owned lookup.2.symm
  have shape : integerResult o = some (fun _ => Ty.bool) := by
    rcases cmp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp at eq
  obtain ⟨row,rows,admits,_⟩ := binary shape
  simp [opRowType,family,Op.select?,rows,admits,admitsInt2] at lookup
  exact congrArg MT.owned lookup.2.symm

/-- The original statement, its substitution and the correspondence
of the infix span with the type lookup in the expanded body. -/
def InfixSource (bt : BodyTypes Ty) (f : SourceFn) (pos : SPos) (e a op : Tree) : Prop :=
  let name := String.join (op.tokens.map (·.text))
  ∃ body i stmt l u site o ts cs fs m,
    recordBody r.built f = some body ∧ body.statement pos = some (i,stmt) ∧
    ExprW.infix name l u site ∈ stmt.exprs ∧
    OpFamily.ofSpelling? name = some (.op o) ∧
    instanceArgs r.built.inv (typeBinders body.scope.d.header.generics).length body.caller.inst.tys = some (ts,cs) ∧
    instanceFns r.built.inv body.caller.inst.fns = some fs ∧
    let cx := (typeDecl body.scope r.built.inv).2
    exprMT cx (some i) (.infix name l u site) = some m ∧
    bt.expr pos e = held (m.subst ts cs fs) ∧
    if op.prod = "compare_op" then
      o = .eq ∨ o = .ne ∨ o = .lt ∨ o = .le ∨ o = .gt ∨ o = .ge
    else
      (o ≠ .lt ∧ o ≠ .le ∧ o ≠ .gt ∧ o ≠ .ge) ∧
      (∃ res, integerResult o = some res) ∧
      operandTy sp f pos a = (exprMT cx (some i) (.atom l)).map (MT.subst ts cs fs)

theorem InfixSource.read {bt : BodyTypes Ty} {f : SourceFn} {pos : SPos} {e a op : Tree}
    (origin : InfixSource r bt f pos e a op) : InfixRead r bt f pos e a op := by
  obtain ⟨body,i,stmt,l,u,site,o,ts,cs,fs,m,_,_,_,family,_,_,record,expr,grammar⟩ := origin
  split at grammar
  · rename_i cmp
    rw [comparisonResult family grammar record] at expr
    exact ⟨(Ty.bool,.own),expr,by simp [cmp]⟩
  · obtain ⟨ord,⟨_,shape⟩,left⟩ := grammar
    exact integerInfix r (by assumption) family ord shape record expr left

structure SourceForms (f : SourceFn) (bt : BodyTypes Ty) : Prop where
  body : bodyAt r.built f = some bt
  bindings : BindingSources r f bt
  infixes : ∀ x ∈ typedExprs f, ∀ a op rest, x.2.kids = [a,.node "infix_tail" (op :: rest)] →
    InfixSource r bt f x.1 x.2 a op
  truth : ∀ x ∈ typedExprs f, ∀ ks, x.2.kids = [.node "truth_apply" ks] →
    bt.expr x.1 x.2 = some (Ty.bool,.own)
  moves : ∀ x ∈ typedExprs f, ∀ tok q, x.2.kids = [.node "atom" [.leaf tok,q]] →
    PlaceOrigin r bt f x.1 [.leaf tok,q] q
  atoms : ∀ x ∈ typedExprs f, ∀ q, x.2.kids = [.node "atom" [q]] → (∀ tok, q ≠ .leaf tok) →
    if (measured? p src q).isSome then StorageAnswer r bt f x.1 [q] (.owned Ty.u64)
    else PlaceOrigin r bt f x.1 [q] q

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "I" => r.input
local notation "σ" => r.input.chapterSetting
local notation "p" => r.code.base.params
local notation "src" => r.built.source
local notation "sp" => r.params
local notation "roots" => rootFor r.built r.outer p I
local notation "pg" => pageOf I

theorem originAnswer {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {bt : BodyTypes Ty} {f : SourceFn} {pos : SPos} {ak : List Tree} {q : Tree} {t : Option MT}
    (bindings : BindingSources r f bt) (origin : PlaceOrigin r bt f pos ak q)
    (eq : sourcePlaceTy p sp src (roots f) pg f pos q = some t) :
    t.isSome = true ∧ atomAnswer r bt f pos ak = t := by
  have miss : entriesBorrow? ((p).key src) q = none := by
    obtain ⟨tc,h⟩ := releases read
    rw [h]
    unfold entriesBorrow?
    cases placedLast? q with
    | none => rfl
    | some x => rcases x with ⟨_,_,_⟩; rfl
  erw [sourcePlaceTy_plain miss] at eq
  unfold selectedTy at eq
  unfold PlaceOrigin at origin
  split at eq
  · rename_i key held path parts
    try rw [parts] at origin
    obtain ⟨a,u,mem,start,v,answer,atom⟩ := origin
    obtain ⟨ty,lookup⟩ := lookupPresent mem
    have same := bindings.unique r mem (ReadRecords.mem_of_lookup lookup)
    have root : roots f key = some a := by
      unfold rootFor
      erw [lookup,← same]; rfl
    unfold reachedTy at eq
    rw [root,start,Option.bind_some,answer.answer r] at eq
    cases eq; exact ⟨rfl,atom.answer r⟩
  · rename_i miss
    try rw [miss] at origin
    unfold afterRunTy at eq
    obtain ⟨formed,hf,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨run,hr,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨base,hb,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨⟨last,tail⟩,cut,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨lastRun,hl,eq⟩ := Option.bind_eq_some_iff.mp eq
    split at eq <;> try contradiction
    rename_i single
    obtain ⟨path,hp,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨ref,t,u,ty,target,cells,atom⟩ :=
      origin formed run base last tail lastRun path hf hr hb cut hl (by simpa using single) hp
    cases eq
    unfold reachedTy startTy
    simp only [ty,ite_true,Option.bind_some,target]
    erw [cells.answer r]
    exact ⟨rfl,atom.answer r⟩

set_option maxHeartbeats 1000000 in
theorem SourceForms.localTypes {g : Given} {program : SourceProgram} (read : readParallel g program = .ok r)
    {f : SourceFn} {bt : BodyTypes Ty} (h : SourceForms r f bt) :
    LocalTypes r.built r.outer p I f := by
  refine ⟨?_,fun _ _ _ ha hb => h.bindings.unique r ha hb,?_⟩
  · rintro ⟨k,t⟩ mem
    obtain ⟨m,rfl,_⟩ := h.bindings k t mem
    rfl
  intro x hx t eq
  change fixedType p sp src (roots f) pg f x.1 x.2 = some t at eq
  change _ ∧ (sp).exprTy f x.1 x.2 = t
  have actual := expressionAt r h.body x.1 x.2
  unfold fixedType at eq
  split at eq
  · rename_i a op rest shape
    obtain ⟨v,ans,form⟩ := (h.infixes x hx a op rest shape).read r
    have e : (sp).exprTy f x.1 x.2 = some (modeOf v) := by
      rw [actual]; simp only [expressionType,shape,ans]; rfl
    split at eq
    · rename_i cmp
      simp [cmp] at form
      cases eq; rw [e,form]; exact ⟨rfl,rfl⟩
    · rename_i cmp
      simp [cmp] at form
      split at eq
      · rename_i op' fam
        rw [fam] at form
        split at eq
        · rename_i query
          simp [query] at form
          cases eq; rw [e,form]; exact ⟨rfl,rfl⟩
        · rename_i query
          split at eq
          · cases eq; rw [e]; exact ⟨rfl,rfl⟩
          · rename_i checked
            simp [query,checked] at form
            cases eq; rw [operandTy,form,e]; exact ⟨rfl,rfl⟩
      · rename_i other
        split at form
        · exact (other _ (by assumption)).elim
        · cases eq; rw [operandTy,form,e]; exact ⟨rfl,rfl⟩
  · rename_i ks shape
    cases eq
    rw [actual]
    simp only [expressionType,shape,h.truth x hx ks shape]
    exact ⟨rfl,rfl⟩
  · rename_i ck shape
    rw [actual]
    simp only [expressionType,shape]
    have answered (d : DeclaredFn σ) (named : Option MT) (h : named = some d.resultTy) :
        (throughOf r f (.node "call" ck)).orElse (fun _ => named) =
          some ((((sp).formalAt f.name (.node "call" ck)).map (·.2)).getD d).resultTy := by
      unfold throughOf
      cases (sp).formalAt f.name (.node "call" ck) with
      | none => exact h
      | some => rfl
    unfold calledDecl namedDecl at eq
    cases status : resolveCall p src (.node "call" ck) <;> rw [status] at eq <;> try contradiction
    all_goals try dsimp only at eq
    all_goals first
      | (cases eq; exact ⟨rfl,rfl⟩)
      | (rw [noOpDecl r read status] at eq; cases eq)
      | (obtain ⟨_,called,rfl⟩ := Option.map_eq_some_iff.mp eq
         obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp called
         first
         | exact ⟨rfl,answered d _ (callAnswer r found)⟩
         | (obtain ⟨a,target,decl⟩ := Option.bind_eq_some_iff.mp found
            refine ⟨rfl,answered d _ ?_⟩
            erw [target]; exact callAnswer r decl))
  · rename_i tok shape
    split at eq <;> try contradiction
    rename_i v lit
    cases eq
    rw [actual]
    simp only [expressionType,shape,lit]
    exact ⟨literalAnswer lit,rfl⟩
  · rename_i tok q shape
    have a := originAnswer r read h.bindings (h.moves x hx tok q shape) eq
    rw [actual]
    unfold atomAnswer at a
    simp only [expressionType,shape]
    simp only [expressionType,Tree.kids] at a
    exact a
  · rename_i q nonleaf shape
    have atom := h.atoms x hx q shape nonleaf
    rw [actual]
    have same : expressionType p (answerOf r) (throughOf r f) src bt f x.1 x.2 = atomAnswer r bt f x.1 [q] := by
      simp only [atomAnswer,expressionType,shape]
      cases q with
      | leaf => rfl
      | node n ks =>
        by_cases b : n = "borrow_expr"
        · subst n; rfl
        by_cases place : n = "place"
        · subst n; rfl
        simp only [Tree.kids]
        split <;> first | rfl | contradiction | grind
    rw [same]
    split at eq
    · rename_i measured
      rw [ite_eq_left measured] at atom
      cases eq; exact ⟨rfl,atom.answer r⟩
    · rename_i no
      rw [ite_eq_right no] at atom
      exact originAnswer r read h.bindings atom eq
  · contradiction

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open ReadBodies
variable (r : Parallel)
local notation "sp" => r.params
local notation "prm" => r.code.base.params

/-- A checked expression must have an answer even when no operand
values can ever reach the operation. -/
theorem checkedPresent {f : SourceFn} (h : LocalTypes r.built r.outer prm r.input f)
    {x : SPos × Tree} (mem : x ∈ typedExprs f)
    {a op : Tree} {rest : List Tree} {o : Op}
    (shape : x.2.kids = [a,.node "infix_tail" (op :: rest)]) (arith : op.prod ≠ "compare_op")
    (family : OpFamily.ofSpelling? (String.join (op.tokens.map (·.text))) = some (.op o))
    (checked : o.isChecked = true) :
    ((sp).exprTy f x.1 x.2).isSome = true := by
  have query : o.isQuery = false := by cases o <;> first | rfl | cases checked
  exact (h.forms x mem ((sp).exprTy f x.1 x.2) (by simp [fixedType,shape,arith,family,query,checked] <;> rfl)).1

end Kernel.ReadProgram.Laws
