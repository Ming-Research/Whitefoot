module

public import Whitefoot.ReadProgram.Written
public import Whitefoot.ReadRecords.GraphsProof

/-! # Types shared across statements, expressions and selections -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
local instance equationDecEq : DecidableEq Ty := Ty.decEq

theorem matchingTypes {expected actual : MT} (left : expected.reads = true) (right : actual.reads = true)
    (match_ : expected.agrees actual = true) : expected = actual := by
  simp only [MT.agrees,left,right,Bool.not_true,Bool.false_or] at match_
  cases expected <;> cases actual <;> try contradiction
  · exact congrArg MT.owned ((Ty.beq_iff _ _).mp match_)
  · rename_i a b
    cases a <;> cases b <;> try contradiction
    · exact congrArg (fun t => MT.ref (.one t)) ((Ty.beq_iff _ _).mp match_)
    · obtain ⟨p,t⟩ := Bool.and_eq_true_iff.mp match_
      cases eq_of_beq p
      cases (Ty.beq_iff _ _).mp t
      rfl

/-- A successful TYPE-5 comparison after evaluating closed constants.
The two types must have been read in full. -/
theorem expectTypes {expected actual : MT} {expr : Modules.ExprW} {st : TState}
    (left : (expected.subst [] [] []).reads = true) (right : (actual.subst [] [] []).reads = true)
    (ok : (Id.run ((expect expr expected actual).run st)).2.staged = st.staged) :
    expected.subst [] [] [] = actual.subst [] [] [] := by
  apply matchingTypes left right
  unfold expect at ok
  dsimp only at ok
  split at ok
  · assumption
  · have n := congrArg List.length ok
    change (st.staged ++ [_]).length = st.staged.length at n
    simp at n

/-- The declared and supplied type and mode at one ordinal of a
return, including a return with several results. -/
theorem returnTypes {j : Nat} {declared : List Ty} {written : List (PassMode × Ty)}
    {i : Nat} {m : PassMode} {t u : Ty} (check : returnCheck j declared written = none)
    (supplied : written[i]? = some (m,t)) (required : declared[i]? = some u) :
    m = .owned ∧ t = u := by
  have mem : (i,(m,t),u) ∈ (List.range written.length).zip (written.zip declared) := by
    obtain ⟨lt,he⟩ := List.getElem?_eq_some_iff.mp supplied
    obtain ⟨lt2,he2⟩ := List.getElem?_eq_some_iff.mp required
    have bound : i < ((List.range written.length).zip (written.zip declared)).length := by simp; omega
    simpa [List.getElem_zip,he,he2] using List.getElem_mem bound
  unfold returnCheck at check
  split at check <;> try contradiction
  dsimp only at check
  split at check <;> try contradiction
  rename_i mode
  split at check <;> try contradiction
  rename_i type
  exact ⟨by simpa using List.find?_eq_none.mp mode _ mem, by simpa using List.find?_eq_none.mp type _ mem⟩

/-- A pass is either a return at a numbered node or a mode and type
comparison in the original declaration, instantiated on both sides. -/
def PassedAt (built : Built) (calls : CallReading) (f : SourceFn) (expected actual : Option MT) : Prop :=
  (∃ fn body j written, ∃ (i : Nat), ∃ mode t u, calls.functions.fn? f.name = some fn ∧
    fn.body = some body ∧ body.node j = .ret written ∧ written[i]? = some (mode,t) ∧
    fn.boundary.results[i]? = some u ∧ expected = some (.owned u) ∧
    actual = some (if mode == PassMode.owned then MT.owned t else MT.ref (RefKind.ofReferent t))) ∨
  (∃ (expr : Modules.ExprW) (st : TState) (a b : MT), ∃ ts cs fs r pos i stmt,
    recordBody built f = some r ∧ r.statement pos = some (i,stmt) ∧
    exprMT (typeDecl r.scope built.inv).2 (some i) expr = some b ∧
    instanceArgs built.inv (typeBinders r.scope.d.header.generics).length r.caller.inst.tys = some (ts,cs) ∧
    instanceFns built.inv r.caller.inst.fns = some fs ∧
    (Id.run ((expect expr a b).run st)).2.staged = st.staged ∧
    (a.subst [] [] []).reads = true ∧ (b.subst [] [] []).reads = true ∧
    expected = some ((a.subst [] [] []).subst ts cs fs) ∧ actual = some ((b.subst [] [] []).subst ts cs fs))

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "src" => b.source
local notation "σ" => I.chapterSetting

theorem TypesRead.passed (calls : CallReading)
    (accepted : letI := b.typeSys; Accepted calls.functions calls.nodeStates)
    (sites : ∀ f ∈ (src).fns, ∀ q ∈ passedEquations p sp src f, q.1.isSome = true → PassedAt b calls f q.1 q.2)
    (f : SourceFn) (hf : f ∈ (src).fns) : Fixes (passedEquations p sp src f) := by
  letI := b.typeSys
  intro q mem ty here
  have same : q.1 = q.2 := by
    rcases sites f hf q mem (by rw [here]; rfl) with
      ⟨fn,body,j,ws,i,mode,t,u,found,read,node,written,decl,left,right⟩ |
      ⟨expr,st,a,c,ts,cs,fs,r,pos,i,stmt,_,_,_,_,_,ok,ha,hc,left,right⟩
    · have check := (CallProof.accepted_body accepted found read).2 j
      rw [node] at check
      simp only [nodeCheck,Option.map_eq_none_iff] at check
      obtain ⟨rfl,rfl⟩ := returnTypes check written decl
      rw [left,right]; rfl
    · rw [left,right,expectTypes ha hc ok]
  exact same.symm.trans here

/-- Page types use the same element mode as the underlying storage. -/
def pageOf (ty : MT) : Option MT := do
  let .owned t := ty | none
  if I.cells.pageSize t == 0 then none else
    let some (.owned u) := I.element (.owned t) | none
    some (.owned (.run false u))

theorem pages : @PageTypes σ (pageOf I) := by
  intro t u h
  change MT at t u
  cases t with
  | ref | unread => cases h
  | owned t =>
    cases elem : I.element (.owned t) with
    | none => simp [pageOf,elem] at h
    | some m =>
      cases m with
      | ref | unread => simp [pageOf,elem] at h
      | owned a =>
        by_cases zero : I.cells.pageSize t = 0
        · simp [pageOf,zero] at h
        simp [pageOf,elem,zero] at h
        cases h
        refine ⟨MT.owned a,elem,?_⟩
        simp only [ChapterInput.element] at elem
        split at elem <;> try contradiction
        obtain ⟨v,_,part⟩ := Option.bind_eq_some_iff.mp elem
        have eq := (ChapterInput.partMode_some part).1
        cases eq
        exact part

/-- The same map used by the header and separation readers. Repeated
deliveries can give the same binding more than once. A root of no binding has
the type of the constant it is of. -/
def rootFor (f : SourceFn) (x : String) : Option MT :=
  match (bindingTypes src p sp f).lookup x with
  | some t => t
  | none => (constantOfRoot x).bind fun c => ((σ).constant c).map (·.1)

/-- Local typing of the expanded functions. The constraints on a name are
pairwise so the map does not depend on a particular delivery being first. -/
structure LocalTypes (f : SourceFn) : Prop where
  complete : ∀ x ∈ bindingTypes src p sp f, x.2.isSome = true
  consistent : ∀ key a c, (key,a) ∈ bindingTypes src p sp f → (key,c) ∈ bindingTypes src p sp f → a = c
  constants : ∀ c ∈ usedConstantNames σ p src f,
    rootFor b o p I f (State.constRootName c) = ((σ).constant c).map (·.1)
  forms : ∀ x ∈ typedExprs f, ∀ t,
    fixedType p sp src (rootFor b o p I f) (pageOf I) f x.1 x.2 = some t →
    t.isSome = true ∧ (sp).exprTy f x.1 x.2 = t

theorem lookupPresent {α : Type} {key : String} {v : α} {l : List (String × α)}
    (mem : (key,v) ∈ l) : ∃ u, l.lookup key = some u := by
  induction l with
  | nil => cases mem
  | cons head l ih =>
    rcases head with ⟨n,a⟩
    by_cases h : key = n
    · subst n; exact ⟨a,by simp [List.lookup]⟩
    · have tail := (List.mem_cons.mp mem).resolve_left (by simp [h])
      obtain ⟨u,hu⟩ := ih tail
      exact ⟨u,by simp [List.lookup,show (key == n) = false by simpa using h,hu]⟩

theorem LocalTypes.binding {f : SourceFn} (h : LocalTypes b o p I f)
    {key : String} {ty : Option MT} (mem : (key,ty) ∈ bindingTypes src p sp f) :
    ∃ t, ty = some t ∧ rootFor b o p I f key = some t := by
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (h.complete _ mem)
  obtain ⟨u,hu⟩ := lookupPresent mem
  have eq := h.consistent _ _ _ mem (ReadRecords.mem_of_lookup hu)
  refine ⟨t,ht,?_⟩
  unfold rootFor
  change ty = some t at ht
  rw [hu]
  exact eq.symm.trans ht

theorem LocalTypes.equations {f : SourceFn} (h : LocalTypes b o p I f) :
    AllGiven (typeEquations p sp src f (rootFor b o p I f) (pageOf I)) := by
  intro pair mem
  rcases List.mem_append.mp mem with bind | rest
  · rcases List.mem_append.mp bind with param | let_
    · obtain ⟨⟨key,t,mode⟩,hm,rfl⟩ := List.mem_map.mp param
      exact h.binding b o p I (key := key) (ty := some t)
        (List.mem_append_left _ (List.mem_map.mpr ⟨(key,t,mode),hm,rfl⟩))
    · obtain ⟨⟨pos,s⟩,hm,mem⟩ := List.mem_flatMap.mp let_
      obtain ⟨⟨key,t⟩,given_,rfl⟩ := List.mem_map.mp mem
      exact h.binding b o p I (key := key) (ty := t)
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(pos,s),hm,given_⟩))
  rcases List.mem_append.mp rest with constant | fixed
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp constant
    obtain ⟨⟨t,w⟩,known⟩ := Option.isSome_iff_exists.mp (usesConstant_known (List.contains_iff_mem.mpr hc)).1
    have typed : ((σ).constant c).map (·.1) = some t := by rw [known]; rfl
    exact ⟨t,typed,(h.constants c hc).trans typed⟩
  · obtain ⟨⟨pos,e⟩,hm,eq⟩ := List.mem_filterMap.mp fixed
    obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨has,same⟩ := h.forms (pos,e) hm t found
    obtain ⟨u,rfl⟩ := Option.isSome_iff_exists.mp has
    exact ⟨u,rfl,same⟩

theorem TypesRead.expressions (localTypes : ∀ f ∈ (src).fns, LocalTypes b o p I f)
    (f : SourceFn) (hf : f ∈ (src).fns) :
    ∃ (root : String → Option MT) (page : MT → Option MT),
      @PageTypes σ page ∧ AllGiven (typeEquations p sp src f root page) :=
  ⟨rootFor b o p I f,pageOf I,pages I,(localTypes f hf).equations b o p I⟩

/-- A selection starts at the type of its root. The same proof covers
parameter roots, let bindings, repeated deliveries and constants. -/
def SelectionAt (f : SourceFn) (pos : SPos) (q : Tree) : Prop :=
  ∀ key held steps, placeBase? f pos q = some (key,held,steps) →
    ∃ ty t, rootFor b o p I f key = some ty ∧ @startTy σ (some ty) held = some t ∧
      StepsSelect p src σ t steps

theorem PlacesRead.places (localTypes : ∀ f ∈ (src).fns, LocalTypes b o p I f)
    (selected : ∀ f ∈ (src).fns, ∀ x ∈ typedExprs f, ∀ q, x.2 = placeExpr q → SelectionAt b o p I f x.1 q)
    (f : SourceFn) (hf : f ∈ (src).fns) :
    ∃ (root : String → Option MT) (page : MT → Option MT),
      @PageTypes σ page ∧ AllGiven (typeEquations p sp src f root page) ∧
      ∀ x ∈ typedExprs f, ∀ q, x.2 = placeExpr q → @PlaceSelects σ p src f root x.1 q := by
  have local_ := localTypes f hf
  refine ⟨rootFor b o p I f,pageOf I,pages I,local_.equations b o p I,?_⟩
  intro x hx q form key held steps base
  obtain ⟨ty,t,root,start,reads⟩ := selected f hf x hx q form key held steps base
  refine ⟨t,?_,reads⟩
  unfold baseTy
  rw [root]
  exact start

end Kernel.ReadProgram.Laws
