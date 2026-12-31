module

public import Whitefoot.Declarations
public import Whitefoot.TypeLayers

/-! # Returning paths through layout cells (TYPE-2) -/

@[expose] public section


namespace Kernel.L3

/-- Retain the ordinal in allFields. Two variants may use the same
field spelling. The ordinal also indexes the source fields in that order. -/
structure LayoutStep where
  owner : Ty
  index : Nat
  child : Ty
  deriving Repr, BEq

def LayoutTrace (inv : Inventory) (start : Ty) : List LayoutStep → Ty → Prop
  | [], t => start = t
  | s :: ss, t =>
    s.owner = start ∧ (∃ name, (layoutFieldSteps inv start)[s.index]? = some (s.child, name)) ∧
    LayoutTrace inv s.child ss t

def cycleNames (steps : List LayoutStep) : List String :=
  steps.filterMap fun s => match s.owner with
    | .named id _ _ _ => some id.text
    | _ => none

namespace LayoutSearch

open GeneratedProof

variable {inv : Inventory} {id x y : DeclId} {d : Decl} {f : Field}

/-- A field contributes edges to all the nominal applications it writes.
In particular a parameter exit adds no new edge to the graph. -/
def targets (f : Field) : List DeclId :=
  f.ty.withArgs.filterMap fun
    | .named i _ _ _ => some i
    | _ => none

def dependencies (inv : Inventory) (x : DeclId) : List DeclId :=
  match inv.find? x with
  | some d => d.allFields.flatMap targets
  | none => []

def Arc (inv : Inventory) (x y : DeclId) := y ∈ dependencies inv x

def vertices (inv : Inventory) :=
  inv.decls.flatMap fun row => row.2.allFields.flatMap targets

private theorem target_mem (h : Arc inv x y) : y ∈ vertices inv := by
  unfold Arc dependencies at h
  cases get : inv.find? x with
  | none => rw [get] at h; cases h
  | some decl =>
    rw [get] at h
    exact List.mem_flatMap.mpr ⟨_, find_mem get, h⟩

/-- The path is stored backwards, without the current vertex. -/
abbrev Routes := List (DeclId × List DeclId)

def frontier (inv : Inventory) (rs : Routes) : Routes :=
  rs.flatMap fun (v, prev) => (dependencies inv v).map fun w => (w, v :: prev)

def fresh (rs : Routes) (x : DeclId) := !(rs.map Prod.fst).contains x

private theorem fewer {rs : Routes} {r : DeclId × List DeclId}
    (get : (frontier inv rs).find? (fun a => fresh rs a.1) = some r) :
    (vertices inv).countP (fresh (r :: rs)) < (vertices inv).countP (fresh rs) := by
  obtain ⟨⟨v, prev⟩, _, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some get)
  obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
  have hit := List.find?_some get
  change fresh rs r.1 = true at hit
  subst r
  refine count_strict (x := w) ?_ (target_mem (inv := inv) (x := v) hw) ?_ hit
  · intro z hz
    simp [fresh] at hz ⊢
    exact hz.2
  · simp [fresh]

def Closed (inv : Inventory) (rs : Routes) : Prop :=
  ∀ a ∈ rs.map Prod.fst, ∀ b, Arc inv a b → b ∈ rs.map Prod.fst

/-- Extend one route at a time. Only the selected declaration supplies
edges. The finite overestimate in the decreasing measure is erased. -/
def saturate (inv : Inventory) (rs : Routes) :
    {out : Routes // (∀ a ∈ rs, a ∈ out) ∧ Closed inv out} :=
  match get : (frontier inv rs).find? (fun r => fresh rs r.1) with
  | none => ⟨rs, fun _ h => h, by
      intro a ha b hb
      obtain ⟨⟨v, prev⟩, hv, rfl⟩ := List.mem_map.mp ha
      have h := List.find?_eq_none.mp get (b, v :: prev)
        (List.mem_flatMap.mpr ⟨(v, prev), hv, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
      simpa [fresh] using h⟩
  | some r =>
    let next := saturate inv (r :: rs)
    ⟨next.val, fun a h => next.property.1 a (List.mem_cons_of_mem _ h), next.property.2⟩
termination_by (vertices inv).countP (fresh rs)
decreasing_by exact fewer get

/-- Return the reverse of the path preceding y, including x if x ≠ y. -/
def route (inv : Inventory) (x y : DeclId) : Option (List DeclId) :=
  ((saturate inv [(x, [])]).val.find? (·.1 == y)).map Prod.snd

theorem route_exists (h : Walk (Arc inv) x y) : ∃ path, route inv x y = some path := by
  let rs := saturate inv [(x, [])]
  have visit {a b} (path : Walk (Arc inv) a b) (ha : a ∈ rs.val.map Prod.fst) :
      b ∈ rs.val.map Prod.fst := by
    induction path with
    | refl => exact ha
    | next a b c edge _ ih => exact ih (rs.property.2 a ha b edge)
  have reached := visit h (List.mem_map.mpr ⟨(x, []), rs.property.1 _ List.mem_cons_self, rfl⟩)
  obtain ⟨pair, hm, e⟩ := List.mem_map.mp reached
  unfold route
  change ∃ path, (rs.val.find? (·.1 == y)).map Prod.snd = some path
  cases get : rs.val.find? (·.1 == y) with
  | some p => exact ⟨p.2, rfl⟩
  | none =>
    have miss := List.find?_eq_none.mp get pair hm
    simp [e] at miss

def typeOK : Ty → Bool
  | .param _ => true
  | t => t.closed

def constOK : CArg → Bool
  | .param _ => true
  | c => c.closed

def fnOK : FnTy → Bool
  | .param _ => true
  | f => f.closed

inductive BadArg where
  | ty (arg : Ty)
  | const (arg : CArg)
  | fn (arg : FnTy)
  deriving Repr, BEq

structure Block where
  application : Ty
  arg : BadArg
  back : List DeclId
  deriving Repr, BEq

def badArgs (ts : List Ty) (cs : List CArg) (fs : List FnTy) : List BadArg :=
  (ts.filter (!typeOK ·)).map BadArg.ty ++ (cs.filter (!constOK ·)).map BadArg.const ++
    (fs.filter (!fnOK ·)).map BadArg.fn

def exclusions (inv : Inventory) (id : DeclId) : Ty → List Block
  | .named x ts cs fs =>
    (badArgs ts cs fs).filterMap fun a =>
      (route inv x id).map fun path => ⟨.named x ts cs fs, a, path⟩
  | _ => []

/-- This guard is solely for finiteness on raw records. FN-6 checks
parameter ordinals, kinds and the written program. -/
def fieldBlock (inv : Inventory) (id : DeclId) (f : Field) : Option Block :=
  (f.ty.withArgs.flatMap (exclusions inv id)).head?

private theorem cycle_args {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (keep : fieldBlock inv id f = none) (mem : Ty.named x ts cs fs ∈ f.ty.withArgs)
    (back : Walk (Arc inv) x id) :
    (∀ a ∈ ts, typeOK a = true) ∧ (∀ c ∈ cs, constOK c = true) ∧ (∀ g ∈ fs, fnOK g = true) := by
  obtain ⟨path, h⟩ := route_exists back
  have empty : f.ty.withArgs.flatMap (exclusions inv id) = [] := by
    simpa [fieldBlock] using keep
  have no (a : BadArg) (ha : a ∈ badArgs ts cs fs) : False := by
    have hm : Block.mk (.named x ts cs fs) a path ∈ f.ty.withArgs.flatMap (exclusions inv id) :=
      List.mem_flatMap.mpr ⟨_, mem, List.mem_filterMap.mpr ⟨a, ha, by rw [h]; rfl⟩⟩
    rw [empty] at hm
    cases hm
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    cases e : typeOK a with
    | true => rfl
    | false =>
      exact (no (.ty a) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩)))).elim
  · intro a ha
    cases e : constOK a with
    | true => rfl
    | false =>
      exact (no (.const a) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩)))).elim
  · intro a ha
    cases e : fnOK a with
    | true => rfl
    | false =>
      exact (no (.fn a) (List.mem_append_right _
        (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩))).elim

/-! ## Finite cover of all retained nominal instances

At each nested application the actual arguments live at the rank of
its own identity. Along an arc back into the same component an argument
is copied or comes from a closed substitution. On an increasing arc
one further layer of substitutions is available. -/

structure Values where
  tys : List Ty
  consts : List CArg
  fns : List FnTy

def templates (inv : Inventory) (start : Ty) :=
  start.withArgs ++ (inv.decls.flatMap fun row => row.2.allFields.flatMap fun field => field.ty.withArgs)

def typeArgs : Ty → List Ty
  | .named _ ts _ _ => ts
  | _ => []

def constArgs : Ty → List CArg
  | .named _ _ cs _ => cs
  | _ => []

def fnArgs : Ty → List FnTy
  | .named _ _ _ fs => fs
  | _ => []

def actuals (roots : List Ty) : Values :=
  ⟨roots.flatMap typeArgs, roots.flatMap constArgs, roots.flatMap fnArgs⟩

def images (v : Values) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) : Values :=
  ⟨v.tys.map (Ty.subst σ ρ φ), v.consts.map (CArg.subst ρ), v.fns.map (FnTy.subst σ ρ φ)⟩

def vectors (roots : List Ty) (v : Values) : List Ty :=
  roots.flatMap fun
    | .named i ts cs fs => (listsUpTo v.tys ts.length).flatMap fun xs =>
        (listsUpTo v.consts cs.length).flatMap fun ys =>
          (listsUpTo v.fns fs.length).map fun zs => Ty.named i xs ys zs
    | _ => []

def extend (roots : List Ty) (v : Values) : Values :=
  let next := (vectors roots v).map fun t =>
    images (actuals roots) (typeArgs t) (constArgs t) (fnArgs t)
  ⟨v.tys ++ next.flatMap Values.tys, v.consts ++ next.flatMap Values.consts,
    v.fns ++ next.flatMap Values.fns⟩

def levelAt (roots : List Ty) : Nat → Values
  | 0 =>
    let v := actuals roots
    let closed := images v [] [] []
    ⟨v.tys ++ closed.tys, v.consts ++ closed.consts, v.fns ++ closed.fns⟩
  | k + 1 => extend roots (levelAt roots k)

def Fits (v : Values) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : Prop :=
  (∀ a ∈ ts, a ∈ v.tys) ∧ (∀ c ∈ cs, c ∈ v.consts) ∧ (∀ g ∈ fs, g ∈ v.fns)

def Shape (roots : List Ty) (i : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : Prop :=
  ∃ us ds gs, Ty.named i us ds gs ∈ roots ∧ ts.length = us.length ∧ cs.length = ds.length ∧
    fs.length = gs.length

variable {roots : List Ty} {ts σ : List Ty} {cs ρ : List CArg} {fs φ : List FnTy} {k j : Nat}
  {start t : Ty}

theorem fits_mono (h : Fits (levelAt roots k) ts cs fs) (le : k ≤ j) :
    Fits (levelAt roots j) ts cs fs := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [levelAt]
    exact ⟨fun a ha => List.mem_append_left _ (ih.1 a ha),
      fun c hc => List.mem_append_left _ (ih.2.1 c hc),
      fun g hg => List.mem_append_left _ (ih.2.2 g hg)⟩

theorem vector_mem {v : Values} (shape : Shape roots id ts cs fs) (fits : Fits v ts cs fs) :
    Ty.named id ts cs fs ∈ vectors roots v := by
  obtain ⟨us, ds, gs, hm, ht, hc, hf⟩ := shape
  exact List.mem_flatMap.mpr ⟨_, hm, List.mem_flatMap.mpr ⟨ts, mem_listsUpTo (Nat.le_of_eq ht) fits.1,
    List.mem_flatMap.mpr ⟨cs, mem_listsUpTo (Nat.le_of_eq hc) fits.2.1,
      List.mem_map.mpr ⟨fs, mem_listsUpTo (Nat.le_of_eq hf) fits.2.2, rfl⟩⟩⟩⟩

private theorem base_args (hm : Ty.named id ts cs fs ∈ roots) : Fits (actuals roots) ts cs fs :=
  ⟨fun _ h => List.mem_flatMap.mpr ⟨_, hm, h⟩, fun _ h => List.mem_flatMap.mpr ⟨_, hm, h⟩,
    fun _ h => List.mem_flatMap.mpr ⟨_, hm, h⟩⟩

private theorem next_args (hm : Ty.named x ts cs fs ∈ roots)
    (v : Ty.named id σ ρ φ ∈ vectors roots (levelAt roots k)) :
    Fits (levelAt roots (k+1)) (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ))
      (fs.map (FnTy.subst σ ρ φ)) := by
  have mem : images (actuals roots) σ ρ φ ∈ (vectors roots (levelAt roots k)).map
      (fun t => images (actuals roots) (typeArgs t) (constArgs t) (fnArgs t)) :=
    List.mem_map.mpr ⟨_, v, rfl⟩
  have args := base_args hm
  rw [levelAt]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨u, args.1 _ hu, rfl⟩⟩)
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨b, args.2.1 _ hb, rfl⟩⟩)
  · intro g hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨b, args.2.2 _ hb, rfl⟩⟩)

private theorem getD_mem {α : Type} (xs : List α) (i : Nat) (a : α) :
    xs.getD i a ∈ xs ∨ xs.getD i a = a := by
  simp only [List.getD]
  cases e : xs[i]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? e)

private theorem same_args (hm : Ty.named x ts cs fs ∈ roots)
    (fits : Fits (levelAt roots k) σ ρ φ)
    (ok : (∀ a ∈ ts, typeOK a = true) ∧ (∀ c ∈ cs, constOK c = true) ∧ (∀ g ∈ fs, fnOK g = true)) :
    Fits (levelAt roots k) (ts.map (Ty.subst σ ρ φ)) (cs.map (CArg.subst ρ))
      (fs.map (FnTy.subst σ ρ φ)) := by
  have args := base_args hm
  have base := fits_mono (roots := roots) (k := 0) (j := k) (ts := (levelAt roots 0).tys)
    (cs := (levelAt roots 0).consts) (fs := (levelAt roots 0).fns)
    ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (Nat.zero_le k)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hu' := args.1 u hu
    have good := ok.1 u hu
    by_cases hp : ∃ n, u = .param n
    · obtain ⟨n, rfl⟩ := hp
      rw [Ty.subst]
      rcases getD_mem σ n (.param n) with hv | hv
      · exact fits.1 _ hv
      · rw [hv]
        exact base.1 _ (List.mem_append_left _ hu')
    · have closed : u.closed = true := by cases u <;> first | exact good | simp at hp
      rw [(closed_substs σ ρ φ).1 u closed]
      exact base.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hu', rfl⟩))
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have ha' := args.2.1 a ha
    have good := ok.2.1 a ha
    by_cases hp : ∃ n, a = .param n
    · obtain ⟨n, rfl⟩ := hp
      rw [CArg.subst]
      rcases getD_mem ρ n (.param n) with hv | hv
      · exact fits.2.1 _ hv
      · rw [hv]
        exact base.2.1 _ (List.mem_append_left _ ha')
    · have closed : a.closed = true := by cases a <;> first | exact good | simp at hp
      rw [const_closed ρ a closed]
      exact base.2.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha', rfl⟩))
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    have ha' := args.2.2 a ha
    have good := ok.2.2 a ha
    by_cases hp : ∃ n, a = .param n
    · obtain ⟨n, rfl⟩ := hp
      rw [FnTy.subst]
      rcases getD_mem φ n (.param n) with hv | hv
      · exact fits.2.2 _ hv
      · rw [hv]
        exact base.2.2 _ (List.mem_append_left _ ha')
    · have closed : a.closed = true := by cases a <;> first | exact good | simp at hp
      rw [(closed_substs σ ρ φ).2 a closed]
      exact base.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha', rfl⟩))

noncomputable def height (inv : Inventory) (id : DeclId) :=
  rank (Arc inv) (inv.decls.map Prod.fst) id

def Bounded (inv : Inventory) (start t : Ty) : Prop :=
  ∀ i us ds gs, Ty.named i us ds gs ∈ t.withArgs →
    Shape (templates inv start) i us ds gs ∧
    Fits (levelAt (templates inv start) (height inv i)) us ds gs

theorem initial (inv : Inventory) (start : Ty) : Bounded inv start start := by
  intro i us ds gs hm
  have src : Ty.named i us ds gs ∈ templates inv start := List.mem_append_left _ hm
  have args := base_args src
  refine ⟨⟨_, _, _, src, rfl, rfl, rfl⟩, fits_mono (k := 0) ?_ (Nat.zero_le _)⟩
  rw [levelAt]
  exact ⟨fun _ h => List.mem_append_left _ (args.1 _ h),
    fun _ h => List.mem_append_left _ (args.2.1 _ h),
    fun _ h => List.mem_append_left _ (args.2.2 _ h)⟩

theorem below (h : Bounded inv start (.named id ts cs fs)) (ht : t ∈ ts) :
    Bounded inv start t := by
  intro i us ds gs hm
  apply h
  rw [Ty.withArgs, withArgsList_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, hm⟩)

private theorem substituted (h : Bounded inv start (.named id σ ρ φ)) (get : inv.find? id = some d)
    (hf : f ∈ d.allFields) (keep : fieldBlock inv id f = none)
    (sub : ∀ u ∈ t.withArgs, u ∈ f.ty.withArgs) : Bounded inv start (t.subst σ ρ φ) := by
  induction t using tyInduction with
  | int | float | unit => simp [Bounded, Ty.subst, Ty.withArgs]
  | param n =>
    rw [Ty.subst]
    rcases getD_mem σ n (.param n) with hm | he
    · exact below h hm
    · rw [he]; simp [Bounded, Ty.withArgs]
  | run b t ih =>
    have g := ih (fun u hu => sub u (List.mem_cons_of_mem _ hu))
    simpa [Bounded, Ty.withArgs, Ty.subst] using g
  | named x ts cs fs ih =>
    have all := sub _ List.mem_cons_self
    have src : Ty.named x ts cs fs ∈ templates inv start :=
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, find_mem get, List.mem_flatMap.mpr ⟨_, hf, all⟩⟩)
    have edge : Arc inv id x := by
      unfold Arc dependencies
      rw [get]
      exact List.mem_flatMap.mpr ⟨_, hf, List.mem_filterMap.mpr ⟨_, all, rfl⟩⟩
    have path : Walk (Arc inv) id x := .next _ _ _ edge (.refl _)
    have owner := h id σ ρ φ List.mem_cons_self
    rw [Ty.subst, substList_eq_map, fnSubstList_eq_map]
    intro i us ds gs hu
    rw [Ty.withArgs, withArgsList_eq] at hu
    rcases List.mem_cons.mp hu with he | rest
    · cases he
      refine ⟨⟨_, _, _, src, List.length_map _, List.length_map _, List.length_map _⟩, ?_⟩
      by_cases back : Walk (Arc inv) x id
      · have ranks : height inv id = height inv x := rank_eq _ path back
        rw [← ranks]
        exact same_args src owner.2 (cycle_args keep all back)
      · have inc : height inv id < height inv x :=
          rank_lt (List.mem_map.mpr ⟨_, find_mem get, rfl⟩) path back
        exact fits_mono (next_args src (vector_mem owner.1 owner.2)) inc
    · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp rest
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      apply ih b hb _ i us ds gs hu
      intro u hmem
      apply sub
      rw [Ty.withArgs, withArgsList_eq]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hb, hmem⟩)

/-- Erased measure for the stack. No vector product is built by the walk. -/
def cover (inv : Inventory) (start : Ty) :=
  let roots := templates inv start
  vectors roots (levelAt roots (inv.decls.map Prod.fst).length)

theorem covered (h : Bounded inv start (.named id ts cs fs)) :
    Ty.named id ts cs fs ∈ cover inv start :=
  let b := h id ts cs fs List.mem_cons_self
  vector_mem b.1 (fits_mono b.2 (rank_le _ _ _))

/-! ## Ordered successors -/

structure Obstruction where
  owner : Ty
  index : Nat
  reason : Block
  deriving Repr, BEq

abbrev Edges := List (Except Obstruction LayoutStep)

def fieldEdge (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg)
    (fs : List FnTy) (f : Field) (i : Nat) : Except Obstruction LayoutStep :=
  match fieldBlock inv id f with
  | some reason => .error ⟨.named id ts cs fs, i, reason⟩
  | none => .ok ⟨.named id ts cs fs, i, f.ty.subst ts cs fs⟩

def edges (inv : Inventory) : Ty → Edges
  | t@(.named id ts cs fs) =>
    match (rowOf inv t).layout with
    | .fieldsInSequence | .tagThenPayloads =>
      match inv.find? id with
      | none => []
      | some d => d.allFields.zipIdx.map fun (f, i) => fieldEdge inv id ts cs fs f i
    | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords =>
      (ts.take 1).map fun u => .ok ⟨t, 0, u⟩
    | _ => []
  | _ => []

theorem bounded_child {e : LayoutStep} (h : Bounded inv start t) (hm : .ok e ∈ edges inv t) :
    Bounded inv start e.child := by
  cases t <;> try cases hm
  case named i us ds gs =>
    rw [edges] at hm
    have fields {decl : Decl} (get : inv.find? i = some decl)
        (mem : Except.ok e ∈ decl.allFields.zipIdx.map (fun (f, j) => fieldEdge inv i us ds gs f j)) :
        Bounded inv start e.child := by
      obtain ⟨⟨a, j⟩, ha, eq⟩ := List.mem_map.mp mem
      have af : a ∈ decl.allFields := by
        have m := List.mem_map_of_mem (f := Prod.fst) ha
        simpa using m
      change fieldEdge inv i us ds gs a j = .ok e at eq
      unfold fieldEdge at eq
      split at eq
      · contradiction
      · rename_i keep
        cases eq
        exact substituted h get af keep (fun _ hu => hu)
    have elem (mem : Except.ok e ∈ (us.take 1).map
        (fun u => (Except.ok (ε := Obstruction) (LayoutStep.mk (.named i us ds gs) 0 u)))) :
        Bounded inv start e.child := by
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      cases eq
      exact below h (List.mem_of_mem_take ha)
    generalize layout : (rowOf inv (.named i us ds gs)).layout = cell at hm
    cases cell <;> first | exact elem hm | exact False.elim (List.not_mem_nil hm) |
      (cases get : inv.find? i <;> rw [get] at hm <;>
        first | exact fields get hm | exact False.elim (List.not_mem_nil hm))

/-! ## Depth-first traversal -/

structure Frame where
  current : Ty
  rev : List LayoutStep

structure Return where
  stem : List LayoutStep
  cycle : List LayoutStep
  deriving Repr, BEq

inductive Outcome where
  | found (result : Return)
  | blocked (why : Obstruction)
  | done
  deriving Repr, BEq

inductive Query where
  | exactRoot
  | belowRoot
  deriving DecidableEq, Repr

def hit (query : Query) (start : Ty) (frame : Frame) : Option Return :=
  match query with
  | .exactRoot =>
    if !frame.rev.isEmpty && frame.current == start then some ⟨[], frame.rev.reverse⟩ else none
  | .belowRoot =>
    let n := frame.rev.findIdx (fun s => s.owner == frame.current)
    if n < frame.rev.length then
      some ⟨(frame.rev.drop (n+1)).reverse, (frame.rev.take (n+1)).reverse⟩
    else none

def children (es : Edges) (rev : List LayoutStep) : List Frame :=
  es.filterMap fun
    | .ok e => some ⟨e.child, e :: rev⟩
    | .error _ => none

def obstruction (es : Edges) : Option Obstruction :=
  es.findSome? fun
    | .ok _ => none
    | .error b => some b

def Pending (inv : Inventory) (start : Ty) (q : List Frame) :=
  ∀ f ∈ q, Bounded inv start f.current

theorem push {frame : Frame} {tail : List Frame} (ok : Pending inv start (frame :: tail)) :
    Pending inv start (children (edges inv frame.current) frame.rev ++ tail) := by
  intro child hc
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨edge, he, eq⟩ := List.mem_filterMap.mp h
    cases edge with
    | error => contradiction
    | ok e =>
      cases eq
      exact bounded_child (ok _ List.mem_cons_self) he
  · exact ok _ (List.mem_cons_of_mem _ h)

def unseen (seen : List Ty) (t : Ty) : Bool := !(seen.any (t == ·))

def expandable : Ty → Bool
  | .named .. => true
  | _ => false

theorem decreases {seen : List Ty} (h : Bounded inv start t)
    (fresh : (expandable t && unseen seen t) = true) :
    (cover inv start).countP (unseen (t :: seen)) < (cover inv start).countP (unseen seen) := by
  have mem : t ∈ cover inv start := by
    cases t <;> first | exact covered h | contradiction
  rw [Bool.and_eq_true] at fresh
  refine count_strict ?_ mem ?_ fresh.2
  · intro z hz
    simp [unseen] at hz ⊢
    exact hz.2
  · have self : (t == t) = true := same_type t
    simp [unseen, self]

/-- Inspect incoming edges before skipping an expanded instance. A blocked
field is retained as evidence only if no cycle answers the query. -/
def walk (inv : Inventory) (query : Query) (start : Ty) (seen : List Ty)
    (blocked : Option Obstruction) (todo : List Frame) (ok : Pending inv start todo) : Outcome :=
  match todo with
  | [] => match blocked with
    | some b => .blocked b
    | none => .done
  | frame :: tail =>
    match hit query start frame with
    | some result => .found result
    | none =>
      if _fresh : expandable frame.current && unseen seen frame.current then
        let es := edges inv frame.current
        walk inv query start (frame.current :: seen) (blocked.or (obstruction es))
          (children es frame.rev ++ tail) (push ok)
      else
        walk inv query start seen blocked tail (fun _ h => ok _ (List.mem_cons_of_mem _ h))
termination_by ((cover inv start).countP (unseen seen), todo.length)
decreasing_by
  · exact Prod.Lex.left _ _ (decreases (ok _ List.mem_cons_self) _fresh)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

def search (inv : Inventory) (query : Query) (start : Ty) : Outcome :=
  walk inv query start [] none [⟨start, []⟩] (by
    intro frame h
    obtain rfl := List.mem_singleton.mp h
    exact initial inv start)

def project (inv : Inventory) (steps : List LayoutStep) : List (Ty × Option String) :=
  steps.map fun s => (s.child, (layoutFieldSteps inv s.owner)[s.index]?.bind Prod.snd)

end LayoutSearch
end Kernel.L3

namespace Kernel

/-- The exact-return query at an applied nominal. A blocked expansion
is distinguished from a completed search by LayoutSearch.search. -/
def decideLayoutCycle (inv : Inventory) (t : Ty) : Option (List (Ty × Option String)) :=
  match L3.LayoutSearch.search inv .exactRoot t with
  | .found result => some (L3.LayoutSearch.project inv result.cycle)
  | _ => none

end Kernel
