import Whitefoot.Declarations
import Whitefoot.TypeLayers

/-! # Returning paths through layout cells (TYPE-2) -/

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
    | .named id _ _ => some id.text
    | _ => none

namespace LayoutSearch

open GeneratedProof

variable {inv : Inventory} {id x y : DeclId} {d : Decl} {f : Field}

/-- A field contributes edges to all the nominal applications it writes.
In particular a parameter exit adds no new edge to the graph. -/
def targets (f : Field) : List DeclId :=
  f.ty.withArgs.filterMap fun
    | .named i _ _ => some i
    | _ => none

def dependencies (inv : Inventory) (x : DeclId) : List DeclId :=
  match inv.find? x with
  | some d => d.allFields.flatMap targets
  | none => []

def Arc (inv : Inventory) (x y : DeclId) := y ∈ dependencies inv x

theorem selected (h : inv.find? id = some d) : (id, d) ∈ inv.decls := by
  unfold Inventory.find? at h
  obtain ⟨⟨i, decl⟩, get, eq⟩ := Option.map_eq_some_iff.mp h
  have e : i = id := by simpa using List.find?_some get
  subst i
  change decl = d at eq
  subst decl
  exact List.mem_of_find?_eq_some get

private def vertices (inv : Inventory) :=
  inv.decls.flatMap fun row => row.2.allFields.flatMap targets

private theorem target_mem (h : Arc inv x y) : y ∈ vertices inv := by
  unfold Arc dependencies at h
  cases get : inv.find? x with
  | none => rw [get] at h; cases h
  | some decl =>
    rw [get] at h
    exact List.mem_flatMap.mpr ⟨_, selected get, h⟩

/-- The path is stored backwards, without the current vertex. -/
abbrev Routes := List (DeclId × List DeclId)

def frontier (inv : Inventory) (rs : Routes) : Routes :=
  rs.flatMap fun (v, prev) => (dependencies inv v).map fun w => (w, v :: prev)

private def fresh (rs : Routes) (x : DeclId) := !(rs.map Prod.fst).contains x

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

/-- A closed type has no parameter in its const operations either. -/
def fixed (t : Ty) : Bool :=
  t.withArgs.all fun
    | .param _ => false
    | .named _ _ cs => cs.all CArg.closed
    | _ => true

def typeOK : Ty → Bool
  | .param _ => true
  | t => fixed t

def constOK : CArg → Bool
  | .param _ => true
  | c => c.closed

inductive BadArg where
  | ty (arg : Ty)
  | const (arg : CArg)
  deriving Repr, BEq

structure Block where
  application : Ty
  arg : BadArg
  back : List DeclId
  deriving Repr, BEq

def badArgs (ts : List Ty) (cs : List CArg) : List BadArg :=
  (ts.filter (!typeOK ·)).map BadArg.ty ++ (cs.filter (!constOK ·)).map BadArg.const

def exclusions (inv : Inventory) (id : DeclId) : Ty → List Block
  | .named x ts cs =>
    (badArgs ts cs).filterMap fun a =>
      (route inv x id).map fun path => ⟨.named x ts cs, a, path⟩
  | _ => []

/-- This guard is solely for finiteness on raw records. FN-6 checks
parameter ordinals, kinds and the written program. -/
def fieldBlock (inv : Inventory) (id : DeclId) (f : Field) : Option Block :=
  (f.ty.withArgs.flatMap (exclusions inv id)).head?


private theorem cycle_args {ts : List Ty} {cs : List CArg}
    (keep : fieldBlock inv id f = none) (mem : Ty.named x ts cs ∈ f.ty.withArgs)
    (back : Walk (Arc inv) x id) :
    (∀ a ∈ ts, typeOK a = true) ∧ (∀ c ∈ cs, constOK c = true) := by
  obtain ⟨path, h⟩ := route_exists back
  have empty : f.ty.withArgs.flatMap (exclusions inv id) = [] := by
    simpa [fieldBlock] using keep
  have no (a : BadArg) (ha : a ∈ badArgs ts cs) : False := by
    have hm : Block.mk (.named x ts cs) a path ∈ f.ty.withArgs.flatMap (exclusions inv id) :=
      List.mem_flatMap.mpr ⟨_, mem, List.mem_filterMap.mpr ⟨a, ha, by rw [h]; rfl⟩⟩
    rw [empty] at hm
    cases hm
  constructor
  · intro a ha
    cases e : typeOK a with
    | true => rfl
    | false =>
      exact (no (.ty a) (List.mem_append_left _
        (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩))).elim
  · intro a ha
    cases e : constOK a with
    | true => rfl
    | false =>
      exact (no (.const a) (List.mem_append_right _
        (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [e]⟩, rfl⟩))).elim

/-! ## Finite cover of all retained nominal instances

At each nested application the actual arguments live at the rank of
its own identity. Along an arc back into the same component an argument
is copied or comes from a closed substitution. On an increasing arc
one further layer of substitutions is available. -/

private theorem fixed_subst (σ : List Ty) (ρ : List CArg) (t : Ty) (h : fixed t = true) :
    t.subst σ ρ = t.subst [] [] := by
  induction t using tyInduction with
  | int | float | unit => rfl
  | param => simp [fixed, Ty.withArgs] at h
  | run b t ih =>
    simp only [fixed, Ty.withArgs, List.all_cons, Bool.true_and] at h
    rw [Ty.subst, Ty.subst, ih h]
  | named i ts cs ih =>
    simp only [fixed, Ty.withArgs, withArgsList_eq, List.all_cons, Bool.and_eq_true,
      List.all_eq_true, List.mem_flatMap] at h
    rw [Ty.subst, Ty.subst, substList_eq_map, substList_eq_map]
    congr 1
    · apply List.map_congr_left
      intro a ha
      exact ih a ha (List.all_eq_true.mpr fun z hz => h.2 z ⟨a, ha, hz⟩)
    · exact List.map_congr_left fun c hc => const_closed ρ c (h.1 c hc)

abbrev Values := List Ty × List CArg

def templates (inv : Inventory) (start : Ty) :=
  start.withArgs ++ (inv.decls.flatMap fun row => row.2.allFields.flatMap fun field => field.ty.withArgs)

def typeArgs : Ty → List Ty
  | .named _ ts _ => ts
  | _ => []

def constArgs : Ty → List CArg
  | .named _ _ cs => cs
  | _ => []

def actuals (roots : List Ty) : Values :=
  (roots.flatMap typeArgs, roots.flatMap constArgs)

def images (v : Values) (σ : List Ty) (ρ : List CArg) : Values :=
  (v.1.map (Ty.subst σ ρ), v.2.map (CArg.subst ρ))

def vectors (roots : List Ty) (v : Values) : List Ty :=
  roots.flatMap fun
    | .named i ts cs => (listsUpTo v.1 ts.length).flatMap fun xs =>
        (listsUpTo v.2 cs.length).map fun ys => Ty.named i xs ys
    | _ => []

def extend (roots : List Ty) (v : Values) : Values :=
  let next := (vectors roots v).map fun t => images (actuals roots) (typeArgs t) (constArgs t)
  (v.1 ++ next.flatMap Prod.fst, v.2 ++ next.flatMap Prod.snd)

def levelAt (roots : List Ty) : Nat → Values
  | 0 =>
    let v := actuals roots
    let closed := images v [] []
    (v.1 ++ closed.1, v.2 ++ closed.2)
  | k + 1 => extend roots (levelAt roots k)

def Fits (v : Values) (ts : List Ty) (cs : List CArg) : Prop :=
  (∀ a ∈ ts, a ∈ v.1) ∧ (∀ c ∈ cs, c ∈ v.2)

def Shape (roots : List Ty) (i : DeclId) (ts : List Ty) (cs : List CArg) : Prop :=
  ∃ us ds, Ty.named i us ds ∈ roots ∧ ts.length = us.length ∧ cs.length = ds.length

variable {roots : List Ty} {ts σ : List Ty} {cs ρ : List CArg} {k j : Nat} {start t : Ty}

theorem fits_mono (h : Fits (levelAt roots k) ts cs) (le : k ≤ j) :
    Fits (levelAt roots j) ts cs := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [levelAt]
    exact ⟨fun a ha => List.mem_append_left _ (ih.1 a ha),
      fun c hc => List.mem_append_left _ (ih.2 c hc)⟩

theorem vector_mem {v : Values} (shape : Shape roots id ts cs) (fits : Fits v ts cs) :
    Ty.named id ts cs ∈ vectors roots v := by
  obtain ⟨us, ds, hm, ht, hc⟩ := shape
  exact List.mem_flatMap.mpr ⟨_, hm, List.mem_flatMap.mpr ⟨ts, mem_listsUpTo (Nat.le_of_eq ht) fits.1,
    List.mem_map.mpr ⟨cs, mem_listsUpTo (Nat.le_of_eq hc) fits.2, rfl⟩⟩⟩

private theorem base_args (hm : Ty.named id ts cs ∈ roots) : Fits (actuals roots) ts cs :=
  ⟨fun _ h => List.mem_flatMap.mpr ⟨_, hm, h⟩, fun _ h => List.mem_flatMap.mpr ⟨_, hm, h⟩⟩

private theorem next_args (hm : Ty.named x ts cs ∈ roots)
    (v : Ty.named id σ ρ ∈ vectors roots (levelAt roots k)) :
    Fits (levelAt roots (k+1)) (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)) := by
  have mem : images (actuals roots) σ ρ ∈ (vectors roots (levelAt roots k)).map
      (fun t => images (actuals roots) (typeArgs t) (constArgs t)) :=
    List.mem_map.mpr ⟨_, v, rfl⟩
  have args := base_args hm
  rw [levelAt]
  constructor
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨u, args.1 _ hu, rfl⟩⟩)
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem, List.mem_map.mpr ⟨b, args.2 _ hb, rfl⟩⟩)

private theorem getD_mem {α : Type} (xs : List α) (i : Nat) (a : α) :
    xs.getD i a ∈ xs ∨ xs.getD i a = a := by
  simp only [List.getD]
  cases e : xs[i]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? e)

private theorem same_args (hm : Ty.named x ts cs ∈ roots)
    (fits : Fits (levelAt roots k) σ ρ)
    (ok : (∀ a ∈ ts, typeOK a = true) ∧ (∀ c ∈ cs, constOK c = true)) :
    Fits (levelAt roots k) (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)) := by
  have args := base_args hm
  have base := fits_mono (roots := roots) (k := 0) (j := k) (ts := (levelAt roots 0).1)
    (cs := (levelAt roots 0).2) ⟨fun _ h => h, fun _ h => h⟩ (Nat.zero_le k)
  constructor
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
    · have closed : fixed u = true := by cases u <;> first | exact good | simp at hp
      rw [fixed_subst σ ρ u closed]
      exact base.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hu', rfl⟩))
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have ha' := args.2 a ha
    have good := ok.2 a ha
    by_cases hp : ∃ n, a = .param n
    · obtain ⟨n, rfl⟩ := hp
      rw [CArg.subst]
      rcases getD_mem ρ n (.param n) with hv | hv
      · exact fits.2 _ hv
      · rw [hv]
        exact base.2 _ (List.mem_append_left _ ha')
    · have closed : a.closed = true := by cases a <;> first | exact good | simp at hp
      rw [const_closed ρ a closed]
      exact base.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha', rfl⟩))


noncomputable def height (inv : Inventory) (id : DeclId) :=
  rank (Arc inv) (inv.decls.map Prod.fst) id

def Bounded (inv : Inventory) (start t : Ty) : Prop :=
  ∀ i us ds, Ty.named i us ds ∈ t.withArgs →
    Shape (templates inv start) i us ds ∧
    Fits (levelAt (templates inv start) (height inv i)) us ds

theorem initial (inv : Inventory) (start : Ty) : Bounded inv start start := by
  intro i us ds hm
  have src : Ty.named i us ds ∈ templates inv start := List.mem_append_left _ hm
  have args := base_args src
  refine ⟨⟨_, _, src, rfl, rfl⟩, fits_mono (k := 0) ?_ (Nat.zero_le _)⟩
  rw [levelAt]
  exact ⟨fun _ h => List.mem_append_left _ (args.1 _ h),
    fun _ h => List.mem_append_left _ (args.2 _ h)⟩

theorem below (h : Bounded inv start (.named id ts cs)) (ht : t ∈ ts) :
    Bounded inv start t := by
  intro i us ds hm
  apply h
  rw [Ty.withArgs, withArgsList_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, hm⟩)

private theorem substituted (h : Bounded inv start (.named id σ ρ)) (get : inv.find? id = some d)
    (hf : f ∈ d.allFields) (keep : fieldBlock inv id f = none)
    (sub : ∀ u ∈ t.withArgs, u ∈ f.ty.withArgs) : Bounded inv start (t.subst σ ρ) := by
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
  | named x ts cs ih =>
    have all := sub _ List.mem_cons_self
    have src : Ty.named x ts cs ∈ templates inv start :=
      List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, selected get, List.mem_flatMap.mpr ⟨_, hf, all⟩⟩)
    have edge : Arc inv id x := by
      unfold Arc dependencies
      rw [get]
      exact List.mem_flatMap.mpr ⟨_, hf, List.mem_filterMap.mpr ⟨_, all, rfl⟩⟩
    have path : Walk (Arc inv) id x := .next _ _ _ edge (.refl _)
    have owner := h id σ ρ List.mem_cons_self
    rw [Ty.subst, substList_eq_map]
    intro i us ds hu
    rw [Ty.withArgs, withArgsList_eq] at hu
    rcases List.mem_cons.mp hu with he | rest
    · cases he
      refine ⟨⟨_, _, src, List.length_map _, List.length_map _⟩, ?_⟩
      by_cases back : Walk (Arc inv) x id
      · have ranks : height inv id = height inv x := rank_eq _ path back
        rw [← ranks]
        exact same_args src owner.2 (cycle_args keep all back)
      · have inc : height inv id < height inv x :=
          rank_lt (List.mem_map.mpr ⟨_, selected get, rfl⟩) path back
        exact fits_mono (next_args src (vector_mem owner.1 owner.2)) inc
    · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp rest
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      apply ih b hb _ i us ds hu
      intro u hmem
      apply sub
      rw [Ty.withArgs, withArgsList_eq]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hb, hmem⟩)

/-- Erased measure for the stack. No vector product is built by the walk. -/
def cover (inv : Inventory) (start : Ty) :=
  let roots := templates inv start
  vectors roots (levelAt roots (inv.decls.map Prod.fst).length)

theorem covered (h : Bounded inv start (.named id ts cs)) : Ty.named id ts cs ∈ cover inv start :=
  let b := h id ts cs List.mem_cons_self
  vector_mem b.1 (fits_mono b.2 (rank_le _ _ _))

/-! ## Ordered successors -/

structure Obstruction where
  owner : Ty
  index : Nat
  reason : Block
  deriving Repr, BEq

abbrev Edges := List (Except Obstruction LayoutStep)

def fieldEdge (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg)
    (f : Field) (i : Nat) : Except Obstruction LayoutStep :=
  match fieldBlock inv id f with
  | some reason => .error ⟨.named id ts cs, i, reason⟩
  | none => .ok ⟨.named id ts cs, i, f.ty.subst ts cs⟩

def edges (inv : Inventory) : Ty → Edges
  | t@(.named id ts cs) =>
    match (rowOf inv t).layout with
    | .fieldsInSequence | .tagThenPayloads =>
      match inv.find? id with
      | none => []
      | some d => d.allFields.zipIdx.map fun (f, i) => fieldEdge inv id ts cs f i
    | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords =>
      (ts.take 1).map fun u => .ok ⟨t, 0, u⟩
    | _ => []
  | _ => []

theorem bounded_child {e : LayoutStep} (h : Bounded inv start t) (hm : .ok e ∈ edges inv t) :
    Bounded inv start e.child := by
  cases t <;> try cases hm
  case named i us ds =>
    rw [edges] at hm
    have fields {decl : Decl} (get : inv.find? i = some decl)
        (mem : Except.ok e ∈ decl.allFields.zipIdx.map (fun (f, j) => fieldEdge inv i us ds f j)) :
        Bounded inv start e.child := by
      obtain ⟨⟨a, j⟩, ha, eq⟩ := List.mem_map.mp mem
      have af : a ∈ decl.allFields := by
        have m := List.mem_map_of_mem (f := Prod.fst) ha
        simpa using m
      change fieldEdge inv i us ds a j = .ok e at eq
      unfold fieldEdge at eq
      split at eq
      · contradiction
      · rename_i keep
        cases eq
        exact substituted h get af keep (fun _ hu => hu)
    have elem (mem : Except.ok e ∈ (us.take 1).map
        (fun u => (Except.ok (ε := Obstruction) (LayoutStep.mk (.named i us ds) 0 u)))) :
        Bounded inv start e.child := by
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      cases eq
      exact below h (List.mem_of_mem_take ha)
    generalize layout : (rowOf inv (.named i us ds)).layout = cell at hm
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
