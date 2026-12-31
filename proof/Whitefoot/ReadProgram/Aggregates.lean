module

public import Whitefoot.ReadProgram.Admission
public import Whitefoot.ChapterSettingProof.OwnSteps
public import Whitefoot.RowTypeTables

/-! # The shared field order of construction, destructuring and result lists -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
open L3
local instance aggregateDecEq : DecidableEq Ty := Ty.decEq

variable {I : ChapterInput} {t : Ty} {names : List String}

/-- The two uniqueness checks used by field lookup. No assumptions about
the behavior of operations or the spelling of constants are needed. -/
structure DistinctNames (I : ChapterInput) : Prop where
  variantNames : ∀ id d, I.inv.find? id = some d → (d.variants.map (·.name)).Nodup
  fieldNames : ∀ id d, I.inv.find? id = some d →
    (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup

theorem distinctNames (L : I.Lawful) : DistinctNames I := ⟨L.variantNames,L.fieldNames⟩

/-- The declaration supplying the names of all ordinary fields. A field
has a mode even when no value of its type is ever supplied. -/
structure DeclaredFields (I : ChapterInput) (t : Ty) (names : List String) : Prop where
  declaration : ∃ d, I.inv.declOf t = some d ∧ names = d.fields.map (·.name)
  plain : (rowOf I.inv t).parts ≠ .payloadFieldsOwned
  size : names.length = (I.cells.fields t).length
  modes : ∀ u ∈ I.cells.fields t, partMode u = some (.owned u)

theorem DeclaredFields.position (h : DeclaredFields I t names) (L : DistinctNames I)
    {i : Nat} {n : String} (get : names[i]? = some n) :
    ∃ u, (I.cells.fields t)[i]? = some u ∧ I.field (.owned t) n = some (i, .owned u) := by
  obtain ⟨d, hd, eq⟩ := h.declaration
  have unique : names.Nodup := by
    rw [eq]
    cases t with
    | named id _ _ _ => exact (L.fieldNames id d hd).1
    | _ => cases hd
  obtain ⟨lt, he⟩ := List.getElem?_eq_some_iff.mp get
  have idx := StateProof.indexIn_getElem names unique i lt
  rw [he] at idx
  rw [eq] at idx
  rw [h.size] at lt
  exact ⟨_, List.getElem?_eq_getElem lt, ChapterInput.field_of h.plain hd idx
    (List.getElem?_eq_getElem lt) (h.modes _ (List.getElem_mem lt))⟩

theorem DeclaredFields.structureRead (h : DeclaredFields I t names) (L : DistinctNames I) :
    StructRead I.chapterSetting (.owned t) 0 names := by
  refine ⟨?_, rfl, ?_⟩
  · change I.variants (.owned t) = none
    have no := h.plain
    cases t <;> simp [ChapterInput.variants, ChapterInput.tagged, no]
  · intro i n get
    obtain ⟨_, _, e⟩ := h.position L get
    change (I.field (.owned t) n).map Prod.fst = some i
    rw [e]; rfl

private theorem fitFields {us : List Ty} {ws : List Owned}
    (fit : TypedAs I.chapterSetting (us.map MT.owned) ws) : allFit I.cells us ws = true := by
  induction us generalizing ws with
  | nil =>
    have e : ws = [] := List.eq_nil_of_length_eq_zero fit.1
    subst ws; rfl
  | cons u us ih =>
    cases ws with
    | nil => cases fit.1
    | cons w ws =>
      have head : fitsTy I.cells u w = true := fit.2 (w,.owned u) List.mem_cons_self
      exact Bool.and_eq_true_iff.mpr ⟨head, ih
        ⟨Nat.succ.inj fit.1, fun p m => fit.2 p (List.mem_cons_of_mem _ m)⟩⟩

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "σ" => I.chapterSetting

/-- Read the list declaration once. Both packing and unpacking use this
order, even when two different fields have the same type. -/
def ListDeclarations : Prop :=
  ∀ f ∈ b.source.fns, f.results.length ≠ 1 → ∀ d, (sp).declared f.name = some d →
    ∃ t, d.resultTy = MT.owned t ∧ DeclaredFields I t f.results ∧
      Kernel.fieldTypes I.cells t 0 = some (I.cells.fields t) ∧ flagsFit I.cells t false 0 = true

theorem PlacesRead.lists (L : DistinctNames I) (lists : ListDeclarations b o p I)
    (f : SourceFn) (hf : f ∈ b.source.fns) (many : f.results.length ≠ 1)
    (d : DeclaredFn σ) (decl : (sp).declared f.name = some d)
    (k : Nat) (r : String) (get : f.results[k]? = some r) :
    ((σ).field d.resultTy r).map Prod.fst = some k := by
  obtain ⟨t, eq, fields, _⟩ := lists f hf many d decl
  obtain ⟨_, _, found⟩ := fields.position L get
  rw [eq]
  change (I.field (.owned t) r).map Prod.fst = some k
  rw [found]; rfl

theorem TypesRead.lists (L : DistinctNames I) (lists : ListDeclarations b o p I)
    (f : SourceFn) (hf : f ∈ b.source.fns) (many : f.results.length ≠ 1)
    (d : DeclaredFn σ) (ts : List MT) (ws : List Owned) (decl : (sp).declared f.name = some d)
    (types : f.results.map (@fieldTyOf σ (some d.resultTy)) = ts.map some)
    (fit : TypedAs σ ts ws) : (σ).typed (packResults ws) d.resultTy = true := by
  obtain ⟨t, eq, fields, shape, flags⟩ := lists f hf many d decl
  rw [eq] at types ⊢
  change f.results.map (fun n => (I.field (.owned t) n).bind fun p => some p.2) = ts.map some at types
  have size : f.results.length = ts.length := by simpa using congrArg List.length types
  have whole : packResults ws = .agg false 0 (Parts.ofList (ws.map some)) := by
    unfold packResults
    split
    · exact (many (size.trans fit.1.symm)).elim
    · rfl
  have equal : ts = (I.cells.fields t).map MT.owned := by
    apply map_some_inj
    rw [← types]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases h : f.results[i]? with
    | none =>
      have miss := List.getElem?_eq_none_iff.mp h
      rw [fields.size] at miss
      rw [List.getElem?_eq_none miss]; rfl
    | some n =>
      obtain ⟨u, get, e⟩ := fields.position L h
      rw [get]
      simp [e]
  rw [whole]
  subst ts
  exact (RowTypeTables.construct shape flags).2 ws (fitFields fit)

/-- At a constructor, the type checker needs only identify the field
types. Fitting the resulting value does not require evaluating the atoms. -/
theorem TypesRead.constructions
    (fields : ∀ f ∈ b.source.fns, ∀ x ∈ typedExprs f, ∀ k args ty,
      constructionOf p b.source x.2 = some (k, args) → (sp).exprTy f x.1 x.2 = some ty →
      ∃ t us, ty = MT.owned t ∧ flagsFit I.cells t false k = true ∧
        Kernel.fieldTypes I.cells t k = some us ∧
        args.map (operandTy sp f x.1) = (us.map MT.owned).map some)
    (f : SourceFn) (hf : f ∈ b.source.fns) (x : SPos × Tree) (hx : x ∈ typedExprs f)
    (k : Nat) (args : List Tree) (ty : MT) (ts : List MT) (ws : List Owned)
    (ctor : constructionOf p b.source x.2 = some (k, args)) (res : (sp).exprTy f x.1 x.2 = some ty)
    (read : args.map (operandTy sp f x.1) = ts.map some) (fit : TypedAs σ ts ws) :
    (σ).typed (.agg false k (Parts.ofList (ws.map some))) ty = true := by
  obtain ⟨t, us, rfl, flags, shape, eq⟩ := fields f hf x hx k args ty ctor res
  have e := map_some_inj (read.symm.trans eq)
  subst ts
  exact (RowTypeTables.construct shape flags).2 ws (fitFields fit)

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws
open L3

variable {I : ChapterInput} {t : Ty} {name : String} {k : Nat} {names : List String}

/-- The variant and fields read at a callee or arm, before looking up any
individual binder. -/
def DeclaredVariant (I : ChapterInput) (t : Ty) (name : String) (k : Nat) (names : List String) : Prop :=
  ∃ vs v us, I.tagged (.owned t) = some vs ∧ vs[k]? = some v ∧ name = v.name ∧
    names = v.fields.map (·.name) ∧ (I.cells.variants t)[k]? = some us ∧
    names.length = us.length ∧ ∀ u ∈ us, (partMode u).isSome = true

private theorem indexOfName {xs : List String} (unique : xs.Nodup)
    {i : Nat} {x : String} (get : xs[i]? = some x) : indexIn x xs = some i := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp get
  exact StateProof.indexIn_getElem xs unique i lt

theorem DeclaredVariant.read (h : DeclaredVariant I t name k names) (L : DistinctNames I) :
    (∀ g ∈ names, I.field (.owned t) g = none) ∧ VariantRead I.chapterSetting (.owned t) name k names := by
  obtain ⟨vs,v,us,tagged,atV,rfl,rfl,atU,size,modes⟩ := h
  have variants : I.chapterSetting.variants (.owned t) = some (vs.map Variant.name) := by
    change (I.tagged _).map _ = _
    rw [tagged]; rfl
  have distinct : (vs.map Variant.name).Nodup := by
    obtain ⟨_, id, _, _, _, d, _, hd, rfl⟩ := ChapterInput.tagged_spec tagged
    have unique := L.variantNames id d hd
    unfold Decl.variantsByTag
    split
    · rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 unique
    · exact unique
  have idx := indexOfName distinct
    (show (vs.map Variant.name)[k]? = some v.name by simp [atV])
  obtain ⟨parts,id,ts,cs,fs,d,rfl,found,rfl⟩ := ChapterInput.tagged_spec tagged
  refine ⟨fun g _ => by simp [ChapterInput.field, parts], ?_, ?_⟩
  · rw [variants]; exact idx
  · intro i n get
    have distinct := (L.fieldNames id d found).2 v (Decl.mem_variantsByTag (List.mem_of_getElem? atV))
    have pos := indexOfName distinct get
    have lt := (List.getElem?_eq_some_iff.mp get).1
    rw [size] at lt
    obtain ⟨m,mode⟩ := Option.isSome_iff_exists.mp (modes _ (List.getElem_mem lt))
    change (I.payloadField (.owned (.named id ts cs fs)) v.name n).map Prod.fst = some i
    simp only [ChapterInput.payloadField,tagged,Option.bind_some,idx,atV,pos,atU,List.getElem?_eq_getElem lt,
      mode,Option.map_some]

end Kernel.ReadProgram.Laws
