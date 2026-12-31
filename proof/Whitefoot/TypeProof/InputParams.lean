module

public import Whitefoot.TypeProof.InputScopes
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.FixedPoint

/-! # Fields name only their declaration's type parameters (#1619)

A field's type parameter comes from a type name its own declaration's
generic list declares, or from a type binder of one of its introductions.
A binding has no generic list, so its expansion names no type parameter.
Both facts read only the declarations' source shape, so every inventory
built from a program's declarations meets `FieldParams`: the whole
program's and a module's input alike. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView DeclRef TyW WTok Site)
open FixedPoint (FieldParams)
open PartTypes (header_types)

/-- Every type parameter a type names is below `n`. -/
def ParamsBelow (n : Nat) (t : Ty) : Prop := ∀ i ∈ t.paramsIn, i < n

theorem paramsInList_eq (ts : List Ty) : Ty.paramsInList ts = ts.flatMap Ty.paramsIn := by
  induction ts <;> simp [Ty.paramsInList, *]

theorem head_params {l : List Ty} {i : Nat} (h : i ∈ (l.headD .unit).paramsIn) :
    ∃ t ∈ l, i ∈ t.paramsIn := by
  cases l with
  | nil => simp [Ty.paramsIn] at h
  | cons t _ => exact ⟨t, List.mem_cons_self, h⟩

/-- A type parameter of a type name's type is a local's index or one its
type arguments name. -/
theorem params_namedTy {found : Found} {xs : List TArg} {sc : NameScope} {i : Nat}
    (hi : i ∈ (namedTy found xs sc).paramsIn) :
    (∃ l, found = .local l ∧ i = typeParamIndex sc.d l.name) ∨ ∃ t, TArg.ty t ∈ xs ∧ i ∈ t.paramsIn := by
  have arg : ∀ t ∈ xs.filterMap (fun | .ty t => some t | _ => none), TArg.ty t ∈ xs := by
    intro t ht
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp ht
    cases a with
    | ty u =>
      cases e
      exact ha
    | c _ => cases e
  have list : ∀ ts : List Ty, (∀ t ∈ ts, TArg.ty t ∈ xs) → i ∈ Ty.paramsInList ts →
      ∃ t, TArg.ty t ∈ xs ∧ i ∈ t.paramsIn := by
    intro ts hts h
    rw [paramsInList_eq] at h
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    exact ⟨t, hts t ht, h⟩
  cases found with
  | «local» l =>
    simp only [namedTy, Ty.paramsIn, List.mem_singleton] at hi
    exact .inl ⟨l, rfl, hi⟩
  | target t c =>
    right
    simp only [namedTy] at hi
    split at hi
    all_goals try simp only [Ty.paramsIn] at hi
    all_goals first
      | contradiction
      | exact list _ arg hi
      | (obtain ⟨u, hu, h⟩ := head_params hi; exact ⟨u, arg u hu, h⟩)
      | (simp at hi)

theorem prim_params {kw : String} {t : Ty} (h : primTy kw = some t) : t.paramsIn = [] := by
  unfold primTy at h
  obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> cases hx
  all_goals rfl

/-- An introduction's type binder is one of the declaration's type parameters. -/
theorem intro_index {sc : NameScope} {r : DeclRef} {items : List TyW} {j : Nat} {g : Modules.Generic}
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (e : introductionOf sc r items = some (j, g)) {b : String} (hb : b ∈ g.binders)
    (hty : Modules.isTypeId b = true) :
    typeParamIndex sc.d b < (boundsOf sc sc.d).length := by
  unfold introductionOf at e
  have mem := List.mem_of_find?_eq_some e
  unfold introductions at mem
  obtain ⟨hidx, hk⟩ := List.mem_filter.mp mem
  unfold Modules.indexed at hidx
  have hg : g ∈ sc.d.header.generics := (List.of_mem_zip hidx).2
  have kind : (g.kind == "interface") = true := by
    first
      | exact ((Bool.and_eq_true _ _).mp hk).1
      | (simp only [Bool.and_eq_true] at hk; exact hk.1)
  have bind : b ∈ typeBinders sc.d.header.generics :=
    List.mem_flatMap.mpr ⟨g, hg, by simp [kind, hb, hty]⟩
  change typeParamIndex sc.d b < (elaborate sc sc.d).tparams.length
  rw [← header_types, ModuleFields.type_count sc valid]
  simpa [typeParamIndex] using bind

/-- At a scope that reads its declaration's own locals, with valid
generics and at most `n` type parameters, every leaf names parameters below `n`. -/
theorem leaves_params {sc : NameScope} {site : Site} {n : Nat}
    (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true)
    (le : (boundsOf sc sc.d).length ≤ n) :
    Leaves (ParamsBelow n) sc none site (fun _ => True) where
  named q k _ found hl xs args := by
    intro i hi
    rcases params_namedTy hi with ⟨l, rfl, rfl⟩ | ⟨t, ht, hit⟩
    · exact Nat.lt_of_lt_of_le (ModuleFields.local_index locals valid hl) le
    · exact args t ht i hit
  prim kw t e := by
    intro i hi
    rw [prim_params e] at hi
    cases hi
  run _ h := h
  intro _ _ _ _ e _ hb hty := by
    intro i hi
    simp only [Ty.paramsIn, List.mem_singleton] at hi
    subst hi
    exact Nat.lt_of_lt_of_le (intro_index valid e hb hty) le

/-! ## Binding scopes -/

theorem generics_valid {d : DeclView} (shape : SourceRecord.shape d = true) :
    ∀ g ∈ d.header.generics, SourceRecord.genericParam g = true := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have gh : SourceRecord.genericHeader d = true := shape.1
  unfold SourceRecord.genericHeader at gh
  intro g hg
  split at gh
  all_goals first
    | exact List.all_eq_true.mp gh g hg
    | (rw [List.isEmpty_iff.mp gh] at hg; cases hg)

theorem binding_generics {b : DeclView} (shape : SourceRecord.shape b = true)
    (hk : (b.kind == .binding) = true) : b.header.generics = [] := by
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have gh : SourceRecord.genericHeader b = true := shape.1
  unfold SourceRecord.genericHeader at gh
  cases e : b.kind
  all_goals rw [e] at hk gh
  all_goals first
    | exact List.isEmpty_iff.mp gh
    | exact absurd hk (by decide)

theorem group_binding {sc : NameScope} {pt : Point} {site : Site} {q : Modules.Path} {r : DeclRef}
    {b : DeclView} (h : groupTarget sc pt site q = some (.binding r b)) : (b.kind == .binding) = true := by
  unfold groupTarget at h
  split at h
  · split at h
    · cases h
      assumption
    · split at h <;> cases h
  · cases h

theorem declSource_mem {p : Modules.Program} {r : DeclRef} {d : DeclView} {k : ModId} {g : FileId}
    (h : declSource p r d = some (k, g)) : d ∈ (p.view g).decls := by
  cases r with
  | prel => cases h
  | decl n name =>
    simp only [declSource] at h
    obtain ⟨g', hf, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have test := List.find?_some hf
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp test
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    rw [← e.2]
    exact hx

/-- A scope of `q` that reads a declaration with no generic list. -/
def BindingScope (q : Modules.Program) (src : NameScope) : Prop :=
  src.p = q ∧ src.locals = localsOf src.d ∧ src.d.header.generics = []

variable {q : Modules.Program}

theorem binding_scope (shape : ∀ f d, d ∈ (q.view f).decls → SourceRecord.shape d = true)
    {sc : NameScope} (hp : sc.p = q) {pt : Point} {site : Site} {x : Modules.Path} {r : DeclRef}
    {b : DeclView} (hg : groupTarget sc pt site x = some (.binding r b))
    {src : NameScope} (hs : scopeOf sc r b = some src) : BindingScope q src := by
  obtain ⟨⟨k, g⟩, hsrc, rfl⟩ := Option.map_eq_some_iff.mp hs
  have mem := declSource_mem hsrc
  rw [hp] at mem
  exact ⟨hp, rfl, binding_generics (shape g b mem) (group_binding hg)⟩

theorem bounds_nil {sc : NameScope} (h : sc.d.header.generics = []) : boundsOf sc sc.d = [] := by
  unfold boundsOf expandParams
  rw [h]
  first | rfl | simp [Modules.indexed]

theorem binding_leaves {src : NameScope} (B : BindingScope q src) :
    Leaves (ParamsBelow 0) src none src.d.site (fun _ => True) :=
  leaves_params B.2.1 (by rw [B.2.2]; intro g hg; cases hg)
    (by rw [bounds_nil B.2.2]; exact Nat.le_refl 0)

/-- A binding of `q` expands to arguments that name no type parameter. -/
theorem binding_params (shape : ∀ f d, d ∈ (q.view f).decls → SourceRecord.shape d = true) :
    ∀ depth sc r b, (∀ src, scopeOf sc r b = some src → BindingScope q src) →
      ∀ memo, MemoHolds (ParamsBelow 0) memo → ∀ xs memo',
        (bindingShapes depth sc r b).run memo = .ok (xs, memo') →
        ArgsHold (ParamsBelow 0) xs ∧ MemoHolds (ParamsBelow 0) memo' :=
  binding_hold (Q := ParamsBelow 0) (G := BindingScope q) (Cov := fun _ _ => True)
    (fun _ B => binding_leaves B)
    (fun _ B _ _ _ _ _ hg _ hs => binding_scope shape B.1 hg hs)
    (fun _ _ _ _ _ _ _ => trivial)

/-! ## Fields -/

/-- A type's own type parameters are its shape's. -/
theorem params_strip (t : Ty) : (strip t).paramsIn = t.paramsIn := by
  induction t using tyInduction with
  | named d ts cs fs ih =>
    rw [strip_named, Ty.paramsIn, Ty.paramsIn, paramsInList_eq, paramsInList_eq, List.flatMap_map]
    exact InputInventory.flatMap_congr' ih
  | run b t ih => rw [strip_run, Ty.paramsIn, Ty.paramsIn, ih]
  | _ => simp only [strip]

/-- A type a declaration of `q` writes names only its own type parameters. -/
theorem field_params (shape : ∀ f d, d ∈ (q.view f).decls → SourceRecord.shape d = true)
    {sc : NameScope} (hp : sc.p = q) (locals : sc.locals = localsOf sc.d)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true) (w : TyW) :
    ParamsBelow (boundsOf sc sc.d).length (elabTy! sc none w) := by
  unfold elabTy!
  cases e : elabTy sc none default w with
  | error =>
    intro i hi
    simp [Ty.paramsIn] at hi
  | ok t =>
    show ParamsBelow (boundsOf sc sc.d).length t
    have shaped := elab_strip e
    unfold shapeTy at shaped
    split at shaped <;> try contradiction
    rename_i ty he
    unfold ParamsBelow
    rw [← params_strip t, ← Except.ok.inj shaped]
    simp only [shapeArgs] at he
    obtain ⟨⟨⟨xs, rest⟩, memo'⟩, hr, e⟩ := map_ok he
    cases e
    obtain ⟨ka, _, _⟩ := items_hold (P := ParamsBelow (boundsOf sc sc.d).length) (Q := ParamsBelow 0)
      (sc := sc) (pt := none) (site := default) (Cov := fun _ => True)
      (binding := fun r b => bindingShapes (FullArguments.bound sc.p) sc r b)
      (leaves_params locals valid (Nat.le_refl _)) (fun _ h i hi => absurd (h i hi) (Nat.not_lt_zero i))
      (fun _ _ _ r b hg memo hm xs memo' run =>
        binding_params shape _ sc r b (fun src hs => binding_scope shape hp hg hs) memo hm xs memo' run)
      (w.length + 1) false 1 w (fun _ _ => trivial) [] (fun _ h => nomatch h) _ _ _ hr
    exact ka _ List.mem_cons_self

theorem elaborate_field {sc : NameScope} {d : DeclView} {fld : Field}
    (h : fld ∈ (elaborate sc d).allFields) : ∃ x ∈ d.fields, fld.ty = elabTy! sc none x.ty := by
  simp only [Decl.allFields, elaborate] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, (List.mem_filter.mp hx).1, rfl⟩
  · obtain ⟨vd, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨x, (List.mem_filter.mp hx).1, rfl⟩

/-- An inventory built from declarations of `q`'s records, each read in its
own record, meets `FieldParams` when those records have the source shape. -/
theorem fieldParams_ofNominals {pr : Modules.Params} {l3 : L3Params}
    {ds : List (ModId × FileId × DeclView)}
    (shape : ∀ f d, d ∈ (q.view f).decls → SourceRecord.shape d = true)
    (mem : ∀ x ∈ ds, x.2.2 ∈ (q.view x.2.1).decls) :
    FieldParams (Inventory.ofNominals pr l3 q ds) := by
  intro id dec hd fld hf i hi
  unfold Inventory.ofNominals at hd
  rcases List.mem_append.mp hd with fixed | own
  · exact (ModuleFields.fixed_field (pr := pr) (l3 := l3) (p := q) fixed hf).2.1.1 i hi
  · obtain ⟨⟨n, f, d⟩, src, eq⟩ := List.mem_filterMap.mp own
    dsimp only at eq
    split at eq <;> cases eq
    have valid := generics_valid (shape f d (mem _ src))
    obtain ⟨x, -, e⟩ := elaborate_field hf
    rw [e] at hi
    exact field_params shape (sc := NameScope.of pr l3 q n f d) rfl rfl valid x.ty i hi

/-! ## The two inventories -/

theorem nominalsFrom_mem {ms : List ModId} {decls : ModId → List (FileId × DeclView)}
    {x : ModId × FileId × DeclView} (h : x ∈ nominalsFrom ms decls) :
    x.1 ∈ ms ∧ (x.2.1, x.2.2) ∈ decls x.1 := by
  unfold nominalsFrom at h
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_eraseDups.mp hn, (List.mem_filter.mp hy).1⟩

private theorem lookup_some {l : List (FileId × Modules.RecordView)} {x : FileId} {r : Modules.RecordView}
    (h : l.lookup x = some r) : (x, r) ∈ l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    obtain ⟨a, b⟩ := y
    simp only [List.lookup] at h
    split at h
    · rename_i hb
      cases h
      rw [eq_of_beq hb]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

variable {p : Modules.Program}

/-- A declaration of a record of a module's input is one of the program's. -/
theorem read_view_decls (hs : SourceFormat p) (m : ModId) (x : FileId) {d : DeclView}
    (h : d ∈ ((read p m).program.view x).decls) : d ∈ (p.view x).decls := by
  unfold Modules.Program.view at h ⊢
  cases e : (read p m).program.records.lookup x with
  | none =>
    rw [e] at h
    first | cases h | simp at h
  | some r =>
    rw [e] at h
    have hit : hit p x = some r := entries_hit p m (x, r) (lookup_some e)
    rw [hit_eq hs] at hit
    rw [hit]
    exact h

theorem whole_params {pr : Modules.Params} {l3 : L3Params} (hs : SourceFormat p) :
    FieldParams (Inventory.ofProgram pr l3 p) :=
  fieldParams_ofNominals hs.shape fun x hx => by
    have hx' : x ∈ nominalsFrom p.unitModules (moduleDecls p) := hx
    exact (decls_file (nominalsFrom_mem hx').2).2

theorem input_params {pr : Modules.Params} {l3 : L3Params} (hs : SourceFormat p) (m : ModId) :
    FieldParams ((read p m).inventory pr l3) :=
  fieldParams_ofNominals (fun f d h => hs.shape f d (read_view_decls hs m f h)) <| by
    rintro ⟨n, f, d⟩ hx
    unfold ModuleInput.nominals at hx
    have hd := (nominalsFrom_mem hx).2
    dsimp only at hd
    split at hd
    · exact (decls_file hd).2
    · obtain ⟨d', hd', e⟩ := List.mem_map.mp hd
      cases e
      exact hd'

end Kernel.L3.ModuleInput
