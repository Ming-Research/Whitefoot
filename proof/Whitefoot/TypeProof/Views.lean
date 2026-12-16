import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.PartsWalk
import Whitefoot.TypeProof.Instances
import Whitefoot.TypeProof.Typing
import Whitefoot.TypeProof.ViewResolution
import Whitefoot.TypeProof.ViewSlots
import Whitefoot.TypeProof.WrittenUses

/-! # The calls and value types of a reachable instance

A type projection forgets function arguments. Recover the whole nominal
application from the supplying argument before forming its demand.
-/

namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy constOperator foldOperands)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {r : DeclRef} {i : Instance}
  {s : Site} {a b : Argument} {t x : Ty} {id : DeclId} {ts : List Ty} {cs : List CArg}

/-! ## Prefix substitution

The accumulator can be any suffix. In particular, the next token after
an operand may already be a literal belonging to a different argument.
-/

private theorem operator_head (o : String) (args : List TyRef) (rest : TyRef) :
    substTok args (.head ("const " ++ o) 2) rest =
      (foldOperands o rest).getD (.head ("const " ++ o) 2 :: rest) := by
  cases h : constOperator ("const " ++ o) with
  | some op =>
    unfold constOperator at h
    have test := List.find?_some h
    have same : op = o := (String.append_right_inj "const ").mp (eq_of_beq test)
    change constOperator ("const " ++ o) = some op at h
    subst op
    simp [substTok, h]
  | none =>
    have absent : o ∉ ["+", "-", "*", "/", "%"] := by
      intro mem
      unfold constOperator at h
      have miss := List.find?_eq_none.mp h o mem
      simp at miss
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := absent
    have invalid (x y : Nat) : CArg.evalOp o x y = none := by
      unfold CArg.evalOp
      split <;> first | rfl | contradiction
    have unchanged : foldOperands o rest = none := by
      unfold foldOperands
      split
      · simp [CArg.foldOp, invalid]
      · rfl
    simp [substTok, h, unchanged]

private def refs (σ : List Ty) (ρ : List CArg) : List TyRef :=
  σ.map (Ty.toTyRef 0) ++ ρ.map (CArg.toTyRef 0)

variable {σ : List Ty} {ρ : List CArg} {inv : Inventory}

theorem const_prefix (σ : List Ty) {c : CArg} (scope : ConstScoped ρ.length c) (tail : TyRef) :
    (c.toTyRef σ.length).foldr (substTok (refs σ ρ)) tail =
      (c.subst ρ).toTyRef 0 ++ tail := by
  induction c generalizing tail with
  | lit | named => rfl
  | param k =>
    change k < ρ.length at scope
    simp only [CArg.toTyRef, List.foldr_cons, List.foldr_nil, substTok, refs, CArg.subst]
    rw [List.getElem?_append_right (by simp)]
    simp [List.getD_eq_getElem?_getD, scope]
  | op o a b ha hb =>
    rw [ConstScoped] at scope
    simp only [CArg.toTyRef, List.foldr_append, List.foldr_cons, ha scope.1, hb scope.2,
      operator_head]
    rw [CArg.subst]
    cases a.subst ρ <;> cases b.subst ρ <;>
      simp only [CArg.toTyRef, List.cons_append, List.nil_append, List.append_assoc,
        foldOperands, Option.getD_none]
    all_goals
      split <;> simp_all only [Option.map_some, Option.map_none, Option.getD_some,
        Option.getD_none, CArg.toTyRef, List.cons_append, List.nil_append]

private theorem consts_prefix (σ : List Ty) (scope : ∀ c ∈ cs, ConstScoped ρ.length c)
    (tail : TyRef) :
    (cs.flatMap (CArg.toTyRef σ.length)).foldr (substTok (refs σ ρ)) tail =
      (cs.map (CArg.subst ρ)).flatMap (CArg.toTyRef 0) ++ tail := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.foldr_append, const_prefix σ (scope c List.mem_cons_self),
      ih (fun x hx => scope x (List.mem_cons_of_mem _ hx)), List.map_cons,
      List.flatMap_cons, List.append_assoc]

-- The nominal head can also have arity two and two literal children.
-- The table and the module separator rule out each arithmetic spelling.
private theorem nominal_operator {d : Decl} (program : ProgramInventory inv)
    (found : inv.find? id = some d) : constOperator id.text = none := by
  have mem := find_mem found
  obtain ⟨own, eq⟩ := program
  rw [eq] at mem
  rcases List.mem_append.mp mem with fixed | localDecl
  · have table : (Prelude.decls ++ Host.decls).all
        (fun x => (constOperator x.1.text).isNone) = true := by decide +kernel
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp table (id, d) fixed)
  · obtain ⟨⟨m, n, decl⟩, _, same⟩ := List.mem_map.mp localDecl
    have key : DeclId.program m n = id := congrArg Prod.fst same
    subst id
    have colon : ':' ∈ (DeclId.program m n).text.toList := by
      simp [DeclId.text, Modules.DeclRef.text, String.toList_append,
        show ':' ∈ (toString ":").toList by decide]
    apply List.find?_eq_none.mpr
    intro op hx
    have plain : ["+", "-", "*", "/", "%"].all
        (fun s => !("const " ++ s).toList.contains ':') = true := by decide
    have noColon : ':' ∉ ("const " ++ op).toList := by
      simpa using List.all_eq_true.mp plain op hx
    have ne : "const " ++ op ≠ (DeclId.program m n).text := fun e => noColon (e.symm ▸ colon)
    simp [ne]

private theorem keep_head {h : String} (miss : constOperator h = none) (n : Nat)
    (args : List TyRef) (rest : TyRef) :
    substTok args (.head h n) rest = .head h n :: rest := by
  match n with
  | 0 | 1 | _ + 3 => rfl
  | 2 => simp [substTok, miss]

private theorem types_prefix (ts : List Ty)
    (each : ∀ u ∈ ts, ∀ tail : TyRef,
      (u.toTyRef σ.length).foldr (substTok (refs σ ρ)) tail =
        (u.subst σ ρ).toTyRef 0 ++ tail) (tail : TyRef) :
    (Ty.toTyRefList σ.length ts).foldr (substTok (refs σ ρ)) tail =
      Ty.toTyRefList 0 (Ty.substList σ ρ ts) ++ tail := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    rw [Ty.toTyRefList, List.foldr_append, each u List.mem_cons_self,
      ih (fun v hv => each v (List.mem_cons_of_mem _ hv)),
      Ty.substList, Ty.toTyRefList, List.append_assoc]

theorem type_prefix (program : ProgramInventory inv) (ok : Applied inv t)
    (scope : Scoped σ.length ρ.length t) (tail : TyRef) :
    (t.toTyRef σ.length).foldr (substTok (refs σ ρ)) tail =
      (t.subst σ ρ).toTyRef 0 ++ tail := by
  induction t using tyInduction generalizing tail with
  | int | float | unit => rfl
  | param k =>
    have hk := scope.1 k (by simp [Ty.paramsIn])
    simp only [Ty.toTyRef, List.foldr_cons, List.foldr_nil, substTok, refs, Ty.subst]
    rw [List.getElem?_append_left (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
  | run b u ih =>
    simp only [Ty.toTyRef, Ty.subst, List.foldr_cons, List.cons_append,
      ih (applied_run.mp ok) (scoped_run.mp scope)]
    rfl
  | named d us ds ih =>
    obtain ⟨⟨_, found, _⟩, apps⟩ := applied_named.mp ok
    obtain ⟨scopes, consts⟩ := scoped_named.mp scope
    have children := types_prefix us (fun u hu => ih u hu (apps u hu) (scopes u hu))
    have len : (Ty.substList σ ρ us).length = us.length := by simp [substList_eq_map]
    simp only [Ty.toTyRef, Ty.subst, List.foldr_append, List.foldr_cons, children,
      consts_prefix σ consts, keep_head (nominal_operator program found), len, List.length_map,
      List.cons_append, List.append_assoc]

theorem subst_type (program : ProgramInventory inv) (ok : Applied inv t)
    (scope : Scoped (typeParts i.args).length (constants i.args).length t) :
    substTy (encoding.pack i).tys (t.toTyRef (typeParts i.args).length) =
      (AtInstance i t).toTyRef 0 := by
  exact (type_prefix program ok scope []).trans (List.append_nil _)

/-! ## The value records of a definition -/

variable {m : Modules.ModId} {f : Modules.FileId} {d : Modules.DeclView}

section Projection
open Modules (FileId ModId DeclView RecordView definitionOf)

private def filled (pr : Params) (l3 : L3Params) (p : Modules.Program) (f : FileId) :=
  fillDecl pr l3 (Inventory.ofProgram pr l3 p) p f (p.readers f)

private theorem reader (hm : m ∈ p.unitModules) (hf : f ∈ p.recordsOf m) :
    m ∈ p.readers f :=
  List.mem_filter.mpr ⟨hm, List.contains_iff_mem.mpr hf⟩

/-- Lookup recovers this reader's result even when another module or
another occurrence of this module precedes it in the list. -/
private theorem filled_in (pr : Params) (l3 : L3Params) (d : DeclView)
    (hm : m ∈ p.unitModules) (hf : f ∈ p.recordsOf m) :
    (filled pr l3 p f d).typingIn m = typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d := by
  let result := fun n => typedDecl pr l3 (Inventory.ofProgram pr l3 p) p n f d
  have lookup (ms : List ModId) (h : m ∈ ms) :
      (ms.map fun n => (n, result n)).lookup m = some (result m) := by
    induction ms with
    | nil => contradiction
    | cons n ms ih =>
      by_cases eq : m = n
      · subst n
        simp
      · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
        exact ih ((List.mem_cons.mp h).resolve_left eq)
  exact congrArg (fun x : Option Modules.DeclTyping => x.getD {}) (lookup _ (reader hm hf))

private theorem typed_view (pr : Params) (l3 : L3Params) (p : Modules.Program) (f : FileId) :
    (p.typed pr l3).view f = typedRecord pr l3 (Inventory.ofProgram pr l3 p) p f (p.view f) := by
  let fill := typedRecord pr l3 (Inventory.ofProgram pr l3 p) p
  have look (rs : List (FileId × RecordView)) :
      (rs.map fun (k, v) => (k, fill k v)).lookup f = (rs.lookup f).map (fill f) := by
    induction rs with
    | nil => rfl
    | cons pair rs ih =>
      obtain ⟨k, v⟩ := pair
      by_cases eq : f = k
      · subst k
        simp
      · simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ih]
        <;> rfl
  change ((p.records.map fun (k, v) => (k, fill k v)).lookup f).getD {} =
    fill f ((p.records.lookup f).getD {})
  rw [look]
  cases p.records.lookup f with
  | none => dsimp only [fill, typedRecord, Option.map_none, Option.getD_none]; split <;> rfl
  | some => rfl

private theorem typed_decls (pr : Params) (l3 : L3Params)
    (hm : m ∈ p.unitModules) (hf : f ∈ p.recordsOf m) :
    ((p.typed pr l3).view f).decls = (p.view f).decls.map (filled pr l3 p f) := by
  rw [typed_view]
  dsimp only [typedRecord]
  split
  · rename_i empty
    have h := reader hm hf
    rw [List.isEmpty_iff.mp empty] at h
    contradiction
  · simp only [RecordView.decls, RecordView.mapDecls, Modules.itemDecls, List.filterMap_map,
      List.map_filterMap]
    congr 1
    funext it
    cases it <;> rfl

/-- Both searches choose the same file and declaration, including when
there is no definition. No uniqueness of record or declaration is needed. -/
private theorem typed_definition (pr : Params) (l3 : L3Params)
    (selected : ∀ n name, r = .decl n name → n ∈ p.unitModules) :
    definitionOf (p.typed pr l3) r =
      (definitionOf p r).map fun (n, file, body) => (n, file, filled pr l3 p file body) := by
  cases r with
  | prel => rfl
  | decl n name =>
    have hn := selected n name rfl
    have files : (p.typed pr l3).implRecords n = p.implRecords n := rfl
    have sub : p.implRecords n ⊆ p.recordsOf n := fun _ h => (List.mem_filter.mp h).1
    rw [definitionOf, definitionOf, files]
    generalize p.implRecords n = fs at sub ⊢
    induction fs with
    | nil => rfl
    | cons file fs ih =>
      have hf := sub List.mem_cons_self
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      let test := fun d : DeclView => d.name == name && d.kind == .func && d.body
      have find : ((p.typed pr l3).view file).decls.find? test =
          ((p.view file).decls.find? test).map (filled pr l3 p file) := by
        rw [typed_decls pr l3 hn hf, List.find?_map]
        <;> rfl
      rw [List.findSome?_cons, List.findSome?_cons, find]
      cases (p.view file).decls.find? test with
      | some => rfl
      | none => exact tail

theorem typed_resolveFn (pr : Params) (l3 : L3Params) (source : SourceFormat p)
    (m : ModId) (f : FileId) (q : Modules.Path) :
    Modules.resolveFn pr (p.typed pr l3) m f q = Modules.resolveFn pr p m f q := by
  rw [← ReportModules.resolveFn pr (p.typed pr l3), erase_typed pr l3 p source.unfilled]

private theorem selected_body (selected : ∀ n name, r = .decl n name → n ∈ p.unitModules)
    (found : definitionOf p r = some (m, f, d)) :
    m ∈ p.unitModules ∧ f ∈ p.recordsOf m ∧ d.kind = .func := by
  cases r with
  | prel => contradiction
  | decl n name =>
    obtain ⟨eq, hf, _, _, hk, _⟩ := definitionRecord found
    rw [← eq]
    exact ⟨selected n name rfl, (List.mem_filter.mp hf).1, hk⟩

/-- Project the actual record back to the written calls of its source.
Each template is interpreted in the scope supplying that definition. -/
theorem recorded_step {u : Modules.BoundUnit} (bound : Modules.boundUnit p = .ok u)
    (source : SourceFormat p) (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    (step : Modules.CallStep) :
    step ∈ Modules.callsOf pr (p.typed pr l3) (encoding.pack i) ↔
      ∃ sc, Defined pr l3 p i.fn sc ∧ ∃ k c, (k, c) ∈ sc.d.writtenCalls ∧
        ∃ ce, calleeView sc (typeBinders sc.d.header.generics).length k c = some ce ∧
          Modules.stepOf pr p sc.m sc.f (encoding.pack i) ⟨ce, c.site⟩ = some step := by
  have selected := reachable_module bound entry reach
  unfold Modules.callsOf
  rw [show (encoding.pack i).fn = i.fn from rfl, typed_definition pr l3 selected]
  cases found : definitionOf p i.fn with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, ⟨_, _, _, get, _⟩, _⟩
      rw [found] at get
      contradiction
  | some body =>
    obtain ⟨m, f, d⟩ := body
    obtain ⟨hm, hf, hk⟩ := selected_body selected found
    have same : Modules.stepOf pr (p.typed pr l3) m f (encoding.pack i) =
        Modules.stepOf pr p m f (encoding.pack i) := by
      funext c
      simp only [Modules.stepOf, typed_resolveFn pr l3 source]
    simp only [Option.map_some, filled_in pr l3 d hm hf, same,
      typingFillsView pr l3 (Inventory.ofProgram pr l3 p) p m f d hk, List.mem_filterMap]
    constructor
    · rintro ⟨_, ⟨⟨k, c⟩, mem, view⟩, out⟩
      obtain ⟨ce, h, rfl⟩ := Option.map_eq_some_iff.mp view
      exact ⟨_, ⟨m, f, d, found, rfl⟩, k, c, mem, ce, h, out⟩
    · rintro ⟨_, ⟨_, _, _, get, rfl⟩, k, c, mem, ce, h, out⟩
      cases Option.some.inj (get.symm.trans found)
      exact ⟨_, ⟨(k, c), mem, Option.map_eq_some_iff.mpr ⟨ce, h, rfl⟩⟩, out⟩

end Projection

/-- The prefix offset counts type binders, even when one introduction
expands to both type and function positions. -/
theorem binder_counts (source : SourceFormat p) (mem : d ∈ (p.view f).decls)
    (kind : d.kind = .func)
    (kinds : i.args.map Argument.kind = header (NameScope.of pr l3 p m f d)) :
    let sc := NameScope.of pr l3 p m f d
    (typeBinders d.header.generics).length = (typeParts i.args).length ∧
    (boundsOf sc d).length = (typeParts i.args).length ∧
    (constBinders d.header.generics).length = (constants i.args).length := by
  intro sc
  have shape := source.shape f d mem
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have generic : SourceRecord.genericHeader d = true := shape.1
  have valid : ∀ g ∈ d.header.generics, SourceRecord.genericParam g = true := by
    apply List.all_eq_true.mp
    simpa only [SourceRecord.genericHeader, kind] using generic
  obtain ⟨nt, nc⟩ := PartsWalk.counts i.args
  rw [nt, nc, kinds]
  exact ⟨(ModuleFields.type_count sc valid).symm, (PartTypes.header_types sc).symm,
    (PartTypes.header_consts sc).symm⟩

private theorem typeRoot_iff (found : Modules.definitionOf p i.fn = some (m, f, d)) :
    TypeRoot pr l3 p i t ↔
      ∃ w, ValueType (typeDecl (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p)).2 w ∧
        t = AtInstance i w := by
  constructor
  · rintro ⟨_, w, ⟨_, _, _, get, rfl⟩, value, eq⟩
    cases Option.some.inj (get.symm.trans found)
    exact ⟨w, value, eq⟩
  · rintro ⟨w, value, eq⟩
    exact ⟨_, w, ⟨m, f, d, found, rfl⟩, value, eq⟩

private theorem definition_info (found : Modules.definitionOf p r = some (m, f, d)) :
    d ∈ (p.view f).decls ∧ d.kind = .func := by
  cases r with
  | prel => contradiction
  | decl =>
    have hd := definitionRecord found
    exact ⟨hd.2.2.1, hd.2.2.2.2.1⟩

/-- Once the definition is selected, deduplication does not affect
either direction of membership, even when substitution identifies types. -/
theorem filled_types (program : ProgramInventory (Inventory.ofProgram pr l3 p))
    (source : SourceFormat p) (found : Modules.definitionOf p i.fn = some (m, f, d))
    (types : ScopeTypes (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p))
    (kinds : i.args.map Argument.kind = header (NameScope.of pr l3 p m f d))
    (ref : TyRef) :
    ref ∈ (typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d).types.map
        (substTy (encoding.pack i).tys) ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0 := by
  have info := definition_info found
  obtain ⟨offset, nt, nc⟩ := binder_counts source info.1 info.2 kinds
  let sc := NameScope.of pr l3 p m f d
  let cx := (typeDecl sc (Inventory.ofProgram pr l3 p)).2
  have subst (w : Ty) (val : ValueType cx w) :
      substTy (encoding.pack i).tys (w.toTyRef (typeBinders d.header.generics).length) =
        (AtInstance i w).toTyRef 0 := by
    obtain ⟨applied, scope⟩ := types.1 w val
    rw [offset]
    apply subst_type program applied
    rw [← nt, ← nc]
    exact scope
  simp only [typedDecl, info.2, ↓reduceIte, List.mem_map, mem_dedup]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have val := (valueType_iff cx w).mpr hw
    exact ⟨_, (typeRoot_iff found).mpr ⟨w, val, rfl⟩, subst w val⟩
  · rintro ⟨t, root, rfl⟩
    obtain ⟨w, val, rfl⟩ := (typeRoot_iff found).mp root
    exact ⟨_, ⟨w, (valueType_iff cx w).mp val, rfl⟩, subst w val⟩

/-- The type membership clause of ViewOf. A prelude or pending function
has neither value roots nor a body supplying type records. -/
theorem recorded_types {u : Modules.BoundUnit} (bound : Modules.boundUnit p = .ok u)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    (program : ProgramInventory (Inventory.ofProgram pr l3 p)) (source : SourceFormat p)
    (types : ∀ sc, Defined pr l3 p i.fn sc → ScopeTypes sc (Inventory.ofProgram pr l3 p))
    (kinds : ∀ sc, Defined pr l3 p i.fn sc → i.args.map Argument.kind = header sc) (ref : TyRef) :
    ref ∈ Modules.typesOf (p.typed pr l3) (encoding.pack i) ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0 := by
  have selected := reachable_module bound entry reach
  unfold Modules.typesOf
  rw [show (encoding.pack i).fn = i.fn from rfl, typed_definition pr l3 selected]
  cases found : Modules.definitionOf p i.fn with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, ⟨_, _, ⟨_, _, _, get, _⟩, _⟩, _⟩
      rw [found] at get
      contradiction
  | some body =>
    obtain ⟨m, f, d⟩ := body
    have defn : Defined pr l3 p i.fn (NameScope.of pr l3 p m f d) := ⟨m, f, d, found, rfl⟩
    obtain ⟨hm, hf, _⟩ := selected_body selected found
    simp only [Option.map_some, filled_in pr l3 d hm hf]
    exact filled_types program source found (types _ defn) (kinds _ defn) ref

/-! ## Complete substitutions

Use the expanded header's numbering for formals, and preserve the kind
of every argument in a nested application before testing its header.
-/

section Arguments
variable {xs ys : List Argument} {sc : NameScope} {ks : List Kind}

theorem full_members : fullList sc ks xs = true ↔ ∀ y ∈ xs, fullArgument sc ks y = true := by
  induction xs with
  | nil => simp [fullList]
  | cons a xs ih => rw [fullList, Bool.and_eq_true, ih, List.forall_mem_cons]

/- A source header is expanded at its declaration. For a PRE-1 header
only a group could make its list of kinds depend on the reading module.
Even the elaborated type of a const does not contribute to its kind. -/
private theorem plain_kinds (src dst : NameScope) (gs : List Modules.Generic)
    (plain : ∀ g ∈ gs, (g.kind == "interface") = false) :
    (expandParams src gs).map kindOf = (expandParams dst gs).map kindOf := by
  have valid : ∀ x ∈ Modules.indexed gs, (x.2.kind == "interface") = false := by
    intro x mem
    apply plain
    have h := List.mem_map_of_mem (f := Prod.snd) mem
    rwa [PartTypes.indexed_snd] at h
  unfold expandParams
  generalize Modules.indexed gs = ys at valid ⊢
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨i, g⟩ := x
    have ordinary : (g.kind == "interface") = false := valid _ List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, List.flatMap_cons, List.map_append,
      ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))]
    simp only [ordinary, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

theorem prelude_header {dst : NameScope} (same : sc.l3 = dst.l3) (n : String)
    (plain : ∀ sig, dst.l3.prelSig n = some sig → ∀ g ∈ sig.generics,
      (g.kind == "interface") = false) :
    functionHeader sc (.prel n) = functionHeader dst (.prel n) := by
  simp only [functionHeader, same]
  cases found : dst.l3.prelSig n with
  | none => rfl
  | some sig => simp only [Option.map_some, plain_kinds sc dst _ (plain sig found)]

mutual
theorem full_argument_in {dst : NameScope} (same : sc.pr = dst.pr ∧ sc.l3 = dst.l3 ∧ sc.p = dst.p)
    (rows : ∀ n, functionHeader sc (.prel n) = functionHeader dst (.prel n))
    (ks : List Kind) (a : Argument) : fullArgument sc ks a = fullArgument dst ks a := by
  cases a with
  | nominal d ys =>
    have eq : nominalHeader sc d = nominalHeader dst d := by
      cases d <;> simp only [nominalHeader, same.1, same.2.1, same.2.2]
    rw [fullArgument, fullArgument, full_list_in same rows ks ys]
    simp only [fitsNominal, eq]
  | function f ys =>
    have eq : functionHeader sc f = functionHeader dst f := by
      cases f with
      | prel n => exact rows n
      | decl => simp only [functionHeader, same.1, same.2.1, same.2.2]
    rw [fullArgument, fullArgument, eq, full_list_in same rows ks ys]
  | _ => rfl

theorem full_list_in {dst : NameScope} (same : sc.pr = dst.pr ∧ sc.l3 = dst.l3 ∧ sc.p = dst.p)
    (rows : ∀ n, functionHeader sc (.prel n) = functionHeader dst (.prel n))
    (ks : List Kind) (xs : List Argument) : fullList sc ks xs = fullList dst ks xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [fullList, fullList, full_argument_in same rows ks y, full_list_in same rows ks ys]
end

private theorem const_scope {n : Nat} {c : CArg} :
    constInScope n c = true ↔ ConstScoped n c := by
  induction c <;> simp [constInScope, ConstScoped, *]

private theorem closed_const {c : CArg} (scope : ConstScoped 0 c) : c.closed = true := by
  induction c with
  | lit | named => rfl
  | param => exact (Nat.not_lt_zero _ scope).elim
  | op _ _ _ left right =>
    rw [ConstScoped] at scope
    exact Bool.and_eq_true_iff.mpr ⟨left scope.1, right scope.2⟩

mutual
theorem full_closed (a : Argument) (h : fullArgument sc [] a = true) : a.closed = true := by
  cases a with
  | typeParam | fnParam => cases h
  | constant c =>
    rw [fullArgument, const_scope] at h
    exact closed_const h
  | nominal d ys | function d ys =>
    rw [fullArgument, Bool.and_eq_true] at h
    exact list_closed ys h.2
  | _ => rfl

theorem list_closed (xs : List Argument) (h : fullList sc [] xs = true) : closedArgs xs = true := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [fullList, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨full_closed a h.1, list_closed xs h.2⟩
end

theorem full_subterm (full : fullArgument sc ks a = true) (part : Subterm a b) :
    fullArgument sc ks b = true := by
  induction part with
  | self => exact full
  | nominal _ _ y _ mem _ ih | function _ _ y _ mem _ ih =>
    rw [fullArgument, Bool.and_eq_true] at full
    exact ih (full_members.mp full.2 y mem)
  | left _ _ _ _ _ ih =>
    rw [fullArgument, constInScope, Bool.and_eq_true] at full
    exact ih full.1
  | right _ _ _ _ _ ih =>
    rw [fullArgument, constInScope, Bool.and_eq_true] at full
    exact ih full.2

mutual
theorem substitute_full (ea : ExpandedArguments) (kinds : xs.map Argument.kind = ks)
    (args : fullList sc [] xs = true) (a : Argument) (h : fullArgument sc ks a = true) :
    ∃ b, substitute xs a = some b ∧ fullArgument sc [] b = true := by
  cases a with
  | typeParam j =>
    exact PartTypes.formal_actual (P := fun x => fullArgument sc [] x = true)
      ea kinds (full_members.mp args) .ty j h
  | fnParam j =>
    exact PartTypes.formal_actual (P := fun x => fullArgument sc [] x = true)
      ea kinds (full_members.mp args) .fn j h
  | constant c =>
    rw [fullArgument, const_scope] at h
    have scope : ConstScoped (constants xs).length c := by
      rw [(PartsWalk.counts xs).2, kinds]
      exact h
    refine ⟨.constant (c.subst (constants xs)), rfl, ?_⟩
    rw [fullArgument, const_scope]
    apply scope.subst
    intro u hu
    have closed := full_members.mp args _ (GeneratedProof.constant_mem hu)
    rw [fullArgument, const_scope] at closed
    exact closed
  | nominal d ys =>
    rw [fullArgument, Bool.and_eq_true] at h
    obtain ⟨zs, eq, same, all⟩ := substitute_list_full ea kinds args ys h.2
    refine ⟨.nominal d zs, by simp [substitute, eq], ?_⟩
    rw [fullArgument, Bool.and_eq_true]
    exact ⟨by simpa only [fitsNominal, same] using h.1, all⟩
  | function r ys =>
    rw [fullArgument, Bool.and_eq_true] at h
    obtain ⟨zs, eq, same, all⟩ := substitute_list_full ea kinds args ys h.2
    refine ⟨.function r zs, by simp [substitute, eq], ?_⟩
    rw [fullArgument, Bool.and_eq_true, same]
    exact ⟨h.1, all⟩
  | int | float | unit => exact ⟨_, rfl, rfl⟩

theorem substitute_list_full (ea : ExpandedArguments) (kinds : xs.map Argument.kind = ks)
    (args : fullList sc [] xs = true) (ys : List Argument) (h : fullList sc ks ys = true) :
    ∃ zs, substituteList xs ys = some zs ∧ zs.map Argument.kind = ys.map Argument.kind ∧
      fullList sc [] zs = true := by
  cases ys with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons a ys =>
    rw [fullList, Bool.and_eq_true] at h
    obtain ⟨b, hb, fb⟩ := substitute_full ea kinds args a h.1
    obtain ⟨zs, hz, same, fz⟩ := substitute_list_full ea kinds args ys h.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz],
      by simp only [List.map_cons, same, (ea.2.2.2.1 xs a b hb).1],
      Bool.and_eq_true_iff.mpr ⟨fb, fz⟩⟩
end

end Arguments

/-! ## Function arguments of an instance

Relate the ordered argument trees directly. Every formal has a slot.
The same child key is computed on a fresh traversal and on a memo hit.
-/

section Functions
open Modules (Inst FnArg ActualMemo fnActual fnActualsWith fnActuals)

private inductive Slots (caller : Inst) : List FnArg → List Inst → Prop where
  | nil : Slots caller [] []
  | formal {k : Nat} {j xs ys} : caller.fns[k]? = some j → Slots caller xs ys →
      Slots caller (.formal k :: xs) (j :: ys)
  | ref {r tys fs js xs ys} : Slots caller fs js → Slots caller xs ys →
      Slots caller (.ref r tys fs :: xs) (⟨r, tys.map (substTy caller.tys), js⟩ :: ys)

variable {caller : Inst} {fs : List FnArg} {js : List Inst}

private theorem Slots.unique (h : Slots caller fs js) {other : List Inst}
    (k : Slots caller fs other) : js = other := by
  induction h generalizing other with
  | nil => cases k; rfl
  | formal found _ ih =>
    cases k with
    | formal get rest => rw [Option.some.inj (found.symm.trans get), ih rest]
  | ref _ _ children tail =>
    cases k with
    | ref first rest => rw [children first, tail rest]

private def CorrectMemo (caller : Inst) (memo : ActualMemo) : Prop :=
  ∀ a j, memo.lookup a = some j → Slots caller [a] [j]

private theorem CorrectMemo.add {memo : ActualMemo} (ok : CorrectMemo caller memo)
    {a : FnArg} {j : Inst} (slot : Slots caller [a] [j]) :
    CorrectMemo caller ((a, j) :: memo) := by
  intro b k found
  by_cases same : b = a
  · subst b
    simp at found
    cases found
    exact slot
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same] at found
    exact ok b k found

private def Computes {α : Type} (caller : Inst) (op : StateM ActualMemo α) (result : α) : Prop :=
  ∀ memo, CorrectMemo caller memo →
    ∃ out, op.run memo = (result, out) ∧ CorrectMemo caller out

private theorem read_first {S α : Type} (k : S → StateM S α) (memo : S) :
    ((get : StateM S S) >>= k).run memo = (k memo).run memo := rfl

private theorem bind_result {S α β : Type} {op : StateM S α} {memo out : S}
    {x : α} (eq : op.run memo = (x, out)) (k : α → StateM S β) :
    (op >>= k).run memo = (k x).run out := by
  change (k (op.run memo).1).run (op.run memo).2 = _
  rw [eq]

private theorem compute_cons {a : FnArg} {j : Inst} (slot : Slots caller [a] [j])
    (head : Computes caller (fnActual caller a) (some j))
    (tail : Computes caller (fnActualsWith caller fs) js) :
    Computes caller (fnActualsWith caller (a :: fs)) (j :: js) := by
  intro memo ok
  rw [fnActualsWith, read_first]
  cases hit : memo.lookup a with
  | some v =>
    have eq : j = v := (List.cons.inj (slot.unique (ok a v hit))).1
    subst v
    obtain ⟨out, rest, valid⟩ := tail memo ok
    refine ⟨out, ?_, valid⟩
    rw [bind_result rest]
    rfl
  | none =>
    obtain ⟨mid, step, good⟩ := head memo ok
    obtain ⟨out, rest, valid⟩ := tail _ (good.add slot)
    refine ⟨out, ?_, valid⟩
    rw [bind_result step]
    have push : (modify (fun m : ActualMemo => (a, j) :: m) : StateM ActualMemo Unit).run mid =
        ((), (a, j) :: mid) := rfl
    rw [bind_result push, bind_result rest]
    rfl

private theorem Slots.compute (h : Slots caller fs js) :
    Computes caller (fnActualsWith caller fs) js := by
  induction h with
  | nil =>
    intro memo ok
    exact ⟨memo, by rw [fnActualsWith] <;> rfl, ok⟩
  | formal found _ ih =>
    refine compute_cons (.formal found .nil) ?_ ih
    intro memo ok
    exact ⟨memo, by rw [fnActual, found] <;> rfl, ok⟩
  | ref children _ first tail =>
    refine compute_cons (.ref children .nil) ?_ tail
    intro memo ok
    obtain ⟨out, step, good⟩ := first memo ok
    exact ⟨out, by rw [fnActual, bind_result step] <;> rfl, good⟩

private theorem Slots.actuals (h : Slots caller fs js) : fnActuals caller fs = js := by
  obtain ⟨_, result, _⟩ := h.compute [] (by intro a j hit; cases hit)
  change ((fnActualsWith caller fs).run []).1 = js
  rw [result]

/-- The two projections of an expanded call before substituting the caller.
The function projection preserves the nesting of function applications. -/
def argumentRefs (nt : Nat) (xs : List Argument) : List TyRef :=
  (typeParts xs).map (Ty.toTyRef nt) ++ (constants xs).map (CArg.toTyRef nt)

def functionRefs (nt : Nat) : List Argument → List FnArg
  | [] => []
  | .fnParam k :: xs => .formal k :: functionRefs nt xs
  | .function r ys :: xs => .ref r (argumentRefs nt ys) (functionRefs nt ys) :: functionRefs nt xs
  | _ :: xs => functionRefs nt xs

/-! The first memo in a call template shares by binding and member
ordinal. Unlike fnActuals, it can skip an entire subtree on a hit. The
index assigns each origin its independently projected subtree. -/

inductive Refers (nt : Nat) (index : EntryId → Option FnArg) :
    List XArg → List FnArg → Prop where
  | nil : Refers nt index [] []
  | ty {t xs fs} : Refers nt index xs fs → Refers nt index (.ty t :: xs) fs
  | const {a xs fs} : Refers nt index xs fs → Refers nt index (.c a :: xs) fs
  | formal {k xs fs} : Refers nt index xs fs →
      Refers nt index (.formal k :: xs) (.formal k :: fs)
  | entry {r ys origin xs gs fs} :
      (∀ k, origin = some k → index k = some (.ref r (callRefs nt ys) gs)) →
      Refers nt index ys gs → Refers nt index xs fs →
      Refers nt index (.entry r ys origin :: xs) (.ref r (callRefs nt ys) gs :: fs)

private abbrev RefMemo := List (EntryId × FnArg)

private def Indexed (index : EntryId → Option FnArg) (memo : RefMemo) : Prop :=
  ∀ k arg, memo.lookup k = some arg → index k = some arg

variable {nt : Nat} {index : EntryId → Option FnArg} {ws : List XArg}

private theorem Indexed.push {memo : RefMemo} (ok : Indexed index memo)
    {key : EntryId} {arg : FnArg} (atKey : index key = some arg) :
    Indexed index ((key, arg) :: memo) := by
  intro k ref hit
  by_cases eq : k = key
  · subst k
    simp at hit
    exact atKey.trans (congrArg some hit)
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at hit
    exact ok k ref hit

private theorem Refers.compute (h : Refers nt index ws fs) :
    ∀ memo, Indexed index memo →
      ∃ out, (fnArgsOf nt ws).run memo = (fs, out) ∧ Indexed index out := by
  induction h with
  | nil =>
    intro memo ok
    exact ⟨memo, by rw [fnArgsOf] <;> rfl, ok⟩
  | ty _ ih | const _ ih =>
    rw [fnArgsOf]
    · exact ih
    · intro _ eq; cases eq
    · intro _ _ _ eq; cases eq
  | formal _ ih =>
    intro memo ok
    obtain ⟨out, rest, valid⟩ := ih memo ok
    exact ⟨out, by rw [fnArgsOf, bind_result rest] <;> rfl, valid⟩
  | @entry r ys origin xs gs fs agrees _ _ first tail =>
    intro memo ok
    rw [fnArgsOf, read_first]
    cases origin with
    | none =>
      obtain ⟨mid, step, good⟩ := first memo ok
      obtain ⟨out, rest, valid⟩ := tail mid good
      refine ⟨out, ?_, valid⟩
      simp only [Option.bind]
      rw [bind_result step]
      change ((do return FnArg.ref r (callRefs nt ys) gs :: (← fnArgsOf nt xs)) :
        StateM RefMemo (List FnArg)).run mid = _
      rw [bind_result rest]
      <;> rfl
    | some key =>
      have atKey := agrees key rfl
      simp only [Option.bind_some]
      cases hit : memo.lookup key with
      | some arg =>
        have eq := Option.some.inj ((ok key arg hit).symm.trans atKey)
        subst arg
        obtain ⟨out, rest, valid⟩ := tail memo ok
        exact ⟨out, by rw [bind_result rest] <;> rfl, valid⟩
      | none =>
        obtain ⟨mid, step, good⟩ := first memo ok
        obtain ⟨out, rest, valid⟩ := tail _ (good.push atKey)
        refine ⟨out, ?_, valid⟩
        let arg := FnArg.ref r (callRefs nt ys) gs
        have push : (modify (fun m : RefMemo => (key, arg) :: m) : StateM RefMemo Unit).run mid =
            ((), (key, arg) :: mid) := rfl
        rw [bind_result step, bind_result push, bind_result rest]
        <;> rfl

theorem Refers.projection (h : Refers nt index ws fs) : (fnArgsOf nt ws).run' [] = fs := by
  obtain ⟨_, result, _⟩ := h.compute [] (by intro k arg hit; cases hit)
  change ((fnArgsOf nt ws).run []).1 = fs
  rw [result]

variable {xs ys zs : List Argument} {sc : NameScope} {ks : List Kind}

theorem functionView_of {k : Nat} {c : Modules.CallW}
    (resolved : (resolveFns sc (some k) c.site c.targs).run' [] = some ws)
    (types : XArg.types ws = typeParts xs) (consts : XArg.consts ws = constants xs)
    (refs : Refers nt index ws (functionRefs nt xs)) :
    functionView sc nt k c = some (.func c.callee (argumentRefs nt xs) (functionRefs nt xs)) := by
  rw [functionView, resolved]
  simp only [Option.bind_eq_bind, Option.bind_some, refs.projection, callRefs, types, consts]
  <;> rfl

private theorem split_substitution (h : substituteList xs (a :: ys) = some zs) :
    ∃ b bs, substitute xs a = some b ∧ substituteList xs ys = some bs ∧ zs = b :: bs := by
  rw [substituteList] at h
  obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs, hs, eq⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨b, bs, hb, hs, (Option.some.inj eq).symm⟩

private theorem constant_substitution (ea : ExpandedArguments) (h : substitute xs a = some b) :
    constants [b] = (constants [a]).map (CArg.subst (constants xs)) := by
  have kind := (ea.2.2.2.1 xs a b h).1
  cases a with
  | constant c =>
    rw [substitute] at h
    cases h
    rfl
  | _ => cases b <;> first | rfl | cases kind

private theorem parts_substitution (ea : ExpandedArguments) (h : substituteList xs ys = some zs) :
    typeParts zs = (typeParts ys).map (fun t => t.subst (typeParts xs) (constants xs)) ∧
    constants zs = (constants ys).map (CArg.subst (constants xs)) := by
  induction ys generalizing zs with
  | nil => rw [substituteList] at h; cases h; exact ⟨rfl, rfl⟩
  | cons a ys ih =>
    obtain ⟨b, bs, hb, hs, rfl⟩ := split_substitution h
    obtain ⟨types, values⟩ := ih hs
    constructor
    · rw [typeParts, typeParts, (ea.2.2.2.1 xs a b hb).2, types, List.map_append]
      cases typePart a <;> rfl
    · have cons (x : Argument) (l : List Argument) :
          constants (x :: l) = constants [x] ++ constants l := by cases x <;> rfl
      rw [cons b bs, cons a ys, values, constant_substitution ea hb, List.map_append]

/-- The same application check covers the arguments of nested callbacks. -/
def CheckedParts (inv : Inventory) (i : Instance) (xs : List Argument) : Prop :=
  ∀ y ∈ xs, ∀ z, Subterm y z → ∀ t, typePart z = some t →
    Applied inv t ∧ Scoped (typeParts i.args).length (constants i.args).length t

theorem argumentRefs_subst (ea : ExpandedArguments) (program : ProgramInventory inv)
    (checked : CheckedParts inv i xs) (full : fullList sc ks xs = true)
    (count : ks.count .const = (constants i.args).length)
    (sub : substituteList i.args xs = some ys) :
    (argumentRefs (typeParts i.args).length xs).map (substTy (encoding.pack i).tys) =
      keyTys ys := by
  obtain ⟨types, values⟩ := parts_substitution ea sub
  rw [argumentRefs, keyTys, types, values, List.map_append]
  congr 1
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro u hu
    obtain ⟨x, hx, ty⟩ := PartTypes.mem_typeParts hu
    obtain ⟨app, scope⟩ := checked x hx x (.self _) u ty
    exact subst_type program app scope
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c hc
    have h := full_members.mp full _ (GeneratedProof.constant_mem hc)
    rw [fullArgument, const_scope, count] at h
    exact (const_prefix (typeParts i.args) h []).trans (List.append_nil _)

/-- Filtering for function slots in the actual vector has exactly the
order of the function component of the key. Closedness excludes any
unsubstituted formal in the caller. -/
private theorem formal_slot (xs : List Argument) (closed : closedArgs xs = true)
    (k : Nat) (found : actual xs .fn k = some b) :
    ∃ r ys, b = .function r ys ∧
      (encodeFns xs)[k]? = some (encoding.pack ⟨r, ys⟩) := by
  induction xs generalizing k with
  | nil => simp [actual] at found
  | cons a xs ih =>
    rw [closedArgs, Bool.and_eq_true] at closed
    cases a with
    | fnParam => cases closed.1
    | function r ys =>
      change (Argument.function r ys :: xs.filter (fun a => a.kind == .fn))[k]? = some b at found
      rw [encodeFns]
      cases k with
      | zero => exact ⟨r, ys, (Option.some.inj found).symm, rfl⟩
      | succ k => exact ih closed.2 k found
    | _ =>
      rw [encodeFns]
      · exact ih closed.2 k found
      · intro _ _ impossible; cases impossible

theorem formal_key {k : Nat} {j : Instance} (closed : closedArgs i.args = true)
    (sub : substitute i.args (.fnParam k) = some (.function j.fn j.args)) :
    (encoding.pack i).fns[k]? = some (encoding.pack j) := by
  obtain ⟨_, _, eq, get⟩ := formal_slot _ closed k sub
  obtain ⟨rfl, rfl⟩ := Argument.function.inj eq
  exact get

private theorem skip_head (nt : Nat) (a : Argument) (h : a.kind ≠ .fn) (xs : List Argument) :
    functionRefs nt (a :: xs) = functionRefs nt xs ∧ encodeFns (a :: xs) = encodeFns xs := by
  cases a with
  | fnParam | function => exact (h rfl).elim
  | _ => rw [functionRefs, encodeFns] <;> simp

private theorem function_slots (ea : ExpandedArguments) (program : ProgramInventory inv)
    (closed : closedArgs i.args = true) (count : ks.count .const = (constants i.args).length)
    (xs ys : List Argument) (checked : CheckedParts inv i xs)
    (full : fullList sc ks xs = true) (sub : substituteList i.args xs = some ys) :
    Slots (encoding.pack i) (functionRefs (typeParts i.args).length xs) (encodeFns ys) := by
  cases xs with
  | nil =>
    rw [substituteList] at sub
    cases sub
    rw [functionRefs, encodeFns]
    exact .nil
  | cons a xs =>
    obtain ⟨b, bs, hb, hs, rfl⟩ := split_substitution sub
    rw [fullList, Bool.and_eq_true] at full
    have rest := function_slots ea program closed count xs bs
      (fun x hx => checked x (List.mem_cons_of_mem _ hx)) full.2 hs
    by_cases fn : a.kind = .fn
    · cases a with
      | fnParam k =>
        obtain ⟨r, zs, rfl, found⟩ := formal_slot _ closed k hb
        rw [functionRefs, encodeFns]
        exact .formal found rest
      | function r us =>
        rw [substitute] at hb
        obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.mp hb
        have args := full.1
        rw [fullArgument, Bool.and_eq_true] at args
        have nested : CheckedParts inv i us := by
          intro x hx y hy
          exact checked _ List.mem_cons_self y (.function r us x y hx hy)
        rw [functionRefs, encodeFns, ← argumentRefs_subst ea program nested args.2 count hv]
        exact .ref (function_slots ea program closed count us vs nested args.2 hv) rest
      | _ => cases fn
    · have skip : b.kind ≠ .fn := fun eq => fn ((ea.2.2.2.1 _ _ _ hb).1.symm.trans eq)
      rw [(skip_head (typeParts i.args).length _ fn xs).1, (skip_head 0 _ skip bs).2]
      exact rest

/-- Substituting the two projections in the call record gives exactly
the callee's key, including every nested function argument. -/
theorem call_key (ea : ExpandedArguments) (program : ProgramInventory inv)
    (closed : closedArgs i.args = true) (count : ks.count .const = (constants i.args).length)
    (checked : CheckedParts inv i xs) (full : fullList sc ks xs = true)
    (sub : substituteList i.args xs = some ys) (r : DeclRef) :
    Inst.mk r ((argumentRefs (typeParts i.args).length xs).map (substTy (encoding.pack i).tys))
      (fnActuals (encoding.pack i) (functionRefs (typeParts i.args).length xs)) =
      encoding.pack ⟨r, ys⟩ := by
  rw [argumentRefs_subst ea program checked full count sub,
    (function_slots ea program closed count xs ys checked full sub).actuals]
  rfl

end Functions

/-! ## From a written call to the next instance -/

section Calls
variable {sc : NameScope} {j : Instance} {xs ys : List Argument}
  {sel : Modules.Select} {u : Modules.BoundUnit}

private theorem checked_use (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (use : Use sc s a) :
    ∀ b, Subterm a b → ∀ t, typePart b = some t →
      ArgumentType (Inventory.ofProgram pr l3 p) (boundsOf sc sc.d) ((header sc).count .const) t := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  have check := (ea.1 pr l3 p m hm (args m hm).1).2 f d hd
  exact (check.1 args).2.2.2 s a use

private theorem checked_call (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (call : Call sc s a) :
    fullCall sc a = true := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  have check := (ea.1 pr l3 p m hm (args m hm).1).2 f d hd
  exact (check.1 args).2.1 s a call

/-- The expansion and binder counts used by the argument check suffice
for the entire function tree, including nested function actuals. -/
theorem checked_call_key (ea : ExpandedArguments) (formed : Formed pr l3 p)
    (scope : ScopeOf pr l3 p i.fn sc) (kinds : i.args.map Argument.kind = header sc)
    (closed : closedArgs i.args = true) (call : Call sc s (.function r xs))
    (sub : substituteList i.args xs = some ys) :
    Modules.Inst.mk r
      ((argumentRefs (typeParts i.args).length xs).map (Modules.substTy (encoding.pack i).tys))
      (Modules.fnActuals (encoding.pack i) (functionRefs (typeParts i.args).length xs)) =
      encoding.pack ⟨r, ys⟩ := by
  have all := checked_use ea formed.2 scope (s := s) (a := .function r xs) (.inl call)
  have full := checked_call ea formed.2 scope call
  rw [fullCall, Bool.and_eq_true] at full
  obtain ⟨nt, nc⟩ := PartsWalk.counts i.args
  rw [kinds, PartTypes.header_types] at nt
  rw [kinds] at nc
  refine call_key ea formed.1.1 closed nc.symm ?_ full.2 sub r
  intro y hy z hz t ht
  rw [nt, nc]
  exact all z (.function r xs y z hy hz) t ht

/-- Compare a written target to its template before specializing the
caller. The path of a direct call must resolve to that same declaration. -/
inductive Template (sc : NameScope) (nt : Nat) : Argument → Modules.Callee → Prop where
  | formal (k) : Template sc nt (.fnParam k) (.formal k)
  | direct {q r} (xs) (found : Modules.resolveFn sc.pr sc.p sc.m sc.f q = some r) :
      Template sc nt (.function r xs) (.func q (argumentRefs nt xs) (functionRefs nt xs))

private def Tracks (sc : NameScope) (nt : Nat) (s : Site) (target : Argument → Prop)
    (view : Option Modules.Callee) : Prop :=
  (∀ a, target a → ∃ ce, view = some ce ∧ Template sc nt a ce) ∧
  ∀ ce, view = some ce → ∀ caller dst site,
    Modules.stepOf sc.pr sc.p sc.m sc.f caller ⟨ce, s⟩ = some (.inst dst site) →
    ∃ a, target a ∧ Template sc nt a ce

/-- Each actual call has a template. Conversely, a template contributing
an instance must come from a target at this very occurrence. -/
def Templates (sc : NameScope) (k : Nat) (c : Modules.CallW) : Prop :=
  let nt := (typeBinders sc.d.header.generics).length
  Tracks sc nt c.site (TargetOf sc k c) (calleeView sc nt k c)

section Resolution
variable {nt k : Nat} {c : Modules.CallW}

/-- Resolve every expanded list to the recorded projections. The reverse
direction only needs existence when the reader produced a template. -/
def ReadsCall (sc : NameScope) (nt k : Nat) (c : Modules.CallW) : Prop :=
  (∀ xs, Expands sc (some k) c.site c.targs xs →
    functionView sc nt k c = some (.func c.callee (argumentRefs nt xs) (functionRefs nt xs))) ∧
  ∀ ce, functionView sc nt k c = some ce → ∃ xs, Expands sc (some k) c.site c.targs xs

private theorem direct_template (read : ReadsCall sc nt k c)
    (path : Modules.resolveFn sc.pr sc.p sc.m sc.f c.callee = some r) :
    Tracks sc nt c.site
      (fun a => ∃ xs, Expands sc (some k) c.site c.targs xs ∧ a = .function r xs)
      (functionView sc nt k c) := by
  constructor
  · rintro _ ⟨xs, exp, rfl⟩
    exact ⟨_, read.1 xs exp, .direct xs path⟩
  · intro ce view _ _ _ _
    obtain ⟨xs, exp⟩ := read.2 ce view
    cases Option.some.inj (view.symm.trans (read.1 xs exp))
    exact ⟨_, ⟨xs, exp, rfl⟩, .direct xs path⟩

private theorem no_template : Tracks sc nt s (fun _ => False) none :=
  ⟨fun _ h => h.elim, fun _ h => by cases h⟩

private theorem operation_template (op : Modules.OpKind) (ty : TyRef) :
    Tracks sc nt s (fun _ => False) (some (.op op ty)) := by
  refine ⟨fun _ h => h.elim, ?_⟩
  rintro _ eq _ _ _ step
  cases eq
  cases step

private theorem unresolved_template
    (miss : Modules.resolveFn sc.pr sc.p sc.m sc.f c.callee = none) :
    Tracks sc nt c.site (fun _ => False) (functionView sc nt k c) := by
  refine ⟨fun _ h => h.elim, ?_⟩
  intro ce view _ _ _ step
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp view
  cases eq
  simp only [Modules.stepOf, miss, Option.map_none] at step
  cases step

private theorem formal_template {name : String} (slot : SlotAt sc name) :
    Tracks sc nt s (fun a => ∃ j : Nat, (fnBinders sc)[j]? = some name ∧ a = .fnParam j)
      (((fnBinders sc).findIdx? (· == name)).map Modules.Callee.formal) := by
  constructor
  · rintro _ ⟨j, get, rfl⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨j, (slot j).mp get, rfl⟩, .formal j⟩
  · intro ce view _ _ _ _
    obtain ⟨j, get, rfl⟩ := Option.map_eq_some_iff.mp view
    exact ⟨_, ⟨j, (slot j).mpr get, rfl⟩, .formal j⟩

private theorem member_template {iface : Modules.DeclView} {name : String}
    (member : MemberAt iface name)
    (slots : ∀ gi g, memberApp sc r c = .ok (gi, g) → ∀ (j : Nat) mem,
      iface.members[j]? = some mem → mem.name = name → SlotAt sc s!"#{gi}.{j} {mem.name}") :
    Tracks sc nt c.site (fun a => ∃ gi g, memberApp sc r c = .ok (gi, g) ∧
      ∃ j l : Nat, ∃ mem, iface.members[j]? = some mem ∧ mem.name = name ∧
        (fnBinders sc)[l]? = some s!"#{gi}.{j} {mem.name}" ∧ a = .fnParam l)
      (match memberApp sc r c, (Modules.indexed iface.members).find? (·.2.name == name) with
       | .ok (gi, _), some (j, mem) =>
         ((fnBinders sc).findIdx? (· == s!"#{gi}.{j} {mem.name}")).map Modules.Callee.formal
       | _, _ => none) := by
  constructor
  · rintro _ ⟨gi, g, app, j, l, mem, get, eq, slot, rfl⟩
    have pos := (slots gi g app j mem get eq l).mp slot
    rw [app, (member j mem).mp ⟨get, eq⟩]
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨l, pos, rfl⟩, .formal l⟩
  · intro ce view _ _ _ _
    split at view
    next gi g j mem app found =>
      obtain ⟨get, eq⟩ := (member j mem).mpr found
      obtain ⟨l, pos, rfl⟩ := Option.map_eq_some_iff.mp view
      have slot := (slots gi g app j mem get eq l).mpr pos
      exact ⟨_, ⟨gi, g, app, j, l, mem, get, eq, slot, rfl⟩, .formal l⟩
    · contradiction

theorem templates_of (src : SourceFormat p) (args : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (written : (k, c) ∈ sc.d.writtenCalls)
    (checked : CheckedScope sc (Inventory.ofProgram pr l3 p))
    (read : ReadsCall sc (typeBinders sc.d.header.generics).length k c) :
    Templates sc k c := by
  have src' : SourceFormat sc.p := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scope
    exact src
  have slots := slot_at checked src'
  have path := direct_path sc (some k) c
  change Tracks sc (typeBinders sc.d.header.generics).length c.site
    (fun a => TargetOf sc k c a) (calleeView sc (typeBinders sc.d.header.generics).length k c)
  simp only [TargetOf, resolveCallee, TCtx.of, calleeView]
  cases found : (Id.run ((resolveCalleeIn sc (some k) c).run {})).1 with
  | none =>
    dsimp only
    split
    · exact no_template
    · rename_i miss
      cases hit : Modules.resolveFn sc.pr sc.p sc.m sc.f c.callee with
      | none => exact unresolved_template hit
      | some => simp [hit] at miss
  | some result =>
    rw [found] at path
    cases result with
    | construct => exact no_template
    | op => exact operation_template _ _
    | formal g => exact formal_template (slots g.name)
    | member r iface name =>
      exact member_template (member_at src args scope written found)
        (fun _ _ _ _ _ _ _ => slots _)
    | source => exact direct_template read path
    | prelude n =>
      dsimp only
      cases ex : sc.l3.exchange n with
      | true =>
        simp only [true_or, true_and, ↓reduceIte]
        exact direct_template read path
      | false =>
        cases op : sc.l3.opKind n with
        | none =>
          simp only [Bool.false_eq_true, ↓reduceIte, or_true, true_and]
          exact direct_template read path
        | some kind =>
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or, false_and]
          exact operation_template _ _

end Resolution

/-! ## Complete arguments at the point of supply -/

/-- A direct exchange has an implicit operand. A callback of the same
name has an explicit type actual. Both supply complete lists, and for a
source target both select the ordinary declaration header. -/
def Supplied (sc : NameScope) (r : DeclRef) (xs : List Argument) : Prop :=
  fullList sc [] xs = true ∧ ∀ m n, r = .decl m n →
    ∃ dst, boundaryScope sc.pr sc.l3 sc.p r = some dst ∧ xs.map Argument.kind = header dst

private theorem supplied_of_header (args : fullList sc [] xs = true)
    (found : directHeader sc r = some (xs.map Argument.kind) ∨
      functionHeader sc r = some (xs.map Argument.kind)) : Supplied sc r xs := by
  refine ⟨args, ?_⟩
  rintro m n rfl
  have get : (boundaryScope sc.pr sc.l3 sc.p (.decl m n)).map header =
      some (xs.map Argument.kind) := by
    rcases found with h | h <;> exact h
  obtain ⟨dst, boundary, same⟩ := Option.map_eq_some_iff.mp get
  exact ⟨dst, boundary, same.symm⟩

private theorem supplied_call (ea : ExpandedArguments)
    (kinds : xs.map Argument.kind = header sc) (args : fullList sc [] xs = true)
    (full : fullCall sc a = true) (sub : substitute xs a = some b) :
    ∃ f ys, b = .function f ys ∧ Supplied sc f ys := by
  cases a with
  | fnParam k =>
    obtain ⟨f, ys, rfl, _⟩ := formal_slot xs (list_closed _ args) k sub
    obtain ⟨v, eq, ok⟩ := substitute_full ea kinds args (.fnParam k) full
    cases Option.some.inj (eq.symm.trans sub)
    rw [fullArgument, Bool.and_eq_true] at ok
    exact ⟨f, ys, rfl, supplied_of_header ok.2 (.inr (eq_of_beq ok.1))⟩
  | function f ys =>
    rw [fullCall, Bool.and_eq_true] at full
    obtain ⟨zs, eq, same, ok⟩ := substitute_list_full ea kinds args ys full.2
    rw [substitute, eq, Option.map_some] at sub
    cases sub
    refine ⟨f, zs, rfl, supplied_of_header ok (.inl ?_)⟩
    rw [same]
    exact eq_of_beq full.1
  | _ => cases full

theorem request_arguments (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (bound : Modules.boundUnit p = .ok u) (entry : Entry pr l3 p r)
    (reach : Reachable pr l3 p r i) (step : Requests pr l3 p i j s)
    (complete : ∀ sc, Defined pr l3 p i.fn sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true) :
    ∃ sc, Defined pr l3 p i.fn sc ∧ Supplied sc j.fn j.args := by
  obtain ⟨sc, a, body, call, sub⟩ := step
  have scope := reachable_definition_scope bound entry reach body
  obtain ⟨kinds, ready⟩ := complete sc body
  obtain ⟨f, ys, eq, ok⟩ := supplied_call ea kinds ready (checked_call ea args scope call) sub
  obtain ⟨rfl, rfl⟩ := Argument.function.inj eq
  exact ⟨sc, body, ok⟩

/-- A nominal under a function is always under one of its actuals.
This also handles a demand several callbacks below the outer target. -/
theorem supplied_nominal {d : NominalDemand} (args : fullList sc [] xs = true)
    (part : Subterm (.function r xs) d.term) : fullArgument sc [] d.term = true := by
  unfold NominalDemand.term at part ⊢
  cases part with
  | function _ _ x _ mem sub => exact full_subterm (full_members.mp args x mem) sub

private theorem checked_argument (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (use : ArgumentUse sc s a) :
    fullArgument sc (header sc) a = true := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  have check := (ea.1 pr l3 p m hm (args m hm).1).2 f d hd
  exact (check.1 args).2.2.1 s a use

theorem supplied_signature (ea : ExpandedArguments) (pass : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (kinds : xs.map Argument.kind = header sc)
    (args : fullList sc [] xs = true) (use : SignatureItem sc a)
    (sub : substitute xs a = some b) : fullArgument sc [] b = true := by
  have full := checked_argument ea pass scope (signatureArgument use)
  obtain ⟨v, eq, ok⟩ := substitute_full ea kinds args a full
  cases Option.some.inj (eq.symm.trans sub)
  exact ok

/-- A constant's type is read in the declaring record. Its source shape
gives an empty parameter list and a nonempty type, so it is among the
checked written arguments even for a read from another module. -/
theorem supplied_constant (ea : ExpandedArguments) (pass : ArgumentsPass pr l3 p)
    (bound : Modules.boundUnit p = .ok u) (input : SourceFormat p)
    (scope : ScopeOf pr l3 p r sc) {src : NameScope}
    (read : (s, src) ∈ constantSources sc) (item : ItemAt src none src.d.site src.d.constTy a) :
    src = NameScope.of pr l3 p src.m src.f src.d ∧ fullArgument src [] a = true := by
  have selected : Selection.InUnit u sc := by
    obtain ⟨m, hm, f, decl, hd, _, _, rfl⟩ := scope
    simp only [Modules.Program.unitModules, bound] at hm
    obtain ⟨g, hg, rows⟩ := List.mem_flatMap.mp hd
    obtain ⟨d', hd', eq⟩ := List.mem_map.mp rows
    cases eq
    exact ⟨bound, hm, hg, hd'⟩
  obtain ⟨owner, hk, source⟩ := selected.constant_decl read
  have atSource : src = NameScope.of pr l3 p src.m src.f src.d := by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scope
    exact source
  refine ⟨atSource, ?_⟩
  have same : src.p = p := congrArg NameScope.p atSource
  have decl : src.d ∈ (p.view src.f).decls := by rw [← same]; exact owner.decl
  have file : src.f ∈ p.recordsOf src.m := by rw [← same]; exact owner.file
  have kind : src.d.kind = .constDecl := by
    cases h : src.d.kind <;> rw [h] at hk <;> first | rfl | cases hk
  have shape := input.shape _ _ decl
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  have empty := shape.1
  simp only [SourceRecord.genericHeader, kind, List.isEmpty_iff] at empty
  have head : header src = [] := by rw [header, empty] <;> rfl
  have valid := shape.2.2.2.2.1
  rw [ite_eq_left hk] at valid
  have tokens := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  have present : src.d.constTy.isEmpty = false := by
    cases e : src.d.constTy with
    | nil => rw [e] at tokens; cases tokens
    | cons => rfl
  have use : ArgumentUse src src.d.site a := by
    refine .inr (.inl ⟨none, src.d.constTy, .inl ?_, item⟩)
    simp only [rawItems, List.mem_append]
    repeat apply Or.inl
    simp only [Modules.DeclView.writtenTypes, List.mem_append]
    exact .inl (.inl (.inr (by simp [present])))
  have home : src.m ∈ p.unitModules := by
    simp only [Modules.Program.unitModules, bound]
    exact owner.home
  have check : ApplicationChecks src := by
    rw [atSource]
    exact (ea.1 pr l3 p _ home (pass _ home).1).2 _ _
      (List.mem_flatMap.mpr ⟨src.f, file, List.mem_map.mpr ⟨src.d, decl, rfl⟩⟩)
  have localPass : ArgumentsPass src.pr src.l3 src.p := by rw [atSource]; exact pass
  rw [← head]
  exact (check.1 localPass).2.2.1 _ _ use

theorem supplied_use (ea : ExpandedArguments) (pass : ArgumentsPass pr l3 p)
    (scope : ScopeOf pr l3 p r sc) (kinds : xs.map Argument.kind = header sc)
    (args : fullList sc [] xs = true) (use : Use sc s a)
    (sub : substitute xs a = some b) {d : NominalDemand} (part : Subterm b d.term) :
    fullArgument sc [] d.term = true := by
  rcases use with call | arg
  · obtain ⟨f, ys, rfl, ok⟩ := supplied_call ea kinds args (checked_call ea pass scope call) sub
    exact supplied_nominal ok.1 part
  · obtain ⟨v, eq, ok⟩ := substitute_full ea kinds args a (checked_argument ea pass scope arg)
    cases Option.some.inj (eq.symm.trans sub)
    exact full_subterm ok part

private theorem template_step (ea : ExpandedArguments) (formed : Formed pr l3 p)
    (source : SourceFormat p) (body : Defined pr l3 p i.fn sc)
    (scope : ScopeOf pr l3 p i.fn sc) (kinds : i.args.map Argument.kind = header sc)
    (args : fullList sc [] i.args = true) (call : Call sc s a) {ce : Modules.Callee}
    (tmpl : Template sc (typeBinders sc.d.header.generics).length a ce) :
    ∃ dst : Instance, substitute i.args a = some (.function dst.fn dst.args) ∧
      Modules.stepOf pr p sc.m sc.f (encoding.pack i) ⟨ce, s⟩ =
        some (.inst (encoding.pack dst) s) := by
  have closed := list_closed _ args
  have full := checked_call ea formed.2 scope call
  cases tmpl with
  | formal k =>
    obtain ⟨b, sub, _⟩ := substitute_full ea kinds args (.fnParam k) full
    obtain ⟨g, zs, rfl, key⟩ := formal_slot _ closed k sub
    refine ⟨⟨g, zs⟩, sub, ?_⟩
    change Option.map (fun v => Modules.CallStep.inst v s) ((encodeFns i.args)[k]?) = _
    rw [key] <;> rfl
  | @direct q g xs found =>
    rw [fullCall, Bool.and_eq_true] at full
    obtain ⟨ys, sub, _, _⟩ := substitute_list_full ea kinds args xs full.2
    have key := checked_call_key ea formed scope kinds closed call sub
    refine ⟨⟨g, ys⟩, by simp [substitute, sub], ?_⟩
    obtain ⟨m, f, d, get, rfl⟩ := body
    have info := definition_info get
    have offset := (binder_counts source info.1 info.2 kinds).1
    change Modules.resolveFn pr p m f q = some g at found
    simp only [Modules.stepOf, NameScope.of, found, Option.map_some, offset, key]

/-- Both directions retain the site, even if two calls have the same
instance key or one actual is shared by several formal slots. -/
theorem recorded_calls (ea : ExpandedArguments) (formed : Formed pr l3 p)
    (bound : Modules.boundUnit p = .ok u) (source : SourceFormat p)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    (complete : ∀ sc, Defined pr l3 p i.fn sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true)
    (templates : ∀ sc, Defined pr l3 p i.fn sc →
      ∀ k c, (k, c) ∈ sc.d.writtenCalls → Templates sc k c)
    (dst : Modules.Inst) (site : Site) :
    Modules.CallStep.inst dst site ∈ Modules.callsOf pr (p.typed pr l3) (encoding.pack i) ↔
      ∃ j, Requests pr l3 p i j site ∧ dst = encoding.pack j := by
  rw [recorded_step bound source entry reach]
  constructor
  · rintro ⟨sc, body, k, c, mem, ce, view, step⟩
    have same : sc.pr = pr ∧ sc.p = p := by
      obtain ⟨_, _, _, _, rfl⟩ := body
      exact ⟨rfl, rfl⟩
    obtain ⟨a, target, tmpl⟩ := (templates sc body k c mem).2 ce view (encoding.pack i) dst site
      (by rw [same.1, same.2]; exact step)
    have call : Call sc c.site a := ⟨k, c, mem, rfl, target⟩
    obtain ⟨kinds, args⟩ := complete sc body
    obtain ⟨j, sub, out⟩ := template_step ea formed source body
      (reachable_definition_scope bound entry reach body) kinds args call tmpl
    obtain ⟨eq, rfl⟩ := Modules.CallStep.inst.inj (Option.some.inj (step.symm.trans out))
    exact ⟨j, ⟨sc, a, body, call, sub⟩, eq⟩
  · rintro ⟨j, ⟨sc, a, body, ⟨k, c, mem, rfl, target⟩, sub⟩, rfl⟩
    obtain ⟨ce, view, tmpl⟩ := (templates sc body k c mem).1 a target
    have call : Call sc c.site a := ⟨k, c, mem, rfl, target⟩
    obtain ⟨kinds, args⟩ := complete sc body
    obtain ⟨other, sub', out⟩ := template_step ea formed source body
      (reachable_definition_scope bound entry reach body) kinds args call tmpl
    have eq : j = other := by
      obtain ⟨fn, actuals⟩ := Argument.function.inj (Option.some.inj (sub.symm.trans sub'))
      change Instance.mk j.fn j.args = Instance.mk other.fn other.args
      rw [fn, actuals]
    rw [eq]
    exact ⟨sc, body, k, c, mem, ce, view, out⟩

/-- Keep the applications inside callbacks as well as the outer one.
A later call through a formal can select any of these applications. -/
private def AppliedCalls (inv : Inventory) (i : Instance) : Prop :=
  ∀ g xs, Subterm (.function i.fn i.args) (.function g xs) →
    ∀ t ∈ typeParts xs, Applied inv t

private theorem applied_step (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (before : AppliedCalls (Inventory.ofProgram pr l3 p) i)
    (scope : ScopeOf pr l3 p i.fn sc) (call : Call sc s a)
    (sub : substitute i.args a = some (.function j.fn j.args)) :
    AppliedCalls (Inventory.ofProgram pr l3 p) j := by
  intro g zs part t ht
  rcases GeneratedProof.origin (d := .function g) (ys := zs) part rfl sub with
    ⟨x, hx, old⟩ | ⟨us, written, eq⟩
  · exact before g zs (.function _ _ x _ hx old) t ht
  rw [(parts_substitution ea eq).1] at ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  obtain ⟨y, hy, ty⟩ := PartTypes.mem_typeParts hv
  have nested : Subterm a y :=
    GeneratedProof.trans written (.function g us y y hy (.self _))
  have app := (checked_use ea args scope (s := s) (.inl call) y nested v ty).1
  exact app.subst (before i.fn i.args (.self _)) _

private theorem applied_walk (ea : ExpandedArguments) (args : ArgumentsPass pr l3 p)
    (bound : Modules.boundUnit p = .ok u) (entry : Entry pr l3 p r)
    (path : Walk (Calls pr l3 p) i j) :
    Reachable pr l3 p r i → AppliedCalls (Inventory.ofProgram pr l3 p) i →
      AppliedCalls (Inventory.ofProgram pr l3 p) j := by
  induction path with
  | refl => exact fun _ h => h
  | next x y _ step _ ih =>
    intro reach before
    refine ih (GeneratedProof.joinWalk reach (.next x y y step (.refl _))) ?_
    obtain ⟨s, sc, a, body, call, sub⟩ := step
    exact applied_step ea args before (reachable_definition_scope bound entry reach body) call sub

theorem applied_actuals (ea : ExpandedArguments) (passed : ModulesPass pr l3 sel p u)
    (args : ArgumentsPass pr l3 p) (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i) :
    ∀ t ∈ typeParts i.args, Applied (Inventory.ofProgram pr l3 p) t := by
  obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
  have start : AppliedCalls (Inventory.ofProgram pr l3 p) (root r) := by
    intro g xs part
    change Subterm (.function r []) (.function g xs) at part
    cases part with
    | self => intro t ht; cases ht
    | function => rename_i mem _; cases mem
  exact applied_walk ea args bound entry reach (.refl _) start i.fn i.args (.self _)

end Calls

/-! ## Provenance of nominal applications -/

private theorem named_part (h : typePart a = some (.named id ts cs)) :
    ∃ xs, a = .nominal id xs ∧ typeParts xs = ts ∧ constants xs = cs := by
  cases a <;> simp [typePart] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl, rfl⟩

/-- Every nominal under a projected type is itself the projection of a
subterm. Descend only through the arguments that contributed types. -/
private theorem nominal_part (ht : typePart a = some t) (mem : Ty.named id ts cs ∈ t.withArgs) :
    ∃ xs, Subterm a (.nominal id xs) ∧ typeParts xs = ts ∧ constants xs = cs := by
  induction t using tyInduction generalizing a with
  | int | float | unit | param => simp [Ty.withArgs] at mem
  | run => cases a <;> simp [typePart] at ht
  | named d us ds ih =>
    obtain ⟨xs, rfl, rfl, rfl⟩ := named_part ht
    rw [Ty.withArgs, withArgsList_eq] at mem
    rcases List.mem_cons.mp mem with self | below
    · cases self
      exact ⟨xs, .self _, rfl, rfl⟩
    · obtain ⟨u, hu, inside⟩ := List.mem_flatMap.mp below
      obtain ⟨y, hy, ey⟩ := PartTypes.mem_typeParts hu
      obtain ⟨ys, part, args⟩ := ih u hu ey inside
      exact ⟨ys, .nominal _ _ y _ hy part, args⟩

private theorem root_iff : x ∈ rootNominals t ↔
    x ∈ t.withArgs ∧ ∃ m n us ds, x = .named (.program m n) us ds := by
  rw [rootNominals, List.mem_filter]
  cases x with
  | named d => cases d <;> simp
  | _ => simp

/-- The fifth clause of ViewOf for one result type. Its supplier may be
a different instance in the same entry's execution closure. -/
def Traced (pr : Params) (l3 : L3Params) (p : Modules.Program) (r : DeclRef) (t : Ty) : Prop :=
  ∀ x ∈ rootNominals t, ∃ key, Needed pr l3 p r key ∧ typePart key = some x

theorem traced_part (reach : Reachable pr l3 p r i)
    (source : ∀ d, Demands pr l3 p a d → d.request = s → Requested pr l3 p i d)
    (part : Subterm a b) (proj : typePart b = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t := by
  intro x hx
  obtain ⟨mem, m, n, us, ds, rfl⟩ := root_iff.mp hx
  obtain ⟨xs, sub, tys, vals⟩ := nominal_part proj mem
  obtain ⟨_, found, _⟩ := ok.2.2 _ _ _ mem
  obtain ⟨f, decl, hd, name⟩ := PartTypes.nominal_of_find found
  let d : NominalDemand := ⟨NameScope.of pr l3 p m f decl, xs, s⟩
  have key : d.term = .nominal (.program m n) xs := by
    change Argument.nominal (.program m decl.name) xs = _
    rw [name]
  have demand : Demands pr l3 p a d := by
    refine ⟨hd, rfl, ?_⟩
    rw [key]
    exact GeneratedProof.trans part sub
  refine ⟨_, ⟨i, d, reach, source d demand rfl, key⟩, ?_⟩
  rw [typePart, tys, vals]

theorem traced_actuals {sc : NameScope} (reach : Reachable pr l3 p r i)
    (boundary : boundaryScope pr l3 p i.fn = some sc)
    (args : ∀ u ∈ typeParts i.args, Applied (Inventory.ofProgram pr l3 p) u)
    (mem : t ∈ typeParts i.args) : Traced pr l3 p r t := by
  obtain ⟨y, hy, ty⟩ := PartTypes.mem_typeParts mem
  exact traced_part (s := sc.d.site) (a := .function i.fn i.args)
    reach (fun d hd hs => .argument sc d boundary hd hs)
    (.function _ _ y _ hy (.self _)) ty (args t mem)

theorem traced_written {sc : NameScope} (reach : Reachable pr l3 p r i)
    (body : Defined pr l3 p i.fn sc) (use : Use sc s a) (sub : substitute i.args a = some b)
    {y : Argument} (part : Subterm b y) (proj : typePart y = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t :=
  traced_part (s := s) reach (fun d hd hs => .written sc s a b d body use sub hd hs) part proj ok

theorem traced_inferred (reach : Reachable pr l3 p r i) (src : Inferred pr l3 p i s a)
    (proj : typePart a = some t) (ok : Applied (Inventory.ofProgram pr l3 p) t) :
    Traced pr l3 p r t :=
  traced_part (s := s) reach (fun d hd hs => .inferred s a d src hd hs) (.self _) proj ok

theorem traced_field {parent : NominalDemand} (reach : Reachable pr l3 p r i)
    (req : Requested pr l3 p i parent) (use : Use parent.scope s a)
    (sub : substitute parent.args a = some b) (proj : typePart b = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t :=
  traced_part (s := parent.request) reach
    (fun d hd hs => .nested parent s a b d req use sub hd hs) (.self _) proj ok

/-- A fixed wrapper contributes exactly its children's program heads.
This also covers a wrapper introduced by an operation result. -/
theorem traced_named (fixed : ∀ m n, id ≠ .program m n)
    (args : ∀ u ∈ ts, Traced pr l3 p r u) : Traced pr l3 p r (.named id ts cs) := by
  intro y hy
  obtain ⟨mem, m, n, us, ds, rfl⟩ := root_iff.mp hy
  rw [Ty.withArgs, withArgsList_eq] at mem
  rcases List.mem_cons.mp mem with head | child
  · exact (fixed m n (Ty.named.inj head).1.symm).elim
  · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp child
    exact args u hu _ (root_iff.mpr ⟨hx, m, n, us, ds, rfl⟩)

private theorem traced_run {paged : Bool} (h : Traced pr l3 p r t) :
    Traced pr l3 p r (.run paged t) := by
  simpa only [Traced, rootNominals, Ty.withArgs, List.filter_cons, Bool.false_eq_true,
    ↓reduceIte] using h

/-- A template with no program head can acquire one only from an actual.
In particular substitution may insert an entire nested application. -/
theorem traced_subst {σ : List Ty} {ρ : List CArg}
    (fixed : ∀ m n us ds, Ty.named (.program m n) us ds ∉ t.withArgs)
    (args : ∀ u ∈ σ, Traced pr l3 p r u) : Traced pr l3 p r (t.subst σ ρ) := by
  induction t using tyInduction with
  | int | float | unit => simp [Traced, rootNominals, Ty.subst, Ty.withArgs]
  | param k =>
    rw [Ty.subst]
    by_cases h : k < σ.length
    · exact args _ (getD_mem h (.param k))
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Traced, rootNominals, Ty.withArgs]
  | run b u ih =>
    rw [Ty.subst]
    apply traced_run
    apply ih
    intro m n us ds hx
    apply fixed m n us ds
    rw [Ty.withArgs]
    exact List.mem_cons_of_mem _ hx
  | named d us ds ih =>
    rw [Ty.subst, substList_eq_map]
    apply traced_named
    · rintro m n rfl
      apply fixed m n us ds
      rw [Ty.withArgs]
      exact List.mem_cons_self
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      apply ih u hu
      intro m n vs es hx
      apply fixed m n vs es
      rw [Ty.withArgs, withArgsList_eq]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hx⟩)

theorem traced_template {σ : List Ty} {ρ : List CArg}
    (scope : Scoped σ.length ρ.length t)
    (fixed : ∀ m n us ds, Ty.named (.program m n) us ds ∉ t.withArgs)
    (args : ∀ u ∈ σ, Traced pr l3 p r (AtInstance i u)) :
    Traced pr l3 p r (AtInstance i (t.subst σ ρ)) := by
  rw [AtInstance, subst_comp _ _ scope]
  apply traced_subst fixed
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact args v hv

end Kernel.L3.ViewProof
