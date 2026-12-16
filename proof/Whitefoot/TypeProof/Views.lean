import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.PartsWalk
import Whitefoot.TypeProof.Instances
import Whitefoot.TypeProof.Typing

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

/-- Once the definition is selected, deduplication does not affect
either direction of membership, even when substitution identifies types. -/
theorem filled_types (program : ProgramInventory (Inventory.ofProgram pr l3 p))
    (source : SourceFormat p) (found : Modules.definitionOf p i.fn = some (m, f, d))
    (types : ScopeTypes (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p))
    (kinds : i.args.map Argument.kind = header (NameScope.of pr l3 p m f d))
    (ref : TyRef) :
    ref ∈ (typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d).1.types.map
        (substTy (encoding.pack i).tys) ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0 := by
  have info : d ∈ (p.view f).decls ∧ d.kind = .func := by
    cases fn : i.fn with
    | prel => rw [fn, Modules.definitionOf] at found; contradiction
    | decl =>
      rw [fn] at found
      have hd := definitionRecord found
      exact ⟨hd.2.2.1, hd.2.2.2.2.1⟩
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
