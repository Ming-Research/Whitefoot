module

import all Init.ShareCommon
public import Whitefoot.TypeProof.ApplicationPositions
public import Whitefoot.TypeProof.ArgumentColumns
public import Whitefoot.TypeProof.Arguments
public import Whitefoot.TypeProof.ModuleFields
public import Whitefoot.TypeProof.ModuleReports
public import Whitefoot.TypeProof.PartsWalk
public import Whitefoot.TypeProof.Instances
public import Whitefoot.TypeProof.RootCycles
public import Whitefoot.TypeProof.Typing
public import Whitefoot.TypeProof.ViewHeaders
public import Whitefoot.TypeProof.ViewResolution
public import Whitefoot.TypeProof.ViewSlots
public import Whitefoot.TypeProof.ViewValues
public import Whitefoot.TypeProof.WrittenUses

/-! # The calls and value types of a reachable instance

A type projection forgets function arguments. Recover the whole nominal
application from the supplying argument before forming its demand.
-/

@[expose] public section


namespace Kernel.L3.ViewProof
open Modules (Params DeclRef Site TyRef substTok substTy foldOperands)

variable {pr : Params} {l3 : L3Params} {p : Modules.Program} {r : DeclRef} {i : Instance}
  {s : Site} {a b : Argument} {t x : Ty} {id : DeclId} {ts : List Ty} {cs : List CArg}
  {fs : List FnTy}

/-! ## Prefix substitution

The tail can be any suffix. In particular, the next token after an operand
may already be a literal belonging to a different argument. -/

variable {inv : Inventory}

theorem const_prefix (i : Instance) {c : CArg} (scope : ConstScoped (constants i.args).length c)
    (tail : TyRef) :
    (c.toTyRef (typeParts i.args).length).foldr (substTok (encoding.pack i)) tail =
      (c.subst (constants i.args)).toTyRef 0 ++ tail := by
  induction c generalizing tail with
  | lit | named => rfl
  | param k =>
    change k < (constants i.args).length at scope
    change ((keyTys i.args)[(typeParts i.args).length + k]?).getD _ ++ tail = _
    rw [keyTys, List.getElem?_append_right (by simp), CArg.subst]
    simp [List.getD_eq_getElem?_getD, scope]
  | op o a b ha hb =>
    rw [ConstScoped] at scope
    simp only [CArg.toTyRef, List.foldr_append, List.foldr_cons, ha scope.1, hb scope.2, substTok]
    rw [CArg.subst]
    cases CArg.subst (constants i.args) a <;> cases CArg.subst (constants i.args) b <;>
      simp only [CArg.toTyRef, List.cons_append, List.nil_append, List.append_assoc,
        foldOperands, Option.getD_none]
    all_goals
      split <;> simp_all only [Option.map_some, Option.map_none, Option.getD_some,
        Option.getD_none, CArg.toTyRef, List.cons_append, List.nil_append]

private theorem consts_prefix (i : Instance)
    (scope : ∀ c ∈ cs, ConstScoped (constants i.args).length c) (tail : TyRef) :
    (cs.flatMap (CArg.toTyRef (typeParts i.args).length)).foldr (substTok (encoding.pack i)) tail =
      (cs.map (CArg.subst (constants i.args))).flatMap (CArg.toTyRef 0) ++ tail := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.foldr_append, const_prefix i (scope c List.mem_cons_self),
      ih (fun x hx => scope x (List.mem_cons_of_mem _ hx)), List.map_cons,
      List.flatMap_cons, List.append_assoc]

/-- The key's function actual at a position writes the tokens of the function
argument the type substitution takes from that position. -/
private theorem actual_function (xs : List Argument) (closed : closedArgs xs = true) (k : Nat) :
    (encodeFns xs)[k]?.map Modules.Inst.toTyRef = (fnParts xs)[k]?.map (FnTy.toTyRef 0) := by
  induction xs generalizing k with
  | nil => simp [encodeFns, fnParts]
  | cons a xs ih =>
    rw [closedArgs, Bool.and_eq_true] at closed
    cases a with
    | fnParam => cases closed.1
    | function r ys =>
      cases k with
      | zero => simpa [encodeFns, fnParts, fnPart] using key_tokens r ys closed.1
      | succ k => simpa [encodeFns, fnParts, fnPart] using ih closed.2 k
    | _ => simpa [encodeFns, fnParts, fnPart] using ih closed.2 k

/-- What the fold makes of a type's tokens before any tail, and the same for
a function argument. -/
def Reads (i : Instance) (source target : TyRef) : Prop :=
  ∀ tail : TyRef, source.foldr (substTok (encoding.pack i)) tail = target ++ tail

private theorem types_prefix (i : Instance) (us : List Ty)
    (each : ∀ u ∈ us, Reads i (u.toTyRef (typeParts i.args).length) ((AtInstance i u).toTyRef 0)) :
    Reads i (Ty.toTyRefList (typeParts i.args).length us)
      (Ty.toTyRefList 0 (us.map (AtInstance i))) := by
  intro tail
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [Ty.toTyRefList, List.foldr_append, each u List.mem_cons_self,
      ih (fun v hv => each v (List.mem_cons_of_mem _ hv)),
      List.map_cons, Ty.toTyRefList, List.append_assoc]

def FnAtInstance (i : Instance) (g : FnTy) : FnTy :=
  g.subst (typeParts i.args) (constants i.args) (fnParts i.args)

private theorem fns_prefix (i : Instance) (gs : List FnTy)
    (each : ∀ g ∈ gs, Reads i (g.toTyRef (typeParts i.args).length) ((FnAtInstance i g).toTyRef 0)) :
    Reads i (FnTy.toTyRefList (typeParts i.args).length gs)
      (FnTy.toTyRefList 0 (gs.map (FnAtInstance i))) := by
  intro tail
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [FnTy.toTyRefList, List.foldr_append, each g List.mem_cons_self,
      ih (fun v hv => each v (List.mem_cons_of_mem _ hv)),
      List.map_cons, FnTy.toTyRefList, List.append_assoc]

private theorem prefixes (closed : closedArgs i.args = true) :
    (∀ t : Ty, Scoped (typeParts i.args).length (constants i.args).length t →
      Reads i (t.toTyRef (typeParts i.args).length) ((AtInstance i t).toTyRef 0)) ∧
    ∀ g : FnTy, ScopedFn (typeParts i.args).length (constants i.args).length g →
      Reads i (g.toTyRef (typeParts i.args).length) ((FnAtInstance i g).toTyRef 0) := by
  have keepHead (h : String) (n : Nat) (rest : TyRef) :
      substTok (encoding.pack i) (.head h n) rest = .head h n :: rest := rfl
  have keepFn (r : DeclRef) (n k : Nat) (rest : TyRef) :
      substTok (encoding.pack i) (.fn r n k) rest = .fn r n k :: rest := rfl
  apply tyFnInduction
  case int | float | unit => intros; intro tail; rfl
  case param =>
    intro k scope tail
    have hk := scope.1 k (by simp [Ty.paramsIn])
    change ((keyTys i.args)[k]?).getD _ ++ tail = _
    rw [keyTys, List.getElem?_append_left (by simpa using hk), AtInstance, Ty.subst]
    simp [List.getD_eq_getElem?_getD, hk]
  case fnParam =>
    intro k _ tail
    change (((encodeFns i.args)[k]?.map Modules.Inst.toTyRef).getD _) ++ tail = _
    rw [actual_function i.args closed k, FnAtInstance, FnTy.subst, List.getD_eq_getElem?_getD]
    cases (fnParts i.args)[k]? <;> rfl
  case run =>
    intro b u ih scope tail
    have inner := ih (scoped_run.mp scope) tail
    rw [AtInstance] at inner ⊢
    rw [Ty.toTyRef, Ty.subst, Ty.toTyRef, List.foldr_cons, inner, keepHead, List.cons_append]
  case named =>
    intro d us ds gs ihu ihg scope tail
    obtain ⟨types, consts, fns⟩ := scoped_named.mp scope
    have first := types_prefix i us fun u hu => ihu u hu (types u hu)
    have last := fns_prefix i gs fun g hg => ihg g hg (fns g hg)
    have eq : AtInstance i (.named d us ds gs) = .named d (us.map (AtInstance i))
        (ds.map (CArg.subst (constants i.args))) (gs.map (FnAtInstance i)) := by
      rw [AtInstance, Ty.subst, substList_eq_map, fnSubstList_eq_map] <;> rfl
    rw [eq, Ty.toTyRef, Ty.toTyRef, List.foldr_cons, List.foldr_append, List.foldr_append,
      last tail, consts_prefix i consts, first, keepHead]
    simp only [List.length_map, List.cons_append, List.append_assoc]
  case fn =>
    intro r us ds gs ihu ihg scope tail
    obtain ⟨types, consts, fns⟩ := scoped_fn.mp scope
    have first := types_prefix i us fun u hu => ihu u hu (types u hu)
    have last := fns_prefix i gs fun g hg => ihg g hg (fns g hg)
    have eq : FnAtInstance i (.fn r us ds gs) = .fn r (us.map (AtInstance i))
        (ds.map (CArg.subst (constants i.args))) (gs.map (FnAtInstance i)) := by
      rw [FnAtInstance, FnTy.subst, substList_eq_map, fnSubstList_eq_map] <;> rfl
    rw [eq, FnTy.toTyRef, FnTy.toTyRef, List.foldr_cons, List.foldr_append, List.foldr_append,
      last tail, consts_prefix i consts, first, keepFn]
    simp only [List.length_map, List.cons_append, List.append_assoc]

/-- Substituting the key into a type's tokens gives the tokens of the type
at the instance, its function arguments and folded const arguments included. -/
theorem subst_type (closed : closedArgs i.args = true)
    (scope : Scoped (typeParts i.args).length (constants i.args).length t) :
    substTy (encoding.pack i) (t.toTyRef (typeParts i.args).length) =
      (AtInstance i t).toTyRef 0 :=
  ((prefixes closed).1 t scope []).trans (List.append_nil _)

/-! ## The value records of a definition -/

variable {m : Modules.ModId} {f : Modules.FileId} {d : Modules.DeclView}

section Projection
open Modules (FileId ModId DeclView RecordView definitionOf)

def filled (pr : Params) (l3 : L3Params) (p : Modules.Program) (f : FileId) :=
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

private theorem map_decls (r : RecordView) (g : DeclView → DeclView) :
    (r.mapDecls g).decls = r.decls.map g := by
  simp only [RecordView.decls, RecordView.mapDecls, Modules.itemDecls, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext it
  cases it <;> rfl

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
  · exact map_decls _ _

/-- A reader of a record holds its own typing of each declaration, and every
other module holds none. -/
private theorem filled_or (pr : Params) (l3 : L3Params) (m : ModId) (d : DeclView) :
    (filled pr l3 p f d).typingIn m = typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d ∨
      (filled pr l3 p f d).typingIn m = {} := by
  let result := fun n => typedDecl pr l3 (Inventory.ofProgram pr l3 p) p n f d
  have lookup (ms : List ModId) : (ms.map fun n => (n, result n)).lookup m = some (result m) ∨
      (ms.map fun n => (n, result n)).lookup m = none := by
    induction ms with
    | nil => exact .inr rfl
    | cons n ms ih =>
      by_cases eq : m = n
      · subst n
        exact .inl (by simp)
      · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
        exact ih
  rcases lookup (p.readers f) with h | h
  · exact .inl (congrArg (fun x : Option Modules.DeclTyping => x.getD {}) h)
  · exact .inr (congrArg (fun x : Option Modules.DeclTyping => x.getD {}) h)

/-- The template of a call names no path but the callee its source writes. -/
private theorem template_path {sc : NameScope} {nt k : Nat} {c : Modules.CallW} {ce : Modules.Callee}
    (h : calleeView sc nt k c = some ce) : ∀ q ∈ ce.paths, q = c.callee := by
  have direct : functionView sc nt k c = some ce → ∀ q ∈ ce.paths, q = c.callee := by
    intro h q hq
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact List.mem_singleton.mp hq
  have formal (o : Option Nat) : o.map Modules.Callee.formal = some ce → ∀ q ∈ ce.paths, q = c.callee := by
    intro h q hq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hq
  have operation (op : Modules.OpKind) (ty : TyRef) :
      some (Modules.Callee.op op ty) = some ce → ∀ q ∈ ce.paths, q = c.callee := by
    intro h q hq
    cases h
    cases hq
  have absent : none = some ce → ∀ q ∈ ce.paths, q = c.callee := fun h => nomatch h
  unfold calleeView at h
  repeat' split at h
  all_goals first
    | exact direct h
    | exact formal _ h
    | exact operation _ _ h
    | exact absent h

/-- Typing supplies no path that its source does not write. -/
theorem typed_references (pr : Params) (l3 : L3Params) (p : Modules.Program) (f : FileId) (m : ModId) :
    ((p.typed pr l3).view f).references m ⊆ (p.view f).references m := by
  intro a ha
  rw [typed_view] at ha
  dsimp only [typedRecord] at ha
  split at ha
  · exact ha
  · rw [RecordView.references, map_decls] at ha
    rcases List.mem_append.mp ha with use | item
    · exact List.mem_append_left _ use
    · obtain ⟨_, hd, path⟩ := List.mem_flatMap.mp item
      obtain ⟨d, mem, rfl⟩ := List.mem_map.mp hd
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, mem, ?_⟩)
      rcases List.mem_append.mp path with call | own
      · change a ∈ ((filled pr l3 p f d).typingIn m).calls.flatMap (fun c => c.callee.paths) at call
        rcases filled_or (p := p) (f := f) pr l3 m d with eq | eq
        · rw [eq] at call
          by_cases kind : d.kind = .func
          · obtain ⟨_, hv, hq⟩ := List.mem_flatMap.mp call
            simp only [typingFillsView pr l3 (Inventory.ofProgram pr l3 p) p m f d kind,
              List.mem_filterMap] at hv
            obtain ⟨⟨k, c⟩, written, view⟩ := hv
            obtain ⟨ce, h, rfl⟩ := Option.map_eq_some_iff.mp view
            rw [template_path h a hq]
            exact List.mem_append_right _ (Selection.written_callee written)
          · exact absurd call (by simp [typedDecl, kind])
        · rw [eq] at call
          exact absurd (show a ∈ ([] : List Modules.Path) from call) List.not_mem_nil
      · exact List.mem_append_right _ own

/-- The typed program's unit has the source's modules and no other. -/
theorem typed_unit {u : Modules.BoundUnit} (bound : Modules.boundUnit (p.typed pr l3) = .ok u)
    (source : SourceFormat p) : u.modules ⊆ p.unitModules := by
  have round := roundTrip pr l3 p source
  obtain ⟨v, formed⟩ := typedUnitOk bound
  have back := ReportModules.selected_back (v := v) bound (by rw [round]; exact formed) fun f => by
    rw [round]
    exact typed_references pr l3 p f _
  rw [Modules.Program.unitModules, formed]
  exact back

/-- A declaration of a typed record is one of the source's, with its typing
added. -/
theorem typed_source (hm : m ∈ p.unitModules) (hf : f ∈ p.recordsOf m)
    (hd : d ∈ ((p.typed pr l3).view f).decls) : ∃ w ∈ (p.view f).decls,
      w.name = d.name ∧ w.kind = d.kind ∧ w.body = d.body ∧ w.header = d.header := by
  rw [typed_decls pr l3 hm hf] at hd
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  exact ⟨w, hw, rfl, rfl, rfl, rfl⟩

/-- A call of a typed declaration is one its source writes, in a module of
the source's unit. A record that only the typed program's unit selects
holds no typed call. -/
theorem typed_call (source : SourceFormat p) {c : Modules.CallView} (hf : f ∈ p.recordsOf m)
    (hd : d ∈ ((p.typed pr l3).view f).decls) (hc : c ∈ (d.typingIn m).calls) :
    m ∈ p.unitModules ∧ ∃ w ∈ (p.view f).decls, w.kind = .func ∧
      ∃ k call, (k, call) ∈ w.writtenCalls ∧
        calleeView (NameScope.of pr l3 p m f w) (typeBinders w.header.generics).length k call =
          some c.callee := by
  by_cases hm : m ∈ p.unitModules
  · refine ⟨hm, ?_⟩
    rw [typed_decls pr l3 hm hf] at hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    rw [filled_in pr l3 w hm hf] at hc
    by_cases kind : w.kind = .func
    · simp only [typingFillsView pr l3 (Inventory.ofProgram pr l3 p) p m f w kind,
        List.mem_filterMap] at hc
      obtain ⟨⟨k, call⟩, mem, view⟩ := hc
      obtain ⟨ce, h, rfl⟩ := Option.map_eq_some_iff.mp view
      exact ⟨w, hw, kind, k, call, mem, h⟩
    · exact absurd hc (by simp [typedDecl, kind])
  · exfalso
    have blank : d.typing.lookup m = none := by
      rw [typed_view] at hd
      dsimp only [typedRecord] at hd
      split at hd
      · have same : (p.view f).untyped = p.view f := by
          rw [← ReportModules.view, source.untyped_eq]
        rw [← same, ReportModules.decls] at hd
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
        rfl
      · rw [map_decls] at hd
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
        let result := fun n => typedDecl pr l3 (Inventory.ofProgram pr l3 p) p n f w
        have absent (ms : List ModId) (no : m ∉ ms) :
            (ms.map fun n => (n, result n)).lookup m = none := by
          induction ms with
          | nil => rfl
          | cons n ms ih =>
            have ne : (m == n) = false :=
              beq_eq_false_iff_ne.mpr fun eq => no (by rw [eq]; exact List.mem_cons_self)
            rw [List.map_cons, List.lookup_cons, ne]
            exact ih (fun h => no (List.mem_cons_of_mem _ h))
        exact absent (p.readers f) (fun h => hm (List.mem_filter.mp h).1)
    rw [DeclView.typingIn, blank] at hc
    exact absurd (show c ∈ ([] : List Modules.CallView) from hc) List.not_mem_nil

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
  rw [← ReportModules.resolveFn pr (p.typed pr l3), roundTrip pr l3 p source]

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
theorem recorded_step (source : SourceFormat p) (covered : Covered pr l3 p i)
    (step : Modules.CallStep) :
    step ∈ Modules.callsOf pr (p.typed pr l3) (encoding.pack i) ↔
      ∃ sc, Defined pr l3 p i.fn sc ∧ ∃ k c, (k, c) ∈ sc.d.writtenCalls ∧
        ∃ ce, calleeView sc (typeBinders sc.d.header.generics).length k c = some ce ∧
          Modules.stepOf pr p sc.m sc.f (encoding.pack i) ⟨ce, c.site⟩ = some step := by
  have selected := covered.head.selected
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
  obtain ⟨nt, nc⟩ := argument_counts i.args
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

theorem definition_info (found : Modules.definitionOf p r = some (m, f, d)) :
    d ∈ (p.view f).decls ∧ d.kind = .func := by
  cases r with
  | prel => contradiction
  | decl =>
    have hd := definitionRecord found
    exact ⟨hd.2.2.1, hd.2.2.2.2.1⟩

/-- Once the definition is selected, deduplication does not affect
either direction of membership, even when substitution identifies types. -/
theorem filled_types (closed : closedArgs i.args = true) (source : SourceFormat p)
    (found : Modules.definitionOf p i.fn = some (m, f, d))
    (types : let sc := NameScope.of pr l3 p m f d
      let inv := Inventory.ofProgram pr l3 p
      ∀ w, ValueType (typeDecl sc inv).2 w → Scope.domain sc inv w)
    (kinds : i.args.map Argument.kind = header (NameScope.of pr l3 p m f d))
    (ref : TyRef) :
    ref ∈ (typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d).types.map
        (substTy (encoding.pack i)) ↔
      ∃ t, TypeRoot pr l3 p i t ∧ ref = t.toTyRef 0 := by
  have info := definition_info found
  obtain ⟨offset, nt, nc⟩ := binder_counts source info.1 info.2 kinds
  let sc := NameScope.of pr l3 p m f d
  let cx := (typeDecl sc (Inventory.ofProgram pr l3 p)).2
  have subst (w : Ty) (val : ValueType cx w) :
      substTy (encoding.pack i) (w.toTyRef (typeBinders d.header.generics).length) =
        (AtInstance i w).toTyRef 0 := by
    have scope := (types w val).2
    rw [offset]
    apply subst_type closed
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
    (closed : closedArgs i.args = true) (source : SourceFormat p)
    (types : ∀ sc, Defined pr l3 p i.fn sc →
      let inv := Inventory.ofProgram pr l3 p
      ∀ w, ValueType (typeDecl sc inv).2 w → Scope.domain sc inv w)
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
    exact filled_types closed source found (types _ defn) (kinds _ defn) ref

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

mutual
theorem full_argument_in {dst : NameScope} (same : sc.pr = dst.pr ∧ sc.l3 = dst.l3 ∧ sc.p = dst.p)
    (ks : List Kind) (a : Argument) : fullArgument sc ks a = fullArgument dst ks a := by
  cases a with
  | nominal d ys =>
    have eq : nominalHeader sc d = nominalHeader dst d := by
      cases d <;> simp only [nominalHeader, constructionHeader, same.1, same.2.1, same.2.2]
    rw [fullArgument, fullArgument, full_list_in same ks ys]
    simp only [fitsNominal, eq]
  | function f ys =>
    rw [fullArgument, fullArgument, header_same same f, full_list_in same ks ys]
  | _ => rfl

theorem full_list_in {dst : NameScope} (same : sc.pr = dst.pr ∧ sc.l3 = dst.l3 ∧ sc.p = dst.p)
    (ks : List Kind) (xs : List Argument) : fullList sc ks xs = fullList dst ks xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [fullList, fullList, full_argument_in same ks y, full_list_in same ks ys]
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
theorem substitute_full (kinds : xs.map Argument.kind = ks)
    (args : fullList sc [] xs = true) (a : Argument) (h : fullArgument sc ks a = true) :
    ∃ b, substitute xs a = some b ∧ fullArgument sc [] b = true := by
  cases a with
  | typeParam j =>
    exact PartTypes.formal_actual (P := fun x => fullArgument sc [] x = true)
      argumentNumbering kinds (full_members.mp args) .ty j h
  | fnParam j =>
    exact PartTypes.formal_actual (P := fun x => fullArgument sc [] x = true)
      argumentNumbering kinds (full_members.mp args) .fn j h
  | constant c =>
    rw [fullArgument, const_scope] at h
    have scope : ConstScoped (constants xs).length c := by
      rw [(argument_counts xs).2, kinds]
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
    obtain ⟨zs, eq, same, all⟩ := substitute_list_full kinds args ys h.2
    refine ⟨.nominal d zs, by simp [substitute, eq], ?_⟩
    rw [fullArgument, Bool.and_eq_true]
    exact ⟨by simpa only [fitsNominal, same] using h.1, all⟩
  | function r ys =>
    rw [fullArgument, Bool.and_eq_true] at h
    obtain ⟨zs, eq, same, all⟩ := substitute_list_full kinds args ys h.2
    refine ⟨.function r zs, by simp [substitute, eq], ?_⟩
    rw [fullArgument, Bool.and_eq_true, same]
    exact ⟨h.1, all⟩
  | int | float | unit => exact ⟨_, rfl, rfl⟩

theorem substitute_list_full (kinds : xs.map Argument.kind = ks)
    (args : fullList sc [] xs = true) (ys : List Argument) (h : fullList sc ks ys = true) :
    ∃ zs, substituteList xs ys = some zs ∧ zs.map Argument.kind = ys.map Argument.kind ∧
      fullList sc [] zs = true := by
  cases ys with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons a ys =>
    rw [fullList, Bool.and_eq_true] at h
    obtain ⟨b, hb, fb⟩ := substitute_full kinds args a h.1
    obtain ⟨zs, hz, same, fz⟩ := substitute_list_full kinds args ys h.2
    exact ⟨b :: zs, by simp [substituteList, hb, hz],
      by simp only [List.map_cons, same, (argumentSubstitution xs a b hb).1],
      Bool.and_eq_true_iff.mpr ⟨fb, fz⟩⟩
end

end Arguments

/-! ## Function arguments of an instance

Relate the ordered argument trees directly. Every formal has a slot.
The same child key is computed on a fresh traversal and on a memo hit.
-/

section Functions
open Modules (Inst FnArg ActualMemo fnActual fnActualsWith fnActuals)

inductive Slots (caller : Inst) : List FnArg → List Inst → Prop where
  | nil : Slots caller [] []
  | formal {k : Nat} {j xs ys} : caller.fns[k]? = some j → Slots caller xs ys →
      Slots caller (.formal k :: xs) (j :: ys)
  | ref {r tys fs js xs ys} : Slots caller fs js → Slots caller xs ys →
      Slots caller (.ref r tys fs :: xs) (⟨r, tys.map (substTy caller), js⟩ :: ys)

variable {caller : Inst} {fs : List FnArg} {js : List Inst}

theorem Slots.unique (h : Slots caller fs js) {other : List Inst}
    (k : Slots caller fs other) : js = other := by
  induction h generalizing other with
  | nil => cases k; rfl
  | formal found _ ih =>
    cases k with
    | formal get rest => rw [Option.some.inj (found.symm.trans get), ih rest]
  | ref _ _ children tail =>
    cases k with
    | ref first rest => rw [children first, tail rest]

def CorrectMemo (caller : Inst) (memo : ActualMemo) : Prop :=
  ∀ a j, memo.lookup a = some j → Slots caller [a] [j]

theorem CorrectMemo.add {memo : ActualMemo} (ok : CorrectMemo caller memo)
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

def Computes {α : Type} (caller : Inst) (op : StateM ActualMemo α) (result : α) : Prop :=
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

theorem Slots.compute (h : Slots caller fs js) :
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

theorem Slots.actuals (h : Slots caller fs js) : fnActuals caller fs = js := by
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

abbrev RefMemo := List (EntryId × FnArg)

def Indexed (index : EntryId → Option FnArg) (memo : RefMemo) : Prop :=
  ∀ k arg, memo.lookup k = some arg → index k = some arg

variable {nt : Nat} {index : EntryId → Option FnArg} {ws : List XArg}

theorem Indexed.push {memo : RefMemo} (ok : Indexed index memo)
    {key : EntryId} {arg : FnArg} (atKey : index key = some arg) :
    Indexed index ((key, arg) :: memo) := by
  intro k ref hit
  by_cases eq : k = key
  · subst k
    simp at hit
    exact atKey.trans (congrArg some hit)
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at hit
    exact ok k ref hit

theorem Refers.compute (h : Refers nt index ws fs) :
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

private theorem constant_substitution (h : substitute xs a = some b) :
    constants [b] = (constants [a]).map (CArg.subst (constants xs)) := by
  have kind := (argumentSubstitution xs a b h).1
  cases a with
  | constant c =>
    rw [substitute] at h
    cases h
    rfl
  | _ => cases b <;> first | rfl | cases kind

private theorem parts_substitution (h : substituteList xs ys = some zs) :
    typeParts zs = (typeParts ys).map (Ty.subst (typeParts xs) (constants xs) (fnParts xs)) ∧
    constants zs = (constants ys).map (CArg.subst (constants xs)) := by
  induction ys generalizing zs with
  | nil => rw [substituteList] at h; cases h; exact ⟨rfl, rfl⟩
  | cons a ys ih =>
    obtain ⟨b, bs, hb, hs, rfl⟩ := split_substitution h
    obtain ⟨types, values⟩ := ih hs
    constructor
    · rw [typeParts, typeParts, (argumentSubstitution xs a b hb).2, types, List.map_append]
      cases typePart a <;> rfl
    · have cons (x : Argument) (l : List Argument) :
          constants (x :: l) = constants [x] ++ constants l := by cases x <;> rfl
      rw [cons b bs, cons a ys, values, constant_substitution hb, List.map_append]

/-- The same application check covers the arguments of nested callbacks. -/
def CheckedParts (inv : Inventory) (i : Instance) (xs : List Argument) : Prop :=
  ∀ y ∈ xs, ∀ z, Subterm y z → ∀ t, typePart z = some t →
    Applied inv t ∧ Scoped (typeParts i.args).length (constants i.args).length t

theorem argumentRefs_subst (closed : closedArgs i.args = true)
    (checked : CheckedParts inv i xs) (full : fullList sc ks xs = true)
    (count : ks.count .const = (constants i.args).length)
    (sub : substituteList i.args xs = some ys) :
    (argumentRefs (typeParts i.args).length xs).map (substTy (encoding.pack i)) =
      keyTys ys := by
  obtain ⟨types, values⟩ := parts_substitution sub
  rw [argumentRefs, keyTys, types, values, List.map_append]
  congr 1
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro u hu
    obtain ⟨x, hx, ty⟩ := PartTypes.mem_typeParts hu
    exact subst_type closed (checked x hx x (.self _) u ty).2
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c hc
    have h := full_members.mp full _ (GeneratedProof.constant_mem hc)
    rw [fullArgument, const_scope, count] at h
    exact (const_prefix i h []).trans (List.append_nil _)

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

theorem skip_head (nt : Nat) (a : Argument) (h : a.kind ≠ .fn) (xs : List Argument) :
    functionRefs nt (a :: xs) = functionRefs nt xs ∧ encodeFns (a :: xs) = encodeFns xs := by
  cases a with
  | fnParam | function => exact (h rfl).elim
  | _ => rw [functionRefs, encodeFns] <;> simp

private theorem function_slots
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
    have rest := function_slots closed count xs bs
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
        rw [functionRefs, encodeFns, ← argumentRefs_subst closed nested args.2 count hv]
        exact .ref (function_slots closed count us vs nested args.2 hv) rest
      | _ => cases fn
    · have skip : b.kind ≠ .fn := fun eq => fn ((argumentSubstitution _ _ _ hb).1.symm.trans eq)
      rw [(skip_head (typeParts i.args).length _ fn xs).1, (skip_head 0 _ skip bs).2]
      exact rest

/-- Substituting the two projections in the call record gives exactly
the callee's key, including every nested function argument. -/
theorem call_key
    (closed : closedArgs i.args = true) (count : ks.count .const = (constants i.args).length)
    (checked : CheckedParts inv i xs) (full : fullList sc ks xs = true)
    (sub : substituteList i.args xs = some ys) (r : DeclRef) :
    Inst.mk r ((argumentRefs (typeParts i.args).length xs).map (substTy (encoding.pack i)))
      (fnActuals (encoding.pack i) (functionRefs (typeParts i.args).length xs)) =
      encoding.pack ⟨r, ys⟩ := by
  rw [argumentRefs_subst closed checked full count sub,
    (function_slots closed count xs ys checked full sub).actuals]
  rfl

end Functions

/-! ## From a written call to the next instance -/

section Calls
variable {sc : NameScope} {j : Instance} {xs ys : List Argument}
  {sel : Modules.Select} {u : Modules.BoundUnit}

/-- What the premises of the view theorem give about the unit: it is bound,
its records have the source shape, and its written arguments pass their
checks, which `applications` states of every declaration. -/
structure UnitFacts (pr : Params) (l3 : L3Params) (p : Modules.Program) (u : Modules.BoundUnit) :
    Prop where
  bound : Modules.boundUnit p = .ok u
  source : SourceFormat p
  arguments : ArgumentsPass pr l3 p
  applications : UnitApplications pr l3 p

/-- A scope of a declaration that a module of this program reads. -/
structure InProgram (pr : Params) (l3 : L3Params) (p : Modules.Program) (sc : NameScope) : Prop where
  record : ApplicationReports.InRecord sc
  params : sc.pr = pr
  tables : sc.l3 = l3
  program : sc.p = p

theorem scope_in (scope : ScopeOf pr l3 p r sc) : InProgram pr l3 p sc := by
  obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := scope
  exact ⟨ApplicationReports.inRecord hm hd, rfl, rfl, rfl⟩

theorem UnitFacts.kinds (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc) : KindChecks sc := by
  obtain ⟨v, rfl, rfl, rfl⟩ := v
  obtain ⟨home, decl⟩ := v.moduleDecl
  have check := facts.applications sc.m home sc.f sc.d decl
  rw [← v.original] at check
  exact check.kinds facts.arguments

theorem UnitFacts.bindings (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc)
    (s : Site) (a : Argument) : UseBindings sc s a := by
  obtain ⟨v, rfl, rfl, rfl⟩ := v
  obtain ⟨_, unit⟩ := v.selected
  have shape := facts.source.shape _ _ unit.decl
  simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
  exact facts.source.useBindings (fun g hg => SourceRecord.generic_ok shape.1 hg) s a

private theorem used_headers (v : InProgram pr l3 p sc) (use : Use sc s a) : FunctionHeaders sc a := by
  obtain ⟨_, unit⟩ := v.record.selected
  exact use_headers unit use

theorem checked_use (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc) (use : Use sc s a) :
    ∀ b, Subterm a b → ∀ t, typePart b = some t →
      ArgumentType (Inventory.ofProgram pr l3 p) (boundsOf sc sc.d) ((header sc).count .const) t := by
  have types := (facts.kinds v).uses.projectedType s a use (facts.bindings v s a)
  rwa [v.params, v.tables, v.program] at types

theorem checked_call (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc)
    (call : Call sc s a) : fullCall sc a = true :=
  (facts.kinds v).uses.call s a call (facts.bindings v s a) (used_headers v (.inl call))

/-- The expansion and binder counts used by the argument check suffice
for the entire function tree, including nested function actuals. -/
theorem checked_call_key (facts : UnitFacts pr l3 p u)
    (v : InProgram pr l3 p sc) (kinds : i.args.map Argument.kind = header sc)
    (closed : closedArgs i.args = true) (call : Call sc s (.function r xs))
    (sub : substituteList i.args xs = some ys) :
    Modules.Inst.mk r
      ((argumentRefs (typeParts i.args).length xs).map (Modules.substTy (encoding.pack i)))
      (Modules.fnActuals (encoding.pack i) (functionRefs (typeParts i.args).length xs)) =
      encoding.pack ⟨r, ys⟩ := by
  have all := checked_use facts v (s := s) (a := .function r xs) (.inl call)
  have full := checked_call facts v call
  rw [fullCall, Bool.and_eq_true] at full
  obtain ⟨nt, nc⟩ := argument_counts i.args
  rw [kinds, PartTypes.header_types] at nt
  rw [kinds] at nc
  refine call_key (inv := Inventory.ofProgram pr l3 p) closed nc.symm ?_ full.2 sub r
  intro y hy z hz t ht
  rw [nt, nc]
  exact all z (.function r xs y z hy hz) t ht

/-- Compare a written target to its template before specializing the
caller. The path of a direct call must resolve to that same declaration. -/
inductive Template (sc : NameScope) (nt : Nat) : Argument → Modules.Callee → Prop where
  | formal (k) : Template sc nt (.fnParam k) (.formal k)
  | direct {q r} (xs) (found : Modules.resolveFn sc.pr sc.p sc.m sc.f q = some r) :
      Template sc nt (.function r xs) (.func q (argumentRefs nt xs) (functionRefs nt xs))

def Tracks (sc : NameScope) (nt : Nat) (target : Argument → Prop)
    (view : Option Modules.Callee) : Prop :=
  (∀ a, target a → ∃ ce, view = some ce ∧ Template sc nt a ce) ∧
  ∀ ce, view = some ce → (∀ op ty, ce ≠ .op op ty) →
    ∃ a, target a ∧ Template sc nt a ce

/-- Each actual call has a template. Conversely, a template that is no
operation must come from a target at this very occurrence. -/
def Templates (sc : NameScope) (k : Nat) (c : Modules.CallW) : Prop :=
  let nt := (typeBinders sc.d.header.generics).length
  Tracks sc nt (TargetOf sc k c) (calleeView sc nt k c)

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
    Tracks sc nt
      (fun a => ∃ xs, Expands sc (some k) c.site c.targs xs ∧ a = .function r xs)
      (functionView sc nt k c) := by
  constructor
  · rintro _ ⟨xs, exp, rfl⟩
    exact ⟨_, read.1 xs exp, .direct xs path⟩
  · intro ce view _
    obtain ⟨xs, exp⟩ := read.2 ce view
    cases Option.some.inj (view.symm.trans (read.1 xs exp))
    exact ⟨_, ⟨xs, exp, rfl⟩, .direct xs path⟩

private theorem no_template : Tracks sc nt (fun _ => False) none :=
  ⟨fun _ h => h.elim, fun _ h => by cases h⟩

private theorem operation_template (op : Modules.OpKind) (ty : TyRef) :
    Tracks sc nt (fun _ => False) (some (.op op ty)) := by
  refine ⟨fun _ h => h.elim, ?_⟩
  rintro _ eq other
  cases eq
  exact (other _ _ rfl).elim

private theorem formal_template {name : String} (slot : SlotAt sc name) :
    Tracks sc nt (fun a => ∃ j : Nat, (fnBinders sc)[j]? = some name ∧ a = .fnParam j)
      (((fnBinders sc).findIdx? (· == name)).map Modules.Callee.formal) := by
  constructor
  · rintro _ ⟨j, get, rfl⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨j, (slot j).mp get, rfl⟩, .formal j⟩
  · intro ce view _
    obtain ⟨j, get, rfl⟩ := Option.map_eq_some_iff.mp view
    exact ⟨_, ⟨j, (slot j).mpr get, rfl⟩, .formal j⟩

private theorem member_template {iface : Modules.DeclView} {name : String}
    (member : MemberAt iface name)
    (slots : ∀ gi g, memberApp sc r c = .ok (gi, g) → ∀ (j : Nat) mem,
      iface.members[j]? = some mem → mem.name = name → SlotAt sc s!"#{gi}.{j} {mem.name}") :
    Tracks sc nt (fun a => ∃ gi g, memberApp sc r c = .ok (gi, g) ∧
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
  · intro ce view _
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
  change Tracks sc (typeBinders sc.d.header.generics).length
    (fun a => TargetOf sc k c a) (calleeView sc (typeBinders sc.d.header.generics).length k c)
  have same := calleeOf_eq (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) (some k) c
  change calleeOf sc (some k) c = _ at same
  simp only [TargetOf, ← same, calleeView]
  cases found : calleeOf sc (some k) c with
  | none => exact no_template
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

private theorem supplied_call
    (kinds : xs.map Argument.kind = header sc) (args : fullList sc [] xs = true)
    (full : fullCall sc a = true) (sub : substitute xs a = some b) :
    ∃ f ys, b = .function f ys ∧ Supplied sc f ys := by
  cases a with
  | fnParam k =>
    obtain ⟨f, ys, rfl, _⟩ := formal_slot xs (list_closed _ args) k sub
    obtain ⟨v, eq, ok⟩ := substitute_full kinds args (.fnParam k) full
    cases Option.some.inj (eq.symm.trans sub)
    rw [fullArgument, Bool.and_eq_true] at ok
    exact ⟨f, ys, rfl, supplied_of_header ok.2 (.inr (eq_of_beq ok.1))⟩
  | function f ys =>
    rw [fullCall, Bool.and_eq_true] at full
    obtain ⟨zs, eq, same, ok⟩ := substitute_list_full kinds args ys full.2
    rw [substitute, eq, Option.map_some] at sub
    cases sub
    refine ⟨f, zs, rfl, supplied_of_header ok (.inl ?_)⟩
    rw [same]
    exact eq_of_beq full.1
  | _ => cases full

theorem request_arguments (facts : UnitFacts pr l3 p u) (covered : Covered pr l3 p i)
    (step : Requests pr l3 p i j s)
    (complete : ∀ sc, Defined pr l3 p i.fn sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true) :
    ∃ sc, Defined pr l3 p i.fn sc ∧ Supplied sc j.fn j.args := by
  obtain ⟨sc, a, body, call, sub⟩ := step
  have scope := scope_in (covered.scope body)
  obtain ⟨kinds, ready⟩ := complete sc body
  obtain ⟨f, ys, eq, ok⟩ := supplied_call kinds ready (checked_call facts scope call) sub
  obtain ⟨rfl, rfl⟩ := Argument.function.inj eq
  exact ⟨sc, body, ok⟩

/-- A nominal under a function is always under one of its actuals.
This also handles a demand several callbacks below the outer target. -/
theorem supplied_nominal {d : NominalDemand} (args : fullList sc [] xs = true)
    (part : Subterm (.function r xs) d.term) : fullArgument sc [] d.term = true := by
  unfold NominalDemand.term at part ⊢
  cases part with
  | function _ _ x _ mem sub => exact full_subterm (full_members.mp args x mem) sub

private theorem checked_argument (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc)
    (use : ArgumentUse sc s a) : fullArgument sc (header sc) a = true :=
  (facts.kinds v).uses.argument s a use (facts.bindings v s a) (used_headers v (.inr use))

theorem supplied_signature (facts : UnitFacts pr l3 p u)
    (scope : ScopeOf pr l3 p r sc) (kinds : xs.map Argument.kind = header sc)
    (args : fullList sc [] xs = true) (use : SignatureItem sc a)
    (sub : substitute xs a = some b) : fullArgument sc [] b = true := by
  have full := checked_argument facts (scope_in scope) (signatureArgument use)
  obtain ⟨v, eq, ok⟩ := substitute_full kinds args a full
  cases Option.some.inj (eq.symm.trans sub)
  exact ok

/-- A constant's type is read in the declaring record. Its source shape
gives an empty parameter list and a nonempty type, so it is among the
checked written arguments even for a read from another module. -/
theorem supplied_constant (facts : UnitFacts pr l3 p u)
    (scope : ScopeOf pr l3 p r sc) {src : NameScope}
    (read : (s, src) ∈ constantSources sc) (item : ItemAt src none src.d.site src.d.constTy a) :
    InProgram pr l3 p src ∧ fullArgument src [] a = true := by
  obtain ⟨⟨selected, _⟩, rfl, rfl, rfl⟩ := scope_in scope
  obtain ⟨_, unit⟩ := selected
  obtain ⟨owner, hk, source⟩ := unit.constant_decl read
  have own : InProgram sc.pr sc.l3 sc.p src := by
    refine ⟨⟨⟨_, owner⟩, ?_⟩, (congrArg NameScope.pr source :),
      (congrArg NameScope.l3 source :), (congrArg NameScope.p source :)⟩
    rw [congrArg NameScope.pr source, congrArg NameScope.l3 source, congrArg NameScope.p source]
    exact source
  refine ⟨own, ?_⟩
  have decl : src.d ∈ (sc.p.view src.f).decls := by rw [← own.program]; exact owner.decl
  have kind : src.d.kind = .constDecl := by
    cases h : src.d.kind <;> rw [h] at hk <;> first | rfl | cases hk
  have shape := facts.source.shape _ _ decl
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
    simp only [expansionItems, nonInitializerItems, List.mem_append]
    repeat apply Or.inl
    simp only [Modules.DeclView.writtenTypes, List.mem_append]
    exact .inl (.inl (.inr (by simp [present])))
  rw [← head]
  exact checked_argument facts own use

theorem supplied_use (facts : UnitFacts pr l3 p u) (v : InProgram pr l3 p sc)
    (kinds : xs.map Argument.kind = header sc)
    (args : fullList sc [] xs = true) (use : Use sc s a)
    (sub : substitute xs a = some b) {d : NominalDemand} (part : Subterm b d.term) :
    fullArgument sc [] d.term = true := by
  rcases use with call | arg
  · obtain ⟨f, ys, rfl, ok⟩ := supplied_call kinds args (checked_call facts v call) sub
    exact supplied_nominal ok.1 part
  · obtain ⟨_, eq, ok⟩ := substitute_full kinds args a (checked_argument facts v arg)
    cases Option.some.inj (eq.symm.trans sub)
    exact full_subterm ok part

private theorem template_step (facts : UnitFacts pr l3 p u) (body : Defined pr l3 p i.fn sc)
    (scope : InProgram pr l3 p sc) (kinds : i.args.map Argument.kind = header sc)
    (args : fullList sc [] i.args = true) (call : Call sc s a) {ce : Modules.Callee}
    (tmpl : Template sc (typeBinders sc.d.header.generics).length a ce) :
    ∃ dst : Instance, substitute i.args a = some (.function dst.fn dst.args) ∧
      Modules.stepOf pr p sc.m sc.f (encoding.pack i) ⟨ce, s⟩ =
        some (.inst (encoding.pack dst) s) := by
  have closed := list_closed _ args
  have full := checked_call facts scope call
  cases tmpl with
  | formal k =>
    obtain ⟨b, sub, _⟩ := substitute_full kinds args (.fnParam k) full
    obtain ⟨g, zs, rfl, key⟩ := formal_slot _ closed k sub
    refine ⟨⟨g, zs⟩, sub, ?_⟩
    change Option.map (fun v => Modules.CallStep.inst v s) ((encodeFns i.args)[k]?) = _
    rw [key] <;> rfl
  | @direct q g xs found =>
    rw [fullCall, Bool.and_eq_true] at full
    obtain ⟨ys, sub, _, _⟩ := substitute_list_full kinds args xs full.2
    have key := checked_call_key facts scope kinds closed call sub
    refine ⟨⟨g, ys⟩, by simp [substitute, sub], ?_⟩
    obtain ⟨m, f, d, get, rfl⟩ := body
    have info := definition_info get
    have offset := (binder_counts facts.source info.1 info.2 kinds).1
    change Modules.resolveFn pr p m f q = some g at found
    simp only [Modules.stepOf, NameScope.of, found, Option.map_some, offset, key]

/-- Both directions retain the site, even if two calls have the same
instance key or one actual is shared by several formal slots. -/
theorem recorded_calls (facts : UnitFacts pr l3 p u) (covered : Covered pr l3 p i)
    (complete : ∀ sc, Defined pr l3 p i.fn sc →
      i.args.map Argument.kind = header sc ∧ fullList sc [] i.args = true)
    (templates : ∀ sc, Defined pr l3 p i.fn sc →
      ∀ k c, (k, c) ∈ sc.d.writtenCalls → Templates sc k c)
    (dst : Modules.Inst) (site : Site) :
    Modules.CallStep.inst dst site ∈ Modules.callsOf pr (p.typed pr l3) (encoding.pack i) ↔
      ∃ j, Requests pr l3 p i j site ∧ dst = encoding.pack j := by
  rw [recorded_step facts.source covered]
  constructor
  · rintro ⟨sc, body, k, c, mem, ce, view, step⟩
    obtain ⟨a, target, tmpl⟩ := (templates sc body k c mem).2 ce view (by
      rintro op ty rfl
      cases step)
    have call : Call sc c.site a := ⟨k, c, mem, rfl, target⟩
    obtain ⟨kinds, args⟩ := complete sc body
    obtain ⟨j, sub, out⟩ := template_step facts body
      (scope_in (covered.scope body)) kinds args call tmpl
    obtain ⟨eq, rfl⟩ := Modules.CallStep.inst.inj (Option.some.inj (step.symm.trans out))
    exact ⟨j, ⟨sc, a, body, call, sub⟩, eq⟩
  · rintro ⟨j, ⟨sc, a, body, ⟨k, c, mem, rfl, target⟩, sub⟩, rfl⟩
    obtain ⟨ce, view, tmpl⟩ := (templates sc body k c mem).1 a target
    have call : Call sc c.site a := ⟨k, c, mem, rfl, target⟩
    obtain ⟨kinds, args⟩ := complete sc body
    obtain ⟨other, sub', out⟩ := template_step facts body
      (scope_in (covered.scope body)) kinds args call tmpl
    have eq : j = other := by
      obtain ⟨fn, actuals⟩ := Argument.function.inj (Option.some.inj (sub.symm.trans sub'))
      change Instance.mk j.fn j.args = Instance.mk other.fn other.args
      rw [fn, actuals]
    rw [eq]
    exact ⟨sc, body, k, c, mem, ce, view, out⟩

/-- A type of a key is the type of an argument at some depth of its functions. -/
private theorem key_part {a : Argument} (h : t ∈ keyType a) : ∃ b, Subterm a b ∧ typePart b = some t := by
  suffices ∀ n, ∀ a : Argument, sizeOf a ≤ n → t ∈ keyType a → ∃ b, Subterm a b ∧ typePart b = some t from
    this _ a (Nat.le_refl _) h
  intro n
  induction n with
  | zero => intro a size; cases a <;> simp at size
  | succ n ih =>
    intro a size ht
    cases a with
    | function r ys =>
      rw [keyType] at ht
      have each : ∀ ys : List Argument, sizeOf ys ≤ n → t ∈ keyTypes ys →
          ∃ y ∈ ys, ∃ b, Subterm y b ∧ typePart b = some t := by
        intro ys
        induction ys with
        | nil => intro _ h; cases h
        | cons y ys more =>
          intro le h
          simp only [List.cons.sizeOf_spec] at le
          rw [keyTypes, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨b, sub, ty⟩ := ih y (by omega) h
            exact ⟨y, List.mem_cons_self, b, sub, ty⟩
          · obtain ⟨z, hz, found⟩ := more (by omega) h
            exact ⟨z, List.mem_cons_of_mem _ hz, found⟩
      simp only [Argument.function.sizeOf_spec] at size
      obtain ⟨y, hy, b, sub, ty⟩ := each ys (by omega) ht
      exact ⟨b, .function _ _ y b hy sub, ty⟩
    | constant | fnParam => cases ht
    | _ => exact ⟨_, .self _, List.mem_singleton.mp ht ▸ rfl⟩

private theorem key_actual {a : Argument} (mem : a ∈ xs) (h : t ∈ keyType a) : t ∈ keyTypes xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [keyTypes, List.mem_append]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl h
    · exact .inr (ih rest)

/-- A type argument's key types are its own type, which substitution takes to
the substituted type. A type parameter instead names an actual. -/
private theorem applied_type {inv : Inventory} (actuals : ∀ t ∈ keyTypes xs, Applied inv t)
    (kind : a.kind = .ty) (before : ∀ t ∈ keyType a, Applied inv t)
    (sub : substitute xs a = some b) : ∀ t ∈ keyType b, Applied inv t := by
  have same := argumentSubstitution xs a b sub
  have own {c : Argument} (h : c.kind = .ty) : keyType c = (typePart c).toList := by
    cases c <;> first | rfl | cases h
  rw [own (same.1.trans kind), same.2]
  rw [own kind] at before
  intro t ht
  cases ty : typePart a with
  | none => rw [ty] at ht; cases ht
  | some v =>
    rw [ty] at ht before
    rw [List.mem_singleton.mp ht]
    exact (before v (List.mem_singleton.mpr rfl)).subst (fun u hu => actuals u (key_mem hu)) _
      (functions_applied xs actuals)

mutual
private theorem applied_argument {inv : Inventory} (actuals : ∀ t ∈ keyTypes xs, Applied inv t)
    (a : Argument) (before : ∀ t ∈ keyType a, Applied inv t) (b : Argument)
    (sub : substitute xs a = some b) : ∀ t ∈ keyType b, Applied inv t := by
  cases a with
  | fnParam k =>
    intro t ht
    exact actuals t (key_actual (GeneratedProof.actual_mem (k := .fn) (j := k) sub) ht)
  | constant c =>
    rw [substitute] at sub
    cases sub
    intro t ht
    cases ht
  | function r ys =>
    rw [substitute] at sub
    obtain ⟨zs, eq, rfl⟩ := Option.map_eq_some_iff.mp sub
    rw [keyType] at before ⊢
    exact applied_arguments actuals ys before zs eq
  | _ => exact applied_type actuals rfl before sub

private theorem applied_arguments {inv : Inventory} (actuals : ∀ t ∈ keyTypes xs, Applied inv t)
    (ys : List Argument) (before : ∀ t ∈ keyTypes ys, Applied inv t) (zs : List Argument)
    (sub : substituteList xs ys = some zs) : ∀ t ∈ keyTypes zs, Applied inv t := by
  cases ys with
  | nil =>
    rw [substituteList] at sub
    cases sub
    intro t ht
    cases ht
  | cons a ys =>
    obtain ⟨b, bs, hb, hs, rfl⟩ := split_substitution sub
    rw [keyTypes] at before
    intro t ht
    rw [keyTypes, List.mem_append] at ht
    exact ht.elim
      (applied_argument actuals a (fun u hu => before u (List.mem_append_left _ hu)) b hb t)
      (applied_arguments actuals ys (fun u hu => before u (List.mem_append_right _ hu)) bs hs t)
end

/-- A call hands on types that apply their declarations. -/
theorem applied_step (facts : UnitFacts pr l3 p u) (covered : Covered pr l3 p i)
    (before : ∀ t ∈ keyTypes i.args, Applied (Inventory.ofProgram pr l3 p) t) (step : Requests pr l3 p i j s) :
    ∀ t ∈ keyTypes j.args, Applied (Inventory.ofProgram pr l3 p) t := by
  obtain ⟨sc, a, body, call, sub⟩ := step
  have v := scope_in (covered.scope body)
  have written : ∀ t ∈ keyType a, Applied (Inventory.ofProgram pr l3 p) t := by
    intro t ht
    obtain ⟨b, part, ty⟩ := key_part ht
    exact (checked_use facts v (s := s) (.inl call) b part t ty).1
  have after := applied_argument before a written _ sub
  rwa [keyType] at after

private theorem applied_walk (facts : UnitFacts pr l3 p u) (path : Walk (Calls pr l3 p) i j) :
    Covered pr l3 p i → (∀ t ∈ keyTypes i.args, Applied (Inventory.ofProgram pr l3 p) t) →
      ∀ t ∈ keyTypes j.args, Applied (Inventory.ofProgram pr l3 p) t := by
  induction path with
  | refl => exact fun _ h => h
  | next _ _ _ step _ ih =>
    intro covered before
    obtain ⟨_, request⟩ := step
    exact ih (covered.step request) (applied_step facts covered before request)

/-- The sixth clause of ViewOf: every type a key holds, below its function
actuals too, applies its declarations. -/
theorem applied_actuals (facts : UnitFacts pr l3 p u) (entry : Entry pr l3 p r)
    (reach : Reachable pr l3 p r i) :
    ∀ t ∈ keyTypes i.args, Applied (Inventory.ofProgram pr l3 p) t :=
  applied_walk facts reach (reachable_covered facts.bound entry (.refl _)) fun _ h => by cases h

end Calls

/-! ## Provenance of nominal applications -/

private theorem named_part (h : typePart a = some (.named id ts cs fs)) :
    ∃ xs, a = .nominal id xs ∧ typeParts xs = ts ∧ constants xs = cs ∧ fnParts xs = fs := by
  cases a <;> simp [typePart] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Every nominal under a projected type is itself the projection of a
subterm. Descend only through the arguments that contributed types. -/
private theorem nominal_part (ht : typePart a = some t) (mem : Ty.named id ts cs fs ∈ t.withArgs) :
    ∃ xs, Subterm a (.nominal id xs) ∧ typePart (.nominal id xs) = some (.named id ts cs fs) := by
  induction t using tyInduction generalizing a with
  | int | float | unit | param => simp [Ty.withArgs] at mem
  | run => cases a <;> simp [typePart] at ht
  | named d us ds gs ih =>
    obtain ⟨xs, rfl, rfl, rfl, rfl⟩ := named_part ht
    rw [Ty.withArgs, withArgsList_eq] at mem
    rcases List.mem_cons.mp mem with self | below
    · cases self
      exact ⟨xs, .self _, ht⟩
    · obtain ⟨u, hu, inside⟩ := List.mem_flatMap.mp below
      obtain ⟨y, hy, ey⟩ := PartTypes.mem_typeParts hu
      obtain ⟨ys, part, same⟩ := ih u hu ey inside
      exact ⟨ys, .nominal _ _ y _ hy part, same⟩

private theorem root_iff : x ∈ rootNominals t ↔
    x ∈ t.withArgs ∧ ∃ m n us ds gs, x = .named (.program m n) us ds gs := by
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
  obtain ⟨mem, m, n, us, ds, gs, rfl⟩ := root_iff.mp hx
  obtain ⟨xs, sub, same⟩ := nominal_part proj mem
  obtain ⟨_, found, _⟩ := ok.2.2.1 _ _ _ _ mem
  obtain ⟨f, decl, hd, name⟩ := RootCycles.nominal_of_find found
  let d : NominalDemand := ⟨NameScope.of pr l3 p m f decl, xs, s⟩
  have key : d.term = .nominal (.program m n) xs := by
    change Argument.nominal (.program m decl.name) xs = _
    rw [name]
  have demand : Demands pr l3 p a d := by
    refine ⟨hd, rfl, ?_⟩
    rw [key]
    exact GeneratedProof.trans part sub
  exact ⟨_, ⟨i, d, reach, source d demand rfl, key⟩, same⟩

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
    (args : ∀ u ∈ ts, Traced pr l3 p r u) : Traced pr l3 p r (.named id ts cs fs) := by
  intro y hy
  obtain ⟨mem, m, n, us, ds, gs, rfl⟩ := root_iff.mp hy
  rw [Ty.withArgs, withArgsList_eq] at mem
  rcases List.mem_cons.mp mem with head | child
  · exact (fixed m n (Ty.named.inj head).1.symm).elim
  · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp child
    exact args u hu _ (root_iff.mpr ⟨hx, m, n, us, ds, gs, rfl⟩)

/-- The converses: a part of a type has no head the type lacks, and a
program head is itself requested. -/
theorem traced_arg (h : Traced pr l3 p r (.named id ts cs fs)) (mem : t ∈ ts) : Traced pr l3 p r t := by
  intro x hx
  obtain ⟨inside, shape⟩ := root_iff.mp hx
  refine h x (root_iff.mpr ⟨?_, shape⟩)
  rw [Ty.withArgs, withArgsList_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, mem, inside⟩)

theorem traced_element {paged : Bool} (h : Traced pr l3 p r (.run paged t)) : Traced pr l3 p r t := by
  simpa only [Traced, rootNominals, Ty.withArgs, List.filter_cons, Bool.false_eq_true,
    ↓reduceIte] using h

theorem traced_head {m : Modules.ModId} {n : String}
    (h : Traced pr l3 p r (.named (.program m n) ts cs fs)) :
    ∃ key, Needed pr l3 p r key ∧ typePart key = some (.named (.program m n) ts cs fs) := by
  refine h _ (root_iff.mpr ⟨?_, m, n, ts, cs, fs, rfl⟩)
  rw [Ty.withArgs]
  exact List.mem_cons_self

end Kernel.L3.ViewProof
