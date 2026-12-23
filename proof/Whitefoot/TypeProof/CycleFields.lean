import Whitefoot.TypeProof.Cycles
import Whitefoot.TypeProof.CycleRoutes
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.WrittenCycles
import Whitefoot.TypeProof.Names

/-! # TYPE-2 condition 4, part 16.2: field retention (#1562)

The finite layout traversal excludes a field only at an application
with an argument that is neither a bare parameter nor closed, and only
when the dependencies of the inventory return from the applied
declaration to the field's owner. In a regular inventory neither
happens together:

* A fixed declaration writes only parameters and closed applications,
  and its fields name no program declaration, so no dependency path
  leaves the fixed rows.
* A dependency between program declarations projects from a written
  use, nested arguments and the prelude `Run` wrapper included.
  Source format rules out a field written as a window. A return through
  the inventory is then a written return, and FN-6 admits only forwarded
  or closed arguments on it (`GeneratedProof.cycle_admitted`).

The executable traversal and its guard are unchanged. -/

namespace Kernel
namespace L3.CycleFields

open Modules (DeclRef DeclView FileId ModId Site TyW)
open PartTypes

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

/-! ## Empty lists -/

private theorem nil_of_not_mem {α : Type} {l : List α} (h : ∀ a, a ∈ l → False) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact (h a List.mem_cons_self).elim

private theorem block_none {inv : Inventory} {id : DeclId} {f : Field}
    (h : ∀ t ∈ f.ty.withArgs, LayoutSearch.exclusions inv id t = []) :
    LayoutSearch.fieldBlock inv id f = none := by
  have empty : f.ty.withArgs.flatMap (LayoutSearch.exclusions inv id) = [] :=
    nil_of_not_mem fun b hb => by
      obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hb
      rw [h t ht] at hm
      cases hm
  simp only [LayoutSearch.fieldBlock, empty, List.head?_nil]

private theorem exclusions_nil {inv : Inventory} {id x : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (h : LayoutSearch.badArgs ts cs fs = []) :
    LayoutSearch.exclusions inv id (.named x ts cs fs) = [] :=
  nil_of_not_mem fun b hb => by
    simp [LayoutSearch.exclusions, h] at hb

private theorem exclusions_none {inv : Inventory} {id x : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (hr : LayoutSearch.route inv x id = none) :
    LayoutSearch.exclusions inv id (.named x ts cs fs) = [] :=
  nil_of_not_mem fun b hb => by
    simp only [LayoutSearch.exclusions, hr] at hb
    obtain ⟨_, _, e⟩ := List.mem_filterMap.mp hb
    cases e

private theorem badArgs_nil {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (ht : ∀ t ∈ ts, LayoutSearch.typeOK t = true) (hc : ∀ c ∈ cs, LayoutSearch.constOK c = true)
    (hf : ∀ f ∈ fs, LayoutSearch.fnOK f = true) :
    LayoutSearch.badArgs ts cs fs = [] := by
  apply nil_of_not_mem
  intro b hb
  rw [LayoutSearch.badArgs, List.mem_append, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨t, htm, -⟩ := List.mem_map.mp hb
    obtain ⟨mem, bad⟩ := List.mem_filter.mp htm
    simp [ht t mem] at bad
  · obtain ⟨c, hcm, -⟩ := List.mem_map.mp hb
    obtain ⟨mem, bad⟩ := List.mem_filter.mp hcm
    simp [hc c mem] at bad
  · obtain ⟨f, hfm, -⟩ := List.mem_map.mp hb
    obtain ⟨mem, bad⟩ := List.mem_filter.mp hfm
    simp [hf f mem] at bad

/-! ## Dependency paths back to the owner -/

theorem walk_of_back {inv : Inventory} {x : DeclId} {path : List DeclId} {y : DeclId}
    (h : DependencyBack inv x path y) : Walk (LayoutSearch.Arc inv) x y := by
  induction path generalizing y with
  | nil =>
    have e : x = y := h
    subst e
    exact .refl _
  | cons z zs ih =>
    have h' : LayoutSearch.Arc inv z y ∧ DependencyBack inv x zs z := h
    exact GeneratedProof.joinWalk (ih h'.2) (.next _ _ _ h'.1 (.refl _))

/-! ## Arcs of the inventory -/

private theorem arc_node {inv : Inventory} {x y : DeclId} (arc : LayoutSearch.Arc inv x y) :
    ∃ d, inv.find? x = some d ∧ ∃ f ∈ d.allFields, ∃ ts cs fs, Ty.named y ts cs fs ∈ f.ty.withArgs := by
  unfold LayoutSearch.Arc LayoutSearch.dependencies at arc
  cases get : inv.find? x with
  | none =>
    rw [get] at arc
    cases arc
  | some d =>
    rw [get] at arc
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp arc
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp hy
    cases t with
    | named i ts cs fs =>
      cases e
      exact ⟨d, rfl, f, hf, ts, cs, fs, ht⟩
    | _ => cases e

private theorem walk_row {inv : Inventory} {x y : DeclId} (w : Walk (LayoutSearch.Arc inv) x y)
    (hy : ∃ d, inv.find? y = some d) : ∃ d, inv.find? x = some d := by
  cases w with
  | refl => exact hy
  | next _ _ _ arc _ =>
    obtain ⟨d, get, -⟩ := arc_node arc
    exact ⟨d, get⟩

/-! ## Fixed declarations -/

/-- An application node a fixed field may write: no program declaration,
and only bare parameters or closed arguments. -/
private def fixedApp : Ty → Bool
  | .named (.program ..) _ _ _ => false
  | .named _ ts cs fs =>
    (ts.all LayoutSearch.typeOK && cs.all LayoutSearch.constOK) && fs.all LayoutSearch.fnOK
  | _ => true

private theorem fixed_apps : (Prelude.decls ++ Host.decls).all
    (fun q => q.2.allFields.all fun f => f.ty.withArgs.all fixedApp) = true := by rfl

private theorem fixed_app {id : DeclId} {d : Decl} {f : Field} {t : Ty}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) (ht : t ∈ f.ty.withArgs) :
    fixedApp t = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fixed_apps _ hd) f hf) t ht

/-- Only the fixed rows of a program's inventory have other identities. -/
private theorem fixed_row {id : DeclId} {d : Decl}
    (mem : (id, d) ∈ (Inventory.ofProgram pr l3 p).decls)
    (np : ∀ m n, id ≠ .program m n) : (id, d) ∈ Prelude.decls ++ Host.decls := by
  rw [Inventory.ofProgram, Inventory.ofNominals] at mem
  rcases List.mem_append.mp mem with fixed | own
  · exact fixed
  · obtain ⟨⟨m, file, dv⟩, _, eq⟩ := List.mem_filterMap.mp own
    dsimp only at eq
    split at eq
    · cases eq
      exact (np _ _ rfl).elim
    · cases eq

private theorem fixed_exclusions {inv : Inventory} {id : DeclId} {d : Decl} {f : Field} {t : Ty}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) (ht : t ∈ f.ty.withArgs) :
    LayoutSearch.exclusions inv id t = [] := by
  have app := fixed_app hd hf ht
  cases t with
  | named x ts cs fs =>
    cases x with
    | program _ _ => cases app
    | prelude _ =>
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp app
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact exclusions_nil (badArgs_nil (List.all_eq_true.mp h1) (List.all_eq_true.mp h2)
        (List.all_eq_true.mp h3))
    | host _ =>
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp app
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact exclusions_nil (badArgs_nil (List.all_eq_true.mp h1) (List.all_eq_true.mp h2)
        (List.all_eq_true.mp h3))
  | _ => rfl

/-- No dependency path leaves the fixed rows. -/
private theorem fixed_closed {z y : DeclId}
    (w : Walk (LayoutSearch.Arc (Inventory.ofProgram pr l3 p)) z y) :
    (∀ m n, z ≠ .program m n) → ∀ m n, y ≠ .program m n := by
  induction w with
  | refl => exact id
  | next z u y arc _ ih =>
    intro hz
    apply ih
    intro m n e
    subst e
    obtain ⟨d, get, f, hf, ts, cs, fs, node⟩ := arc_node arc
    have app := fixed_app (fixed_row (find_mem get) hz) hf node
    cases app

/-! ## Program declarations -/

private theorem program_row {m : ModId} {n : String} {d : Decl}
    (get : (Inventory.ofProgram pr l3 p).find? (.program m n) = some d) :
    ∃ file dv, ScopeOf pr l3 p (.decl m n) (NameScope.of pr l3 p m file dv) ∧ m ∈ p.unitModules ∧
      (file, dv) ∈ moduleDecls p m ∧ d = elaborate (NameScope.of pr l3 p m file dv) dv := by
  obtain ⟨-, file, dv, hn, same, rfl⟩ := program_entry get
  obtain ⟨hm, hd, kind⟩ := nominal_source.mp hn
  exact ⟨file, dv, ⟨m, hm, file, dv, hd, .inr kind, by rw [same], rfl⟩, hm, hd, rfl⟩

private theorem prim_window {kw : String} {e : Ty} (eq : primTy kw = some (.run false e)) : False := by
  unfold primTy at eq
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp eq
  split at h <;> cases h

/-- Only a written window elaborates to a run other than the prelude Run. -/
private theorem window_head {sc : NameScope} {s : Site} {w : TyW} {e : Ty}
    (read : elabTy sc none s w = .ok (.run false e)) : ∃ rest, w = .run :: rest := by
  have head := elab_strip read
  rw [strip_run] at head
  generalize strip e = e at head
  have arg : shapeArgs sc none s false 1 w = .ok ([.ty (.run false e)], []) := by
    unfold shapeTy at head
    split at head <;> cases head
    assumption
  suffices ∀ binding : DeclRef → DeclView → ItemElab (List TArg),
      ((shapeItems binding sc none s false (w.length + 1) 1 w).run []).map Prod.fst =
        .ok ([.ty (.run false e)], []) → ∃ rest, w = .run :: rest by
    unfold shapeArgs at arg
    exact this _ arg
  intro binding ok
  cases w with
  | nil => cases ok
  | cons tok rest =>
    rw [shapeItems.eq_def] at ok
    cases tok <;> dsimp only at ok
    case const c =>
      split at ok <;> cases ok
    case prim kw =>
      cases hp : primTy kw <;> rw [hp] at ok
      · cases ok
      · cases ok
        exact (prim_window hp).elim
    case fnArg =>
      split at ok <;> cases ok
    case run => exact ⟨rest, rfl⟩
    case name q k =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      cases get : lookup sc (typeNameUse q none s) <;> rw [get] at ok
      · cases ok
      rename_i found
      obtain ⟨⟨as, tail⟩, memo, out⟩ := bind_result ok
      change Except.ok ([TArg.ty (namedTy found as sc)], tail) =
        (Except.ok ([TArg.ty (.run false e)], []) : Except (Option Modules.Rejection) _) at out
      simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, TArg.ty.injEq] at out
      have eq : namedTy found as sc = .run false e := out.1.1
      revert eq
      unfold namedTy
      try dsimp only
      split <;> intro eq <;> cases eq

/-- Each nominal node of a written type is the part of a nominal subterm
of an argument its written item expands to. -/
private theorem item_node {enc : Encoding} (faithful : EncodingFaithful enc)
    {sc : NameScope} {s : Site} {w : TyW} {ys : List Argument}
    (shape : SourceRecord.typeTokens w = true)
    (hy : Expands sc none s (referentItems sc none s w) ys)
    (run : ∀ u, elabTy sc none s w = .ok (.run true u) → ∃ a, ys = [a] ∧ typePart a = some u)
    {i : DeclId} {us : List Ty} {ds : List CArg} {gs : List FnTy}
    (node : Ty.named i us ds gs ∈ (elabTy! sc none w).withArgs) :
    ∃ a ∈ ys, ∃ zs, Subterm a (.nominal i zs) ∧ typeParts zs = us ∧ constants zs = ds ∧ fnParts zs = gs := by
  have source {a : Argument} {t : Ty} (ha : a ∈ ys) (part : typePart a = some t)
      (mem : Ty.named i us ds gs ∈ t.withArgs) :
      ∃ a ∈ ys, ∃ zs, Subterm a (.nominal i zs) ∧ typeParts zs = us ∧ constants zs = ds ∧ fnParts zs = gs := by
    obtain ⟨zs, sub, h1, h2⟩ := (RootFields.part_node a t _ part mem).2 i us ds gs rfl
    exact ⟨a, ha, zs, sub, h1, h2⟩
  cases e : elabTy sc none default w with
  | error err =>
    have bang : elabTy! sc none w = .unit := by simp [elabTy!, e]
    rw [bang] at node
    rcases List.mem_cons.mp node with h | h
    · cases h
    · cases h
  | ok t =>
    have bang : elabTy! sc none w = t := by simp [elabTy!, e]
    rw [bang] at node
    have read : elabTy sc none s w = .ok t := by
      have eq := type_site sc none default s w
      rw [e] at eq
      cases h : elabTy sc none s w <;> rw [h] at eq <;> cases eq
      rfl
    cases t with
    | named i' us' ds' gs' =>
      obtain ⟨q, k, rest, dst, cls, rfl, get, body, -⟩ := named_head read
      rw [body] at hy
      obtain ⟨a, ha, part⟩ := expanded_type (t := .named i' us' ds' gs') faithful hy (by
        simp [expandItemAt, ordinary_target get, read]
        all_goals rfl)
      exact source ha part node
    | run b u =>
      cases b with
      | true =>
        obtain ⟨a, rfl, part⟩ := run u read
        rcases List.mem_cons.mp node with h | h
        · cases h
        · exact source List.mem_cons_self part h
      | false =>
        obtain ⟨rest, rfl⟩ := window_head read
        cases shape
    | _ =>
      rcases List.mem_cons.mp node with h | h
      · cases h
      · cases h

/-- Each nominal node of a program field's type has a written use in the
declaring scope with the same nested arguments. -/
private theorem field_written (ea : ExpandedArguments) (formed : Formed pr l3 p)
    {m : ModId} {file : FileId} {dv : DeclView} (hm : m ∈ p.unitModules)
    (hd : (file, dv) ∈ moduleDecls p m) {f : Field}
    (hf : f ∈ (elaborate (NameScope.of pr l3 p m file dv) dv).allFields)
    {i : DeclId} {us : List Ty} {ds : List CArg} {gs : List FnTy} (node : Ty.named i us ds gs ∈ f.ty.withArgs) :
    ∃ s a zs, Use (NameScope.of pr l3 p m file dv) s a ∧ Subterm a (.nominal i zs) ∧
      typeParts zs = us ∧ constants zs = ds ∧ fnParts zs = gs := by
  obtain ⟨x, hx, item, eq⟩ := written_field (sc := NameScope.of pr l3 p m file dv) hf
  have checks : ApplicationChecks (NameScope.of pr l3 p m file dv) :=
    (ea.1 pr l3 p m hm (formed.arguments m hm).1).2 file dv hd
  obtain ⟨ys, hy, run, -⟩ :=
    (checks.complete formed.arguments formed.source.shape).1 none x.site x.ty item
  have shape := RootFields.field_shape formed.source (RootFields.record_of hd).2 hx
  obtain ⟨_, faithful⟩ := ea.2.2.2.2.2
  rw [eq] at node
  obtain ⟨a, ha, zs, sub, h1, h2⟩ := item_node faithful shape hy run node
  exact ⟨x.site, a, zs, .inr (.inr (.inl ⟨none, x.ty, item, ys, hy, ha⟩)), sub, h1, h2⟩

/-- A dependency path that ends at a program row is a written path. -/
private theorem written_walk (ea : ExpandedArguments) (formed : Formed pr l3 p)
    {x y : DeclId} (w : Walk (LayoutSearch.Arc (Inventory.ofProgram pr l3 p)) x y) :
    ∀ {m n m' n'}, x = .program m n → y = .program m' n' →
      (∃ d, (Inventory.ofProgram pr l3 p).find? y = some d) →
      Walk (WrittenArc pr l3 p) (.decl m n) (.decl m' n') := by
  induction w with
  | refl x =>
    intro m n m' n' hx hy _
    rw [hx] at hy
    cases hy
    exact .refl _
  | next x z y arc rest ih =>
    intro m n m' n' hx hy row
    subst hx
    cases z with
    | program m1 n1 =>
      refine .next _ (.decl m1 n1) _ ?_ (ih rfl hy row)
      obtain ⟨d, get, f, hf, ts, cs, fs, node⟩ := arc_node arc
      obtain ⟨file, dv, scope, hm, hd, rfl⟩ := program_row get
      obtain ⟨s, a, zs, use, sub, -, -, -⟩ := field_written ea formed hm hd hf node
      obtain ⟨d1, get1⟩ := walk_row rest row
      obtain ⟨file1, dv1, scope1, -⟩ := program_row get1
      exact ⟨_, s, zs, scope, ⟨a, use, .inr ⟨m1, n1, rfl, sub⟩⟩, _, scope1⟩
    | prelude q => exact (fixed_closed rest (fun _ _ e => by cases e) _ _ hy).elim
    | host q => exact (fixed_closed rest (fun _ _ e => by cases e) _ _ hy).elim

/-! ## Arguments on a written return -/

private theorem closed_mem {ys : List Argument} (hc : closedArgs ys = true) {x : Argument}
    (hx : x ∈ ys) : x.closed = true := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
    have hc' : y.closed = true ∧ closedArgs ys = true := Bool.and_eq_true_iff.mp hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc'.1
    · exact ih hc'.2 hx

private theorem closed_named {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (hts : ∀ t ∈ ts, t.closed = true) (hcs : ∀ c ∈ cs, c.closed = true)
    (hfs : ∀ g ∈ fs, g.closed = true) :
    (Ty.named d ts cs fs).closed = true := by
  simp only [Ty.closed, closedList_eq, fnClosedList_eq, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hts, hcs⟩, hfs⟩

private theorem closed_fn {r : DeclRef} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (hts : ∀ t ∈ ts, t.closed = true) (hcs : ∀ c ∈ cs, c.closed = true)
    (hfs : ∀ g ∈ fs, g.closed = true) : (FnTy.fn r ts cs fs).closed = true := by
  simp only [FnTy.closed, closedList_eq, fnClosedList_eq, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hts, hcs⟩, hfs⟩

mutual
/-- A closed argument's type part is closed, const indices included. -/
private theorem closed_part (a : Argument) (t : Ty) (hc : a.closed = true)
    (h : typePart a = some t) : t.closed = true := by
  cases a with
  | nominal d ys =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    have hys : closedArgs ys = true := hc
    exact closed_named (fun u hu => closed_list ys hys u hu)
      (fun c hcm => closed_mem hys (GeneratedProof.constant_mem hcm)) (closed_fns ys hys)
  | typeParam j => simp [Argument.closed] at hc
  | int b s =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    rfl
  | float b =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    rfl
  | unit =>
    simp only [typePart, Option.some.injEq] at h
    subst h
    rfl
  | constant _ => simp [typePart] at h
  | fnParam _ => simp [typePart] at h
  | function _ _ => simp [typePart] at h

private theorem closed_fnPart (a : Argument) (g : FnTy) (hc : a.closed = true)
    (h : fnPart a = some g) : g.closed = true := by
  cases a with
  | function r ys =>
    simp only [fnPart, Option.some.injEq] at h
    subst h
    have hys : closedArgs ys = true := hc
    exact closed_fn (fun u hu => closed_list ys hys u hu)
      (fun c hcm => closed_mem hys (GeneratedProof.constant_mem hcm)) (closed_fns ys hys)
  | fnParam j => simp [Argument.closed] at hc
  | _ => simp [fnPart] at h

private theorem closed_fns (ys : List Argument) (hc : closedArgs ys = true) (g : FnTy)
    (hg : g ∈ fnParts ys) : g.closed = true := by
  cases ys with
  | nil => simp [fnParts] at hg
  | cons y ys =>
    have hc' : y.closed = true ∧ closedArgs ys = true := Bool.and_eq_true_iff.mp hc
    rw [fnParts, List.mem_append] at hg
    rcases hg with hg | hg
    · exact closed_fnPart y g hc'.1 (by simpa using hg)
    · exact closed_fns ys hc'.2 g hg

private theorem closed_list (ys : List Argument) (hc : closedArgs ys = true) (t : Ty)
    (ht : t ∈ typeParts ys) : t.closed = true := by
  cases ys with
  | nil => simp [typeParts] at ht
  | cons y ys =>
    have hc' : y.closed = true ∧ closedArgs ys = true := Bool.and_eq_true_iff.mp hc
    rw [typeParts, List.mem_append] at ht
    rcases ht with ht | ht
    · cases hy : typePart y with
      | none => simp [hy, Option.toList] at ht
      | some u =>
        simp only [hy, Option.toList, List.mem_singleton] at ht
        subst ht
        exact closed_part y _ hc'.1 hy
    · exact closed_list ys hc'.2 t ht
end

private theorem typeOK_of_closed {t : Ty} (h : t.closed = true) : LayoutSearch.typeOK t = true := by
  cases t <;> first | rfl | exact h

private theorem constOK_of_closed {c : CArg} (h : c.closed = true) :
    LayoutSearch.constOK c = true := by
  cases c <;> first | rfl | exact h

private theorem type_ok {a : Argument} {t : Ty} (part : typePart a = some t)
    (h : (∃ j, a.forwarded = some j) ∨ a.closed = true) : LayoutSearch.typeOK t = true := by
  rcases h with ⟨j, hj⟩ | hc
  · cases a with
    | typeParam i =>
      simp only [typePart, Option.some.injEq] at part
      subst part
      rfl
    | fnParam _ => simp [typePart] at part
    | constant _ => simp [typePart] at part
    | _ => simp [Argument.forwarded] at hj
  · exact typeOK_of_closed (closed_part a t hc part)

private theorem fn_ok {a : Argument} {g : FnTy} (part : fnPart a = some g)
    (h : (∃ j, a.forwarded = some j) ∨ a.closed = true) : LayoutSearch.fnOK g = true := by
  rcases h with ⟨j, hj⟩ | hc
  · cases a with
    | fnParam i =>
      simp only [fnPart, Option.some.injEq] at part
      subst part
      rfl
    | typeParam _ => simp [fnPart] at part
    | constant _ => simp [fnPart] at part
    | _ => simp [Argument.forwarded] at hj
  · have closed := closed_fnPart a g hc part
    cases g <;> first | rfl | exact closed

private theorem const_ok {c : CArg}
    (h : (∃ j, (Argument.constant c).forwarded = some j) ∨ (Argument.constant c).closed = true) :
    LayoutSearch.constOK c = true := by
  rcases h with ⟨j, hj⟩ | hc
  · cases c with
    | param i => rfl
    | _ => simp [Argument.forwarded] at hj
  · exact constOK_of_closed hc

/-- A program field keeps every application: either no dependency path
returns from the applied declaration, or FN-6 admitted every argument. -/
private theorem program_exclusions (ea : ExpandedArguments) (formed : Formed pr l3 p)
    (valid : ∀ e k, ¬ Invalid pr l3 p e k) (cycles : WrittenCyclesStayInModule)
    {m : ModId} {n : String} {d : Decl}
    (get : (Inventory.ofProgram pr l3 p).find? (.program m n) = some d)
    {f : Field} (hf : f ∈ d.allFields) {t : Ty} (ht : t ∈ f.ty.withArgs) :
    LayoutSearch.exclusions (Inventory.ofProgram pr l3 p) (.program m n) t = [] := by
  cases t with
  | named x ts cs fs =>
    cases hr : LayoutSearch.route (Inventory.ofProgram pr l3 p) x (.program m n) with
    | none => exact exclusions_none hr
    | some path =>
      have walk := walk_of_back (LayoutSearch.route_dependencyBack hr)
      cases x with
      | program m' n' =>
        obtain ⟨file, dv, scope, hm, hd, rfl⟩ := program_row get
        obtain ⟨s, a, zs, use, sub, rfl, rfl, rfl⟩ := field_written ea formed hm hd hf ht
        obtain ⟨d', get'⟩ := walk_row walk ⟨_, get⟩
        obtain ⟨file', dv', scope', -⟩ := program_row get'
        have back := written_walk ea formed walk rfl rfl ⟨_, get⟩
        have written : Written (NameScope.of pr l3 p m file dv) s (.decl m' n') zs :=
          ⟨a, use, .inr ⟨m', n', rfl, sub⟩⟩
        have admitted (b : Argument) (hb : b ∈ zs) : (∃ j, b.forwarded = some j) ∨ b.closed = true := by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
          exact GeneratedProof.cycle_admitted cycles formed valid scope written scope' back k hk
        apply exclusions_nil
        apply badArgs_nil
        · intro u hu
          obtain ⟨b, hb, part⟩ := mem_typeParts hu
          exact type_ok part (admitted b hb)
        · intro c hc
          exact const_ok (admitted _ (GeneratedProof.constant_mem hc))
        · intro g hg
          obtain ⟨b, hb, part⟩ := mem_fnParts hg
          exact fn_ok part (admitted b hb)
      | prelude q => exact (fixed_closed walk (fun _ _ e => by cases e) m n rfl).elim
      | host q => exact (fixed_closed walk (fun _ _ e => by cases e) m n rfl).elim
  | _ => rfl

end L3.CycleFields

open L3 L3.CycleFields in
/-- #1562. Regular inventories lose no field to the finite traversal's
guard. #1043 supplies `ExpandedArguments`; `WrittenEdges` (#1060) and
`Modules.AcceptedGraphAcyclic` (#1672) are proved. -/
theorem layoutFieldsRetained_of (ea : ExpandedArguments) (edges : WrittenEdges)
    (acyclic : Modules.AcceptedGraphAcyclic) : LayoutFieldsRetained := by
  intro inv regular id d get f hf
  obtain ⟨-, pr, l3, p, rfl, formed, fn6⟩ := regular
  obtain ⟨_, graph⟩ := edges
  have valid := (graph pr l3 p formed).2.mp fn6
  have cycles := writtenCyclesStayInModule_of_lookup lookupExtendsResolve acyclic
  apply block_none
  intro t ht
  cases id with
  | program m n => exact program_exclusions ea formed valid cycles get hf ht
  | prelude q => exact fixed_exclusions (fixed_row (find_mem get) (fun _ _ e => by cases e)) hf ht
  | host q => exact fixed_exclusions (fixed_row (find_mem get) (fun _ _ e => by cases e)) hf ht

end Kernel
