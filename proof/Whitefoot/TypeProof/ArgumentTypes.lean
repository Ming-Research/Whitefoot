import Whitefoot.TypeProof.ArgumentFunctionKinds
import Whitefoot.TypeProof.ApplicationConstructions
import Whitefoot.TypeProof.SelectedArguments
import Whitefoot.TypeProof.Capabilities

/-! # Types of the arguments a use holds

A type an argument projects to is applied as its declaration asks and
names only the writer's parameters. Its nominals fit their headers and
name a struct or enum of a unit module, a prelude or a host type, so the
inventory holds the declaration the header was read from, the first one of
that identity. Its integers and floats come from primitive keywords. -/

namespace Kernel.L3

open ApplicationReports
open ArgumentExpansion (Slice Actuals)
open Modules (Site TyW WTok ModId FileId DeclView)

/-! ## Finding the first row -/

private theorem find_filter {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter p).find? q = l.find? (fun a => p a && q a)
  | [] => rfl
  | a :: l => by
    cases hp : p a <;> cases hq : q a <;> simp [List.filter_cons, hp, hq, find_filter p q l]

private theorem find_map {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).find? q = (l.find? (fun a => q (f a))).map f
  | [] => rfl
  | a :: l => by cases h : q (f a) <;> simp [h, find_map f q l]

private theorem find_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have rest := find_congr (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.find?_cons, ha, rest]

private theorem flat_none {α β : Type} (F : α → List β) (key : β → α) (q : β → Bool) (m : α)
    (hF : ∀ a, ∀ b ∈ F a, key b = a) (hq : ∀ b, q b = true → key b = m)
    (miss : (F m).find? q = none) (l : List α) : (l.flatMap F).find? q = none := by
  apply List.find?_eq_none.mpr
  intro b hb hqb
  obtain ⟨a, _, hba⟩ := List.mem_flatMap.mp hb
  have e1 := hF a b hba
  have e2 := hq b hqb
  rw [e1] at e2
  subst e2
  exact List.find?_eq_none.mp miss b hba hqb

private theorem flat_find {α β : Type} (F : α → List β) (key : β → α) (q : β → Bool) (m : α)
    (hF : ∀ a, ∀ b ∈ F a, key b = a) (hq : ∀ b, q b = true → key b = m) :
    ∀ l : List α, m ∈ l → (l.flatMap F).find? q = (F m).find? q
  | [], h => by cases h
  | a :: l, h => by
    rw [List.flatMap_cons, List.find?_append]
    by_cases ha : a = m
    · subst ha
      cases hf : (F a).find? q with
      | some b => rfl
      | none =>
        rw [Option.none_or]
        exact flat_none F key q a hF hq hf l
    · have miss : (F a).find? q = none :=
        List.find?_eq_none.mpr fun b hb hqb => ha ((hF a b hb).symm.trans (hq b hqb))
      rw [miss, Option.none_or]
      exact flat_find F key q m hF hq l ((List.mem_cons.mp h).resolve_left fun e => ha e.symm)

private theorem ofRef_program {root : Modules.DirId} {m m' : ModId} {n n' : String}
    (h : DeclId.ofRef root (.decl m' n') = .program m n) : m' = m ∧ n' = n := by
  simp only [DeclId.ofRef] at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

/-- The first program row of an identity, after the fixed rows, comes
from the first nominal of that module and name. -/
private theorem own_find {α : Type} (g : ModId × FileId × DeclView → Option (DeclId × α))
    {m : ModId} {n : String} {y : ModId × FileId × DeclView} {val : α}
    (hg : ∀ x e, g x = some e → e.1 = .program x.1 x.2.2.name)
    (hy : g y = some (.program m n, val)) :
    ∀ l : List (ModId × FileId × DeclView),
      l.find? (fun x => decide (x.1 = m) && x.2.2.name == n) = some y →
      (l.filterMap g).find? (·.1 == DeclId.program m n) = some (.program m n, val)
  | [], h => by cases h
  | x :: l, h => by
    rw [List.filterMap_cons]
    by_cases hx : (decide (x.1 = m) && x.2.2.name == n) = true
    · simp only [List.find?_cons, hx, Option.some.injEq] at h
      subst h
      simp [hy]
    · simp only [List.find?_cons, hx] at h
      cases hgx : g x with
      | none => exact own_find g hg hy l h
      | some e =>
        have he := hg x e hgx
        have ne : (e.1 == DeclId.program m n) = false := by
          rw [he]
          cases hb : (DeclId.program x.1 x.2.2.name == DeclId.program m n)
          · rfl
          · exfalso
            apply hx
            have same := beq_iff_eq.mp hb
            injection same with h1 h2
            simp [h1, h2]
        simp only [List.find?_cons, ne]
        exact own_find g hg hy l h

private theorem fixed_free : ∀ x ∈ Prelude.decls ++ Host.decls, ∀ m n, x.1 ≠ DeclId.program m n := by
  have table : (Prelude.decls ++ Host.decls).all
      (fun x => match x.1 with | .program .. => false | _ => true) = true := by rfl
  intro x hx m n e
  have ok := List.all_eq_true.mp table x hx
  rw [e] at ok
  cases ok

/-- The first row of a program identity elaborates the declaration the
module's inventory finds first under that name. -/
private theorem program_row {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
    {n : String} {file : FileId} {decl : DeclView} (hm : m ∈ p.unitModules)
    (href : DeclId.ofRef p.stdRoot (.decl m n) = .program m n)
    (get : (Modules.inventory p m).find? (fun x =>
        x.2.name == n && (x.2.kind == .struct || x.2.kind == .enum)) = some (file, decl)) :
    (Inventory.ofProgram pr l3 p).find? (.program m n) =
      some (elaborate (NameScope.of pr l3 p m file decl) decl) := by
  -- The inventory keeps every struct and enum of the module's records.
  have inMods : (moduleDecls p m).find? (fun x =>
      x.2.name == n && (x.2.kind == .struct || x.2.kind == .enum)) = some (file, decl) := by
    unfold Modules.inventory at get
    dsimp only at get
    rw [find_filter] at get
    rw [← get]
    apply find_congr
    intro a _
    cases hn : (a.2.kind == .struct || a.2.kind == .enum)
    · simp [hn]
    · have notFn : (a.2.kind != .func) = true := by
        cases hk : a.2.kind <;> rw [hk] at hn <;> first | rfl | cases hn
      simp [hn, notFn]
  have name : decl.name = n := by
    have hit := List.find?_some inMods
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    exact hit.1
  -- The program's nominals list that module's structs and enums in the same order.
  have inNominals : p.nominals.find? (fun x => decide (x.1 = m) && x.2.2.name == n) =
      some (m, file, decl) := by
    unfold Modules.Program.nominals nominalsFrom
    rw [flat_find (fun m' => ((moduleDecls p m').filter fun x =>
        x.2.kind == .struct || x.2.kind == .enum).map (m', ·)) Prod.fst
      (fun x => decide (x.1 = m) && x.2.2.name == n) m
      (by
        intro a b hb
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        rfl)
      (by
        intro b hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb.1)
      _ (List.mem_eraseDups.mpr hm)]
    rw [find_map, find_filter]
    have same := find_congr (l := moduleDecls p m)
      (p := fun a => (a.snd.kind == .struct || a.snd.kind == .enum) &&
        (decide ((m, a).fst = m) && (m, a).snd.snd.name == n))
      (q := fun x => x.2.name == n && (x.2.kind == .struct || x.2.kind == .enum))
      (by
        intro a _
        cases h1 : (a.2.name == n) <;>
          cases h2 : (a.2.kind == .struct || a.2.kind == .enum) <;> simp [h1, h2])
    rw [same, inMods]
    all_goals rfl
  unfold Inventory.find? Inventory.ofProgram Inventory.ofNominals
  rw [List.find?_append]
  have fixed : (Prelude.decls ++ Host.decls).find? (·.1 == DeclId.program m n) = none :=
    List.find?_eq_none.mpr fun x hx hit => fixed_free x hx m n (beq_iff_eq.mp hit)
  rw [fixed, Option.none_or]
  rw [own_find _ (y := (m, file, decl)) (val := elaborate (NameScope.of pr l3 p m file decl) decl)
    ?_ ?_ _ inNominals]
  · rfl
  · rintro ⟨m', f', d'⟩ e h
    dsimp only at h
    split at h
    · rename_i a b hr
      cases h
      obtain ⟨rfl, rfl⟩ := ofRef_program hr
      rfl
    · cases h
  · dsimp only
    rw [name, href]

/-! ## Headers and rows -/

/-- A program identity names a nominal of a unit module under its own reference. -/
def RowOk (p : Modules.Program) (id : DeclId) : Prop :=
  ∀ m n, id = .program m n → m ∈ p.unitModules ∧ DeclId.ofRef p.stdRoot (.decl m n) = .program m n

theorem rowOk_of {sc : NameScope} {id : DeclId} (h : ApplicationReports.SelectedId sc id) :
    RowOk sc.p id := by
  intro m n e
  subst e
  exact h

private theorem fixed_capacity {id : DeclId} {d : Decl} (mem : (id, d) ∈ (Inventory.of []).decls)
    (cap : hasRuntimeCapacity id = true) : d.cparams ≤ 1 := by
  have table : (Inventory.of []).decls.all
      (fun x => !hasRuntimeCapacity x.1 || decide (x.2.cparams ≤ 1)) = true := by
    first | rfl | decide
  have ok := List.all_eq_true.mp table _ mem
  simp only [cap, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ok
  exact ok

private theorem fixed_functions {id : DeclId} {d : Decl} (mem : (id, d) ∈ (Inventory.of []).decls) :
    d.fparams = 0 := by
  have table : (Inventory.of []).decls.all (fun x => x.2.fparams == 0) = true := by
    first | rfl | decide
  exact beq_iff_eq.mp (List.all_eq_true.mp table _ mem)

private theorem header_row {sc : NameScope} {id : DeclId} {ks : List Kind}
    (h : nominalHeader sc id = some ks) (row : RowOk sc.p id) :
    ∃ d, (Inventory.ofProgram sc.pr sc.l3 sc.p).find? id = some d ∧
      ks.count .ty = d.tparams.length ∧ ks.count .const = d.cparams ∧ ks.count .fn = d.fparams ∧
      (hasRuntimeCapacity id = true → d.cparams ≤ 1) := by
  cases id with
  | program m n =>
    obtain ⟨hm, href⟩ := row m n rfl
    simp only [nominalHeader, constructionHeader, inventoryScope] at h
    cases get : (Modules.inventory sc.p m).find? (fun x =>
        x.2.name == n && (x.2.kind == .struct || x.2.kind == .enum)) with
    | none => simp [get] at h
    | some entry =>
      obtain ⟨file, decl⟩ := entry
      simp [get] at h
      refine ⟨_, program_row hm href get, ?_, ?_, ?_, ?_⟩
      · rw [← h]
        exact PartTypes.header_types _
      · rw [← h]
        exact PartTypes.header_consts _
      · rw [← h]
        exact PartTypes.header_fns _
      · intro cap
        have no : hasRuntimeCapacity (.program m n) = false := rfl
        rw [no] at cap
        cases cap
  | prelude name =>
    simp only [nominalHeader, constructionHeader, Option.map_map] at h
    obtain ⟨d, get, e⟩ := Option.map_eq_some_iff.mp h
    refine ⟨d, ModuleFields.fixed_find get, ?_, ?_, ?_, fixed_capacity (find_mem get)⟩
    · rw [← e]
      simp [List.count_append, List.count_replicate]
    · rw [← e]
      simp [List.count_append, List.count_replicate]
    · rw [← e, fixed_functions (find_mem get)]
      simp [List.count_append, List.count_replicate]
  | host path =>
    simp only [nominalHeader, constructionHeader, Option.map_map] at h
    obtain ⟨d, get, e⟩ := Option.map_eq_some_iff.mp h
    refine ⟨d, ModuleFields.fixed_find get, ?_, ?_, ?_, fixed_capacity (find_mem get)⟩
    · rw [← e]
      simp [List.count_append, List.count_replicate]
    · rw [← e]
      simp [List.count_append, List.count_replicate]
    · rw [← e, fixed_functions (find_mem get)]
      simp [List.count_append, List.count_replicate]

private theorem typeParts_length (xs : List Argument) :
    (typeParts xs).length = (xs.map Argument.kind).count .ty := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [typeParts, typePart, Argument.kind, List.count_cons, ih]

private theorem constants_length (xs : List Argument) :
    (constants xs).length = (xs.map Argument.kind).count .const := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [constants, Argument.kind, List.count_cons] at ih ⊢ <;> omega

/-- A nominal that fits its header and names a row is applied as that row asks. -/
theorem arity_of {sc : NameScope} {id : DeclId} {xs : List Argument}
    (fits : fitsNominal sc id xs = true) (row : RowOk sc.p id) :
    Arity (Inventory.ofProgram sc.pr sc.l3 sc.p) id (typeParts xs) (constants xs) (fnParts xs) := by
  unfold fitsNominal at fits
  cases hh : nominalHeader sc id with
  | none => rw [hh] at fits; cases fits
  | some e =>
    rw [hh] at fits
    obtain ⟨d, find, cty, ccon, cfn, cap⟩ := header_row hh row
    simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at fits
    rcases fits with same | ⟨longer, runtime⟩
    · refine ⟨d, find, ?_, .inl ?_, ?_⟩
      · rw [typeParts_length, same, cty]
      · rw [constants_length, same, ccon]
      · rw [function_count, same, cfn]
    · refine ⟨d, find, ?_, .inr ⟨?_, (runtime_capacity id).mp runtime⟩, ?_⟩
      · rw [typeParts_length, ← cty, ← longer]
        simp [List.count_append]
      · have total := ccon
        rw [← longer] at total
        simp only [List.count_append, List.count_singleton_self] at total
        have bound := cap runtime
        apply List.eq_nil_of_length_eq_zero
        rw [constants_length]
        omega
      · rw [function_count, ← cfn, ← longer]
        simp [List.count_append]

/-! ## Leaves -/

private theorem prim_text {kw : String} {t : Ty} (h : primTy kw = some t) : primTy t.text = some t := by
  have table : primitiveTable.all (fun x => match primTy x.1 with
      | some u => primTy u.text == some u
      | none => true) = true := by
    first | rfl | decide
  have h' := h
  unfold primTy at h'
  obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h'
  have key : x.1 = kw := by simpa using List.find?_some hx
  have ok := List.all_eq_true.mp table x (List.mem_of_find?_eq_some hx)
  rw [key, h] at ok
  dsimp only at ok
  cases e : primTy t.text with
  | none => rw [e] at ok; cases ok
  | some u =>
    rw [e] at ok
    exact congrArg some (Capabilities.eq_ty u t ok)

private theorem namedTy_ne_int {found : Found} {args : List TArg} {sc : NameScope} {b : Nat} {sg : Bool} :
    namedTy found args sc ≠ .int b sg := by
  intro h
  simp only [namedTy] at h
  split at h <;> cases h

private theorem namedTy_ne_float {found : Found} {args : List TArg} {sc : NameScope} {b : Nat} :
    namedTy found args sc ≠ .float b := by
  intro h
  simp only [namedTy] at h
  split at h <;> cases h

/-- An atom's type is a primitive keyword's or a type name's. -/
private theorem atom_source {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {t : Ty}
    (src : ItemSource sc pt w) (read : shapeTy sc pt s w = .ok t) :
    (∃ kw, primTy kw = some t) ∨ ∃ found args, t = namedTy found args sc := by
  have name : ∀ q k rest, w = .name q k :: rest →
      (∃ kw, primTy kw = some t) ∨ ∃ found args, t = namedTy found args sc := by
    rintro q k rest rfl
    obtain ⟨found, args, _, eq⟩ := shapeTy_name read
    exact .inr ⟨found, args, eq⟩
  rcases src with ⟨s', _, full⟩ | ⟨_, e, _, rfl⟩ | ⟨q, rfl, _⟩
  · cases w with
    | nil => simp [SourceRecord.arguments] at full
    | cons tok rest =>
      cases tok with
      | prim kw =>
        simp only [SourceRecord.arguments, Bool.and_eq_true, List.isEmpty_iff] at full
        obtain ⟨known, rfl⟩ := full
        obtain ⟨u, hit⟩ := Option.isSome_iff_exists.mp known
        have direct : shapeTy sc pt s [.prim kw] = .ok u := by
          simp only [shapeTy, shapeArgs, List.length_cons, List.length_nil, shapeItems, hit]
          all_goals rfl
        rw [direct] at read
        cases read
        exact .inl ⟨kw, hit⟩
      | name q k => exact name q k rest rfl
      | fnArg q n a => exact (shapeTy_fnArg_ne_ok sc pt s q n a rest t read).elim
      | const c =>
        simp only [SourceRecord.arguments, Bool.and_eq_true, List.isEmpty_iff] at full
        obtain ⟨_, rfl⟩ := full
        exact (shapeTy_const_ne_ok sc pt s c t read).elim
      | run => simp [SourceRecord.arguments] at full
  · unfold entryItem at read
    split at read
    · exact (shapeTy_fnArg_ne_ok sc pt s e.fn e.targs.length e.qualifier.length
        (e.qualifier ++ e.targs).flatten t read).elim
    · change (Except.error none : Except (Option Modules.Rejection) Ty) = .ok t at read
      cases read
  · exact name q 0 [] rfl

/-- What every leaf and nominal of an argument satisfies whatever scope reads it. -/
inductive Facts (p : Modules.Program) : Argument → Prop where
  | typeParam (i) : Facts p (.typeParam i)
  | fnParam (i) : Facts p (.fnParam i)
  | constant (c) : Facts p (.constant c)
  | int (b s) : primTy (Ty.int b s).text = some (.int b s) → Facts p (.int b s)
  | float (b) : primTy (Ty.float b).text = some (.float b) → Facts p (.float b)
  | unit : Facts p .unit
  | nominal (d xs) : RowOk p d → (∀ a ∈ xs, Facts p a) → Facts p (.nominal d xs)
  | function (r xs) : (∀ a ∈ xs, Facts p a) → Facts p (.function r xs)

section
variable {p : Modules.Program} {a b : Argument}

theorem Facts.sub (ha : Facts p a) (h : Subterm a b) : Facts p b := by
  induction h with
  | self => exact ha
  | nominal d xs x a hx _ ih =>
    cases ha with
    | nominal _ _ _ all => exact ih (all x hx)
  | function r xs x a hx _ ih =>
    cases ha with
    | function _ _ all => exact ih (all x hx)
  | left _ _ _ _ _ ih => exact ih (.constant _)
  | right _ _ _ _ _ ih => exact ih (.constant _)

theorem facts_forwards (sc : NameScope) (gi : Nat) (g : Modules.Generic) :
    ∀ a ∈ forwards sc gi g, Facts p a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    split
    · exact .typeParam _
    · exact .constant _
  · obtain ⟨⟨i, n⟩, _, he⟩ := List.mem_filterMap.mp ha
    change (if n.startsWith s!"#{gi}." then some (Argument.fnParam i) else none) = some a at he
    split at he
    · cases he; exact .fnParam _
    · contradiction

theorem Facts.substitution {args : List Argument} (ha : Facts p a) (hs : ∀ x ∈ args, Facts p x)
    (h : substitute args a = some b) : Facts p b := by
  induction ha generalizing b with
  | typeParam i | fnParam i =>
    simp only [substitute, actual] at h
    exact hs _ (List.mem_filter.mp (List.mem_of_getElem? h)).1
  | constant c => simp only [substitute, Option.some.injEq] at h; subst b; exact .constant _
  | int bits sg prim =>
    simp only [substitute, Option.some.injEq] at h
    subst b
    exact .int _ _ prim
  | float bits prim =>
    simp only [substitute, Option.some.injEq] at h
    subst b
    exact .float _ prim
  | unit =>
    simp only [substitute, Option.some.injEq] at h
    subst b
    exact .unit
  | nominal d xs known _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .nominal _ _ known ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := subst_member he hy
    exact ih x hx eq
  | function r xs _ ih =>
    rw [substitute] at h
    obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
    refine .function _ _ ?_
    intro y hy
    obtain ⟨x, hx, eq⟩ := subst_member he hy
    exact ih x hx eq

end

private theorem name_head_path {sc : NameScope} {pt : Point} {q : Modules.Path} {n : Nat} {rest : TyW}
    (src : ItemSource sc pt (.name q n :: rest)) : q ∈ sc.d.paths := by
  rcases src with ⟨s', slice, _⟩ | ⟨_, e, _, eq⟩ | ⟨q', eq, path⟩
  · obtain ⟨pre, tail, row⟩ := slice.raw
    exact Selection.written_raw row (.name q n) (by simp) q (by simp [WTok.paths, WTok.path?])
  · unfold entryItem entryStream at eq
    split at eq <;> simp at eq
  · simp only [List.cons.injEq, WTok.name.injEq] at eq
    obtain ⟨⟨rfl, _⟩, _⟩ := eq
    exact path

theorem expansion_facts {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW}
    {xs : List Argument} (h : Expands sc pt s ws xs) :
    InRecord sc → CompleteRecords sc.p → (∀ w ∈ ws, ItemSource sc pt w) →
      ∀ x ∈ xs, Facts sc.p x := by
  induction h with
  | nil => intro _ _ _ x hx; cases hx
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro v records src a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih v records
        (fun w hw => src w (List.mem_cons.mpr (.inl (List.mem_singleton.mp hw)))) a h
    · exact iy v records (fun w hw => src w (List.mem_cons_of_mem _ hw)) a h
  | const =>
    intro _ _ _ b hb
    rw [List.mem_singleton.mp hb]
    exact .constant _
  | atom sc pt s w t a _ read plain part =>
    intro _ _ src b hb
    rw [List.mem_singleton.mp hb]
    cases a with
    | typeParam i => exact .typeParam i
    | fnParam i => exact .fnParam i
    | constant c => exact .constant c
    | unit => exact .unit
    | int bits sg =>
      simp only [typePart, Option.some.injEq] at part
      subst part
      rcases atom_source (src _ List.mem_cons_self) read with ⟨kw, hit⟩ | ⟨found, args, eq⟩
      · exact .int _ _ (prim_text hit)
      · exact absurd eq.symm namedTy_ne_int
    | float bits =>
      simp only [typePart, Option.some.injEq] at part
      subst part
      rcases atom_source (src _ List.mem_cons_self) read with ⟨kw, hit⟩ | ⟨found, args, eq⟩
      · exact .float _ (prim_text hit)
      · exact absurd eq.symm namedTy_ne_float
    | nominal d ys =>
      simp only [typePart, Option.some.injEq] at part
      exact (plain _ _ _ _ part.symm).elim
    | function r ys => simp [typePart] at part
  | nominal sc pt s q n rest items d ts cs fs args _ take read _ ih =>
    intro v records src x hx
    rw [List.mem_singleton.mp hx]
    have here := src _ List.mem_cons_self
    refine .nominal _ _ ?_ (ih v records (name_children here take))
    obtain ⟨found, targs, get, eq⟩ := shapeTy_name read
    obtain ⟨u, unit⟩ := v.selected
    have path := name_head_path here
    cases found with
    | «local» l => simp [namedTy] at eq
    | target dst cls =>
      cases dst with
      | decl r dd =>
        have hid : d = DeclId.ofRef sc.p.stdRoot r := PartTypes.namedTy_target eq.symm
        rw [hid]
        exact rowOk_of (ApplicationReports.selectedId_ref unit
          (unit.declaration (use := typeNameUse q pt s) (Or.inr path) get))
      | prelude name dom =>
        have hid : d = .prelude name := PartTypes.namedTy_target eq.symm
        rw [hid]
        intro m n' e
        cases e
      | module => simp [namedTy] at eq
      | variant => simp [namedTy] at eq
  | formal =>
    intro _ _ _ b hb
    rw [List.mem_singleton.mp hb]
    exact .fnParam _
  | function sc pt s q n rest items target r args _ _ _ take _ ih =>
    intro v records src x hx
    rw [List.mem_singleton.mp hx]
    exact .function _ _ (ih v records (fn_items v records (src _ List.mem_cons_self) take).1)
  | boundMember sc pt s q r b j src args selected found _ _ hp _ ih =>
    intro v records srcs x hx
    rw [List.mem_singleton.mp hx]
    have path := fn_paths (srcs _ List.mem_cons_self) _ (member_path found)
    have get : args[args.length - b.entries.length + j]? = some selected := hp
    exact ih v records (fun w hw => .inr (.inr ⟨_, List.mem_singleton.mp hw, path⟩))
      selected (List.mem_of_getElem? get)
  | binding sc pt s q r b bsc target items dst args entries group scope binds _ _ _ _ _ ia ie =>
    intro v records srcs x hx
    have path := name_path (srcs _ List.mem_cons_self)
    obtain ⟨vb, _, _⟩ := v.binding path group scope
    obtain ⟨m, f, rfl⟩ := scope_locals scope
    have shape := record_shape vb records
    have role : Actuals b none b.site items := Actuals.binding (.inl ⟨rfl, target, binds⟩)
    rcases List.mem_append.mp hx with h | h
    · exact ia vb records (fun w hw => .inl ⟨_, role.slice hw, role.complete shape w hw⟩) x h
    · exact ie vb records (fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        exact .inr (.inl ⟨rfl, e, he, rfl⟩)) x h
  | group sc pt s q n rest items r d gi g =>
    intro _ _ _ x hx
    exact facts_forwards sc gi g x hx

theorem use_facts {sc : NameScope} {s : Site} {a : Argument} (v : InRecord sc)
    (records : CompleteRecords sc.p) (used : Use sc s a) : Facts sc.p a := by
  have shape := record_shape v records
  obtain ⟨u, unit⟩ := v.selected
  rcases used with call | member | ⟨pt, w, written, xs, ex, hx⟩ | ⟨id, xs, hc, rfl⟩
  · obtain ⟨i, c, hc, _, target⟩ := call
    have role : Actuals sc.d (some i) c.site c.targs := Actuals.call i c hc (.inr rfl)
    have sources : ∀ w ∈ c.targs, ItemSource sc (some i) w :=
      fun w hw => .inl ⟨_, role.slice hw, role.complete shape w hw⟩
    simp only [TargetOf] at target
    split at target
    · obtain ⟨_, _, rfl⟩ := target
      exact .fnParam _
    · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := target
      exact .fnParam _
    · obtain ⟨args, ex, rfl⟩ := target
      exact .function _ _ (expansion_facts ex v records sources)
    · obtain ⟨_, args, ex, rfl⟩ := target
      exact .function _ _ (expansion_facts ex v records sources)
    · exact target.elim
  · obtain ⟨_, gi, g, hg, r', isc, group, mem, hmem, w, b, hw, item, hs⟩ := member
    have gen : g ∈ sc.d.header.generics := List.mem_of_getElem? hg
    obtain ⟨vi, _⟩ := v.member gen group
    obtain ⟨xs, ex, hb⟩ := item
    obtain ⟨m, f, d, rfl⟩ := group_of group
    have shapeI := record_shape vi records
    have row : (none, w, mem.site) ∈ expansionItems d := by
      simp only [expansionItems, nonInitializerItems, List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_flatMap.mpr
        ⟨mem, hmem, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))))
    have fb := expansion_facts ex vi records (written_sources shapeI (.inl row)) b hb
    exact fb.substitution (facts_forwards sc gi g) hs
  · exact expansion_facts ex v records (written_sources shape written) a hx
  · obtain ⟨pt, c, which, site, ⟨variant, found⟩, ex⟩ := hc
    subst site
    have role : Actuals sc.d pt c.site c.bare := by
      rcases which with ⟨i, rfl, hc⟩ | ⟨rfl, hc⟩
      · exact Actuals.call i c hc (.inl rfl)
      · exact Actuals.initializer c hc
    have path : c.callee ∈ sc.d.paths := by
      rcases which with ⟨i, rfl, hc⟩ | ⟨rfl, hc⟩
      · exact Selection.written_callee hc
      · have raw : (none, WTok.name c.callee c.bare.length :: c.bare.flatten, c.site) ∈
            rawItems sc.d := List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        exact Selection.written_raw raw (.name c.callee c.bare.length) List.mem_cons_self c.callee
          (by simp [WTok.paths, WTok.path?])
    refine .nominal _ _ ?_ (expansion_facts ex v records
      fun w hw => .inl ⟨_, role.slice hw, role.complete shape w hw⟩)
    exact rowOk_of (ApplicationReports.selectedId_construct
      (cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) unit path found)

/-! ## The type a node projects to -/

private theorem take_count_lt : ∀ (ks : List Kind) (i : Nat) (k : Kind),
    ks[i]? = some k → (ks.take i).count k < ks.count k
  | [], _, _, h => by simp at h
  | x :: ks, 0, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | x :: ks, i + 1, k, h => by
    simp only [List.getElem?_cons_succ] at h
    have rest := take_count_lt ks i k h
    rw [List.take_succ_cons]
    by_cases hx : x = k
    · subst hx
      simp only [List.count_cons_self]
      omega
    · simp [List.count_cons, hx, rest]

private theorem lt_of_ordinal {ks : List Kind} {k : Kind} {j : Nat} (h : (ordinal? ks k j).isSome = true) :
    j < ks.count k := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  have num := numbering ks
  have pos := (num.2.2.1 i k j).mp hi
  have bound : i < ks.length := by
    rw [← num.1]
    exact (List.getElem?_eq_some_iff.mp pos).1
  have hk : ks[i]? = some ks[i] := List.getElem?_eq_getElem bound
  have pos' := num.2.1 i ks[i] hk
  rw [pos] at pos'
  have same := Position.mk.inj (Option.some.inj pos')
  obtain ⟨_, hkind, hj⟩ := same
  rw [hj, hkind]
  exact take_count_lt ks i _ hk

private theorem constScoped_of {nc : Nat} : ∀ c, constInScope nc c = true → ConstScoped nc c
  | .param j, h => by simpa [constInScope, ConstScoped] using h
  | .op _ a b, h => by
    simp only [constInScope, Bool.and_eq_true] at h
    exact ⟨constScoped_of a h.1, constScoped_of b h.2⟩
  | .lit _, _ => trivial
  | .named _, _ => trivial

/-- What a node needs for the type it projects to. -/
def LeafOk (inv : Inventory) (ctx : List Bound) (nc : Nat) : Argument → Prop
  | .typeParam j => j < ctx.length
  | .constant c => ConstScoped nc c
  | .int b s => primTy (Ty.int b s).text = some (.int b s)
  | .float b => primTy (Ty.float b).text = some (.float b)
  | .nominal id xs => Arity inv id (typeParts xs) (constants xs) (fnParts xs)
  | _ => True

mutual
theorem argType_of {inv : Inventory} {ctx : List Bound} {nc : Nat} :
    ∀ (b : Argument) (t : Ty), typePart b = some t →
      (∀ c, Subterm b c → LeafOk inv ctx nc c) → ArgumentType inv ctx nc t
  | .typeParam j, t, part, ok => by
    simp only [typePart, Option.some.injEq] at part
    subst part
    exact ArgumentType.param (ok _ (.self _))
  | .int bits sg, t, part, ok => by
    simp only [typePart, Option.some.injEq] at part
    subst part
    have prim : primTy (Ty.int bits sg).text = some (.int bits sg) := ok _ (.self _)
    simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  | .float bits, t, part, ok => by
    simp only [typePart, Option.some.injEq] at part
    subst part
    have prim : primTy (Ty.float bits).text = some (.float bits) := ok _ (.self _)
    simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  | .unit, t, part, _ => by
    simp only [typePart, Option.some.injEq] at part
    subst part
    exact ArgumentType.unit
  | .nominal id xs, t, part, ok => by
    simp only [typePart, Option.some.injEq] at part
    subst part
    refine ArgumentType.named (ok _ (.self _))
      (argTypes_of xs fun x hx c sub => ok c (.nominal _ _ _ _ hx sub)) ?_
      (argFns_of xs fun x hx c sub => ok c (.nominal _ _ _ _ hx sub))
    intro k hk
    obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hk
    cases x <;> simp at e
    subst e
    exact ok _ (.nominal _ _ _ _ hx (.self _))
  | .fnParam _, t, part, _ => by simp [typePart] at part
  | .constant _, t, part, _ => by simp [typePart] at part
  | .function .., t, part, _ => by simp [typePart] at part

theorem argTypes_of {inv : Inventory} {ctx : List Bound} {nc : Nat} :
    ∀ (xs : List Argument), (∀ x ∈ xs, ∀ c, Subterm x c → LeafOk inv ctx nc c) →
      ∀ u ∈ typeParts xs, ArgumentType inv ctx nc u
  | [], _, u, hu => by simp [typeParts] at hu
  | x :: xs, ok, u, hu => by
    simp only [typeParts, List.mem_append] at hu
    rcases hu with h | h
    · cases hx : typePart x with
      | none => simp [hx] at h
      | some t =>
        simp [hx] at h
        subst h
        exact argType_of x _ hx (ok x List.mem_cons_self)
    · exact argTypes_of xs (fun y hy => ok y (List.mem_cons_of_mem _ hy)) u h

theorem argFn_of {inv : Inventory} {ctx : List Bound} {nc : Nat} :
    ∀ (b : Argument) (g : FnTy), fnPart b = some g →
      (∀ c, Subterm b c → LeafOk inv ctx nc c) → FnType inv ctx nc g
  | .fnParam _, g, part, _ => by
    simp only [fnPart, Option.some.injEq] at part
    subst part
    exact ⟨trivial, trivial⟩
  | .function r xs, g, part, ok => by
    simp only [fnPart, Option.some.injEq] at part
    subst part
    have types := argTypes_of xs fun x hx c sub => ok c (.function _ _ _ _ hx sub)
    have fns := argFns_of xs fun x hx c sub => ok c (.function _ _ _ _ hx sub)
    exact ⟨applied_fn.mpr ⟨fun t ht => (types t ht).1, fun f hf => (fns f hf).1⟩,
      scoped_fn.mpr ⟨fun t ht => (types t ht).2,
        fun k hk => ok (.constant k) (.function _ _ _ _ (GeneratedProof.constant_mem hk) (.self _)),
        fun f hf => (fns f hf).2⟩⟩
  | .typeParam _, _, part, _ => by simp [fnPart] at part
  | .int .., _, part, _ => by simp [fnPart] at part
  | .float _, _, part, _ => by simp [fnPart] at part
  | .unit, _, part, _ => by simp [fnPart] at part
  | .constant _, _, part, _ => by simp [fnPart] at part
  | .nominal .., _, part, _ => by simp [fnPart] at part

theorem argFns_of {inv : Inventory} {ctx : List Bound} {nc : Nat} :
    ∀ (xs : List Argument), (∀ x ∈ xs, ∀ c, Subterm x c → LeafOk inv ctx nc c) →
      ∀ g ∈ fnParts xs, FnType inv ctx nc g
  | [], _, g, hg => by simp [fnParts] at hg
  | x :: xs, ok, g, hg => by
    simp only [fnParts, List.mem_append] at hg
    rcases hg with h | h
    · exact argFn_of x g (by simpa using h) (ok x List.mem_cons_self)
    · exact argFns_of xs (fun y hy => ok y (List.mem_cons_of_mem _ hy)) g h
end

theorem Subterm.trans {a b c : Argument} (h : Subterm a b) (h' : Subterm b c) : Subterm a c := by
  induction h with
  | self => exact h'
  | nominal d xs x _ hx _ ih => exact .nominal _ _ _ _ hx (ih h')
  | function r xs x _ hx _ ih => exact .function _ _ _ _ hx (ih h')
  | left o x y _ _ ih => exact .left _ _ _ _ (ih h')
  | right o x y _ _ ih => exact .right _ _ _ _ (ih h')

theorem useTypes_of {sc : NameScope} (v : InRecord sc) (params : UseParams sc)
    (nominals : UseNominals sc) : UseTypes sc := by
  intro s a used bound b sub t part
  have facts := use_facts v bound.records used
  apply argType_of b t part
  intro c sub'
  have whole := Subterm.trans sub sub'
  have pin := params s a used bound c whole
  have fc := facts.sub whole
  cases c with
  | typeParam j =>
    have lt := lt_of_ordinal (k := .ty) pin
    have count : (header sc).count .ty = (boundsOf sc sc.d).length := PartTypes.header_types sc
    show j < (boundsOf sc sc.d).length
    rw [← count]
    exact lt
  | constant k => exact constScoped_of k pin
  | int bits sg =>
    cases fc with
    | int _ _ prim => exact prim
  | float bits =>
    cases fc with
    | float _ prim => exact prim
  | nominal id xs =>
    have fits := nominals bound.interfaces s a used id xs whole
    cases fc with
    | nominal _ _ row _ => exact arity_of fits row
  | fnParam => trivial
  | unit => trivial
  | function => trivial

end Kernel.L3
