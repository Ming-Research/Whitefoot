import Whitefoot.TypeProof.InputParams
import Whitefoot.TypeProof.InputHeaders
import Whitefoot.TypeProof.InputRecords
import Whitefoot.TypeProof.ModuleTables

/-! # The rows of a module's input at its key identities (#1619)

At a `key` identity of a module and a name, the input's nominal
declarations are the whole program's: the module's own records are read as
the program's, and an interface module's struct or enum of that name is
declared in its interface record (TYPE-6 of that module keeps it from being
declared twice). Each such declaration is retained, so it elaborates alike
in both programs, and both inventories give it the same row. The rows'
fields, the interfaces' const items and TYPE-2's starts follow. -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open ModuleTables (Known)

/-! ## Lists -/

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (bound : Nat) (l : List α), l.length ≤ bound → l.eraseDups.Nodup := by
  intro bound
  induction bound with
  | zero =>
    intro l hl
    cases l with
    | nil => exact .nil
    | cons => simp at hl
  | succ bound ih =>
    intro l hl
    cases l with
    | nil => exact .nil
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih _ ?_⟩
      · have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        simp at this
      · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hl)

theorem flatMap_nil {α β : Type} {L : List α} {G : α → List β} (h : ∀ a ∈ L, G a = []) :
    L.flatMap G = [] := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.append_nil]

theorem flatMap_single {α β : Type} {L : List α} (nd : L.Nodup) {n : α} (hn : n ∈ L) {G : α → List β}
    (h : ∀ a ∈ L, a ≠ n → G a = []) : L.flatMap G = G n := by
  induction L with
  | nil => cases hn
  | cons a as ih =>
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    by_cases e : a = n
    · subst e
      rw [flatMap_nil fun x hx => h x (List.mem_cons_of_mem _ hx) (fun e => na (e ▸ hx)), List.append_nil]
    · rw [h a List.mem_cons_self e, List.nil_append]
      exact ih nd' ((List.mem_cons.mp hn).resolve_left (Ne.symm e))
        fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem filter_flatMap' {α β : Type} (L : List α) (G : α → List β) (P : β → Bool) :
    (L.flatMap G).filter P = L.flatMap fun a => (G a).filter P := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.filter_append, ih]

theorem filterMap_congr' {α β : Type} {F G : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, F x = G x) → l.filterMap F = l.filterMap G
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Filtering a partial map's results is the map of the filtered inputs
when the filter reads what the input determines. -/
theorem filter_filterMap' {α β : Type} {F : α → Option β} {g : β → Bool} {P : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y, F x = some y → g y = P x) →
      (l.filterMap F).filter g = (l.filter P).filterMap F
  | [], _ => rfl
  | x :: xs, h => by
    have ih := filter_filterMap' (l := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    cases e : F x with
    | none =>
      cases hp : P x <;> simp [List.filterMap_cons, List.filter_cons, e, hp, ih]
    | some y =>
      have hg := h x List.mem_cons_self y e
      cases hp : P x <;> simp [List.filterMap_cons, List.filter_cons, e, hp, hg, ih]

/-- A partial map ignores the inputs it sends nowhere. -/
theorem filterMap_filter_self {α β : Type} {F : α → Option β} {P : α → Bool}
    (h : ∀ x, P x = false → F x = none) : ∀ l : List α, l.filterMap F = (l.filter P).filterMap F
  | [] => rfl
  | x :: xs => by
    cases hp : P x
    · simp [List.filterMap_cons, List.filter_cons, hp, h x hp, filterMap_filter_self h xs]
    · simp [List.filterMap_cons, List.filter_cons, hp, filterMap_filter_self h xs]

/-- A list whose elements share one image under an injective-on-it map
has at most one element. -/
theorem length_le_one {α β : Type} {l : List α} {f : α → β} (nd : (l.map f).Nodup) {c : β}
    (all : ∀ x ∈ l, f x = c) : l.length ≤ 1 := by
  match l, nd, all with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | x :: y :: _, nd, all =>
    exfalso
    have fresh := (List.nodup_cons.mp nd).1
    exact fresh (List.mem_map.mpr ⟨y, List.mem_cons_self,
      (all y (List.mem_cons_of_mem _ List.mem_cons_self)).trans (all x List.mem_cons_self).symm⟩)

/-! ## The nominal declarations at a module and a name -/

/-- The nominal declarations `nominalsFrom` keeps of a module's list. -/
def nominal (x : FileId × DeclView) : Bool := x.2.kind == .struct || x.2.kind == .enum

/-- A nominal declaration of module `n` named `k`. -/
def KeyAt (n : ModId) (k : String) (x : ModId × FileId × DeclView) : Bool := x.1 == n && x.2.2.name == k

theorem nominalsFrom_filter {ms : List ModId} {decls : ModId → List (FileId × DeclView)} {n : ModId}
    (hn : n ∈ ms) (R : FileId × DeclView → Bool) :
    (nominalsFrom ms decls).filter (fun x => x.1 == n && R x.2) =
      (((decls n).filter nominal).filter R).map (n, ·) := by
  unfold nominalsFrom
  rw [filter_flatMap']
  refine (flatMap_single (eraseDups_nodup _ _ (Nat.le_refl _)) (List.mem_eraseDups.mpr hn) ?_).trans ?_
  · intro a _ ne
    try dsimp only
    rw [List.filter_map, List.map_eq_nil_iff]
    apply List.filter_eq_nil_iff.mpr
    intro y _
    simp [Function.comp_def, ne]
  · try dsimp only
    rw [List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun y _ => by simp [Function.comp_def])

theorem nominals_at {ms : List ModId} {decls : ModId → List (FileId × DeclView)} {n : ModId}
    (hn : n ∈ ms) (k : String) :
    (nominalsFrom ms decls).filter (KeyAt n k) =
      (((decls n).filter nominal).filter (·.2.name == k)).map (n, ·) :=
  nominalsFrom_filter hn (·.2.name == k)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

/-- Interface modules are registered. -/
theorem iface_registered (hs : SourceFormat p) (hm : m ∈ p.unitModules) {n : ModId}
    (hn : n ∈ (read p m).interfaces) : p.isRegistered n = true := by
  cases hb : p.isBundleModule m
  · obtain ⟨T, sc⟩ := scope_of hm hb
    exact sc.registered n (closure_sound p T sc.closed sc.self n (req_out hs hn).2.1)
  · obtain ⟨_, ⟨_, hmain⟩, _, _⟩ := bundle_of hm hb
    have hl := std_listed ((req_out hs hn).2.2 hb)
    exact std_registered hmain hl.1 hl.2

theorem nominal_typeName {x : FileId × DeclView} (h : nominal x = true) : x.2.kind.domain = .typeName := by
  unfold nominal at h
  cases e : x.2.kind <;> rw [e] at h <;> first | rfl | contradiction

/-- A checked module's nominal declarations of one name are at most one. -/
theorem named_unique (C : Checked pr l3 p u0) {n : ModId} (hn : n ∈ p.unitModules) (k : String) :
    (((moduleDecls p n).filter nominal).filter (·.2.name == k)).length ≤ 1 := by
  have kept : (moduleDecls p n).filter nominal = (Modules.inventory p n).filter nominal := by
    simp only [Modules.inventory, List.filter_filter]
    congr 1
    funext x
    by_cases h : nominal x = true
    · have keep : (x.2.kind != .func) = true := by
        unfold nominal at h
        cases e : x.2.kind <;> rw [e] at h <;> first | rfl | contradiction
      simp [h, keep]
    · simp [h]
  rw [kept]
  have sub : List.Sublist (((Modules.inventory p n).filter nominal).filter (·.2.name == k))
      (Modules.inventory p n) :=
    List.filter_sublist.trans List.filter_sublist
  refine length_le_one (f := fun x => Names.key x.2) (c := (k, true))
    (List.Pairwise.sublist (List.Sublist.map _ sub) (Names.keys (type6Clean C hn))) ?_
  intro x hx
  obtain ⟨hx, hname⟩ := List.mem_filter.mp hx
  have dom := nominal_typeName (List.mem_filter.mp hx).2
  simp only [Names.key, dom, eq_of_beq hname]
  all_goals rfl

/-- An interface module's nominals of a name whose declarations are all in
its interface are those its interface record declares. -/
theorem iface_block (C : Checked pr l3 p u0) (hm : m ∈ p.unitModules) {n : ModId}
    (hn : n ∈ (read p m).interfaces) {k : String}
    (cond : ∀ f d, (f, d) ∈ moduleDecls p n → d.name = k → (d.kind = .struct ∨ d.kind = .enum) →
      (f, d) ∈ interfaceDecls p n) :
    ((((p.view n.interfaceFile).decls.map (n.interfaceFile, ·)).filter nominal).filter (·.2.name == k)) =
      (((moduleDecls p n).filter nominal).filter (·.2.name == k)) := by
  have hs := C.source
  have sp := supply hs hm
  have hb := sp.plain n hn
  have kind_of : ∀ x : FileId × DeclView, nominal x = true → x.2.kind = .struct ∨ x.2.kind = .enum := by
    intro x h
    unfold nominal at h
    cases e : x.2.kind <;> rw [e] at h <;> first | exact .inl rfl | exact .inr rfl | contradiction
  -- every such declaration is in the interface record
  have at_iface : ∀ x ∈ ((moduleDecls p n).filter nominal).filter (·.2.name == k),
      x.1 = n.interfaceFile ∧ x.1 ∈ p.recordsOf n ∧ x.2 ∈ (p.view x.1).decls := by
    intro x hx
    obtain ⟨hx, hname⟩ := List.mem_filter.mp hx
    obtain ⟨hx, hnom⟩ := List.mem_filter.mp hx
    have hi := cond x.1 x.2 hx (eq_of_beq hname) (kind_of x hnom)
    rw [iface_decls hb] at hi
    have hf := (mem_moduleDecls hx).1
    exact ⟨iface_of hb hf (List.mem_filter.mp hi).2, hf, (mem_moduleDecls hx).2⟩
  by_cases hin : n.interfaceFile ∈ p.recordsOf n
  · obtain ⟨rest, hr⟩ := recordsOf_head hb hin
    have split : moduleDecls p n = (p.view n.interfaceFile).decls.map (n.interfaceFile, ·) ++
        rest.flatMap (fun f => (p.view f).decls.map (f, ·)) := by
      unfold moduleDecls
      rw [hr, List.flatMap_cons]
    have one := named_unique C (sp.unit n hn) k
    rw [split, List.filter_append, List.filter_append] at one ⊢
    generalize hX : (((p.view n.interfaceFile).decls.map (n.interfaceFile, ·)).filter nominal).filter
      (·.2.name == k) = X at one ⊢
    generalize hY : ((rest.flatMap (fun f => (p.view f).decls.map (f, ·))).filter nominal).filter
      (·.2.name == k) = Y at one ⊢
    cases Y with
    | nil => exact (List.append_nil X).symm
    | cons e es =>
      exfalso
      have heY : e ∈ ((rest.flatMap (fun f => (p.view f).decls.map (f, ·))).filter nominal).filter
          (·.2.name == k) := by rw [hY]; exact List.mem_cons_self
      have heB : e ∈ ((moduleDecls p n).filter nominal).filter (·.2.name == k) := by
        rw [split, List.filter_append, List.filter_append]
        exact List.mem_append_right _ heY
      obtain ⟨e1, _, e2⟩ := at_iface e heB
      have heX : e ∈ X := by
        rw [← hX]
        obtain ⟨hy, hname⟩ := List.mem_filter.mp heY
        obtain ⟨_, hnom⟩ := List.mem_filter.mp hy
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, hnom⟩, hname⟩
        rw [e1] at e2
        exact List.mem_map.mpr ⟨e.2, e2, by rw [← e1]⟩
      have := List.length_pos_of_mem heX
      simp only [List.length_append, List.length_cons] at one
      omega
  · have none : ((moduleDecls p n).filter nominal).filter (·.2.name == k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨e1, hf, _⟩ := at_iface x hx
      exact hin (e1 ▸ hf)
    rw [none]
    have hreg := iface_registered hs hm hn
    have hnot : (p.recordsOf n).contains n.interfaceFile = false := by
      cases hc : (p.recordsOf n).contains n.interfaceFile
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) hin
    have h := hs.interfaces n
    simp only [SourceRecord.interfaceRecorded, hreg, hnot, Bool.not_true, Bool.false_or,
      Bool.or_false, List.isEmpty_iff] at h
    rw [h]
    rfl

/-- At a `key` identity, the input's nominal declarations are the whole program's. -/
theorem triples_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {k : String} (hk : key p m (.program n k)) :
    (read p m).nominals.filter (KeyAt n k) = p.nominals.filter (KeyAt n k) := by
  have nm : n ∈ p.unitModules := by
    rcases hk with e | h
    · exact e ▸ hm
    · exact (L.selected n h.1).2
  have whole : p.nominals.filter (KeyAt n k) =
      (((moduleDecls p n).filter nominal).filter (·.2.name == k)).map (n, ·) :=
    nominals_at (decls := moduleDecls p) nm k
  have hin : n ∈ (read p m).target :: (read p m).interfaces := by
    rcases hk with e | h
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h.1
  have restricted := nominals_at (decls := fun n' =>
      if n' == (read p m).target then moduleDecls (read p m).program n'
      else ((read p m).program.view n'.interfaceFile).decls.map (n'.interfaceFile, ·)) hin k
  have target : (read p m).target = m := rfl
  rw [whole]
  refine restricted.trans ?_
  try dsimp only
  congr 1
  by_cases e : n = m
  · subst e
    simp only [target, beq_self_eq_true, ↓reduceIte]
    rw [L.own]
  · simp only [target, beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte]
    rcases hk with e' | ⟨hn, cond⟩
    · exact absurd e' e
    · rw [view_read C.source (.inr ⟨n, hn, rfl⟩)]
      exact iface_block C hm hn cond

/-! ## Rows -/

/-- The row a nominal declaration gives an inventory. -/
def rowOf3 (pr : Modules.Params) (l3 : L3Params) (q : Modules.Program) (x : ModId × FileId × DeclView) :
    Option (DeclId × Decl) :=
  match DeclId.ofRef q.stdRoot (.decl x.1 x.2.2.name) with
  | .program m' n => some (.program m' n, elaborate (NameScope.of pr l3 q x.1 x.2.1 x.2.2) x.2.2)
  | _ => none

theorem ofNominals_decls (q : Modules.Program) (ds : List (ModId × FileId × DeclView)) :
    (Inventory.ofNominals pr l3 q ds).decls = Prelude.decls ++ Host.decls ++ ds.filterMap (rowOf3 pr l3 q) := by
  unfold Inventory.ofNominals
  show _ ++ _ = _ ++ _
  congr 1

theorem ofRef_program {root : Modules.DirId} {n : ModId} {name : String} {a : ModId} {b : String}
    (h : DeclId.ofRef root (.decl n name) = .program a b) : a = n ∧ b = name := by
  unfold DeclId.ofRef at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem rowOf3_some {q : Modules.Program} {x : ModId × FileId × DeclView} {y : DeclId × Decl}
    (h : rowOf3 pr l3 q x = some y) :
    y = (.program x.1 x.2.2.name, elaborate (NameScope.of pr l3 q x.1 x.2.1 x.2.2) x.2.2) := by
  unfold rowOf3 at h
  split at h
  · rename_i a b e
    cases h
    obtain ⟨rfl, rfl⟩ := ofRef_program e
    rfl
  · cases h

theorem rows_at (q : Modules.Program) (ds : List (ModId × FileId × DeclView)) (n : ModId) (k : String) :
    (ds.filterMap (rowOf3 pr l3 q)).filter (·.1 == .program n k) =
      (ds.filter (KeyAt n k)).filterMap (rowOf3 pr l3 q) := by
  refine filter_filterMap' fun x _ y hy => ?_
  rw [rowOf3_some hy]
  exact Bool.eq_iff_iff.mpr (by simp [KeyAt])

theorem rows_program (q : Modules.Program) (ds : List (ModId × FileId × DeclView)) :
    ∀ y ∈ ds.filterMap (rowOf3 pr l3 q), ∃ n k, y.1 = .program n k := by
  intro y hy
  obtain ⟨x, _, e⟩ := List.mem_filterMap.mp hy
  rw [rowOf3_some e]
  exact ⟨_, _, rfl⟩

theorem fixed_nonprogram : ∀ x ∈ Prelude.decls ++ Host.decls, ∀ n k, x.1 ≠ .program n k := by
  have table : (Prelude.decls ++ Host.decls).all (fun x => match x.1 with
      | .program .. => false
      | _ => true) = true := by rfl
  intro x hx n k e
  have t := List.all_eq_true.mp table x hx
  rw [e] at t
  first | cases t | simp at t

/-- The fixed rows' fields name no program identity. -/
theorem fixed_known : ∀ x ∈ Prelude.decls ++ Host.decls, ∀ f ∈ x.2.allFields, Known (key p m) f.ty := by
  have table : (Prelude.decls ++ Host.decls).all (fun x => x.2.allFields.all fun f =>
      f.ty.namedIn.all fun y => match y.1 with
        | .program .. => false
        | _ => true) = true := by rfl
  intro x hx f hf id hid
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hid
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table x hx) f hf) y hy
  cases e : y.1 with
  | program n k =>
    rw [e] at t
    first | cases t | simp at t
  | prelude _ => trivial
  | host _ => trivial

/-- A whole-program nominal at a `key` identity is retained. -/
theorem key_retained (L : Lookups pr l3 p m) {n : ModId} {k : String} (hk : key p m (.program n k))
    {x : ModId × FileId × DeclView} (hx : x ∈ p.nominals.filter (KeyAt n k)) :
    x.1 = n ∧ x.2.2.name = k ∧ retained p m n x.2.1 x.2.2 := by
  obtain ⟨hmem, hkey⟩ := List.mem_filter.mp hx
  simp only [KeyAt, Bool.and_eq_true, beq_iff_eq] at hkey
  obtain ⟨n', f, d⟩ := x
  obtain ⟨rfl, rfl⟩ := hkey
  obtain ⟨_, mem, kind⟩ := PartTypes.nominal_source.mp hmem
  refine ⟨rfl, rfl, ?_⟩
  rcases hk with e | ⟨hn, cond⟩
  · subst e
    exact own_retained mem
  · exact .inr ⟨hn, cond f d mem rfl kind⟩

/-- A retained struct or enum elaborates alike in both programs. -/
theorem elaborate_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    elaborate (NameScope.of pr l3 (read p m).program n f d) d = elaborate (NameScope.of pr l3 p n f d) d := by
  have fe := (E.scopes n f d h).2.2.2.1
  have kinds : (paramHeads (NameScope.of pr l3 (read p m).program n f d) d.header.generics).map ParamHead.kind =
      (paramHeads (NameScope.of pr l3 p n f d) d.header.generics).map ParamHead.kind :=
    (header_eq (NameScope.of pr l3 (read p m).program n f d)).trans
      ((congrArg (List.map kindOf) (params_eq C L E h)).trans (header_eq (NameScope.of pr l3 p n f d)).symm)
  unfold elaborate boundsOf
  rw [params_eq C L E h, kinds]
  try dsimp only
  congr 1
  all_goals first
    | exact List.map_congr_left fun x hx => by
        rw [elabTy!_declared, elabTy!_declared, fe x (List.mem_filter.mp hx).1]
    | exact List.map_congr_left fun v _ => by
        congr 1
        exact List.map_congr_left fun x hx => by
          rw [elabTy!_declared, elabTy!_declared, fe x (List.mem_filter.mp hx).1]

theorem input_decls (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) :
    ((read p m).inventory pr l3).decls =
      Prelude.decls ++ Host.decls ++ (read p m).nominals.filterMap (rowOf3 pr l3 (read p m).program) :=
  ofNominals_decls _ _

theorem whole_decls (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    (Inventory.ofProgram pr l3 p).decls = Prelude.decls ++ Host.decls ++ p.nominals.filterMap (rowOf3 pr l3 p) :=
  ofNominals_decls _ _

theorem rows_nonprogram (q : Modules.Program) (ds : List (ModId × FileId × DeclView)) {i : DeclId}
    (hi : ∀ n k, i ≠ .program n k) : (ds.filterMap (rowOf3 pr l3 q)).filter (·.1 == i) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro y hy he
  obtain ⟨n, k, e⟩ := rows_program q ds y hy
  exact hi n k ((eq_of_beq he).symm.trans e)

/-- Both inventories give a `key` identity the same rows. -/
theorem rows_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) (i : DeclId) (hi : key p m i) :
    ((read p m).inventory pr l3).decls.filter (·.1 == i) = (Inventory.ofProgram pr l3 p).decls.filter (·.1 == i) := by
  simp only [input_decls, whole_decls, List.filter_append]
  congr 1
  cases i with
  | program n k =>
    rw [rows_at, rows_at, triples_agree C L hm hi]
    apply filterMap_congr'
    intro x hx
    obtain ⟨e1, e2, hret⟩ := key_retained L hi hx
    obtain ⟨n', f, d⟩ := x
    dsimp only at e1 e2 hret
    subst e1
    unfold rowOf3
    rw [stdRoot_read]
    try dsimp only
    rw [elaborate_eq C L E hret]
  | prelude _ =>
    rw [rows_nonprogram _ _ (fun _ _ e => by cases e), rows_nonprogram _ _ (fun _ _ e => by cases e)]
  | host _ =>
    rw [rows_nonprogram _ _ (fun _ _ e => by cases e), rows_nonprogram _ _ (fun _ _ e => by cases e)]

private theorem find?_filter {l : List (DeclId × Decl)} (i : DeclId) :
    l.find? (·.1 == i) = (l.filter (·.1 == i)).head? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.1 = i
    · simp [List.find?_cons, List.filter_cons, e]
    · simpa [List.find?_cons, List.filter_cons, e] using ih

theorem find_eq {a b : Inventory} {i : DeclId} (h : a.decls.filter (·.1 == i) = b.decls.filter (·.1 == i)) :
    a.find? i = b.find? i := by
  unfold Inventory.find?
  rw [find?_filter, find?_filter, h]

/-- The fields of a `key` identity's row name only `key` identities. -/
theorem fields_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) (i : DeclId) (hi : key p m i) (d : Decl)
    (found : ((read p m).inventory pr l3).find? i = some d) : ∀ f ∈ d.allFields, Known (key p m) f.ty := by
  rw [find_eq (rows_agree C L E hm i hi)] at found
  unfold Inventory.find? at found
  obtain ⟨⟨i', d'⟩, hfind, e⟩ := Option.map_eq_some_iff.mp found
  cases e
  have mem := List.mem_of_find?_eq_some hfind
  have t := List.find?_some hfind
  have same : i' = i := by simpa using t
  subst same
  rw [whole_decls] at mem
  rcases List.mem_append.mp mem with fixed | own
  · exact fixed_known _ fixed
  · obtain ⟨x, hx, row⟩ := List.mem_filterMap.mp own
    have e := rowOf3_some row
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hx' : x ∈ p.nominals.filter (KeyAt x.1 x.2.2.name) :=
      List.mem_filter.mpr ⟨hx, by simp [KeyAt]⟩
    obtain ⟨_, _, hret⟩ := key_retained L hi hx'
    intro f hf
    obtain ⟨fv, hfv, ef⟩ := elaborate_field hf
    rw [ef]
    exact bang_written C L hret (InputTyping.fieldMem hfv)

/-- The rows of both inventories agree on `key`, which is closed under their fields. -/
theorem tableAgree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) :
    ModuleTables.Agree ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) (key p m) where
  rows := rows_agree C L E hm
  option := trivial
  fields := fields_known C L E hm

/-! ## Const items and starts -/

/-- The const items of the module's own interface or of an interface module
name only `key` identities. -/
theorem constItems_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    {n : ModId} (hn : n = m ∨ n ∈ (read p m).interfaces) (other : ModId → ConstEnv) :
    ∀ c ∈ (constProgramWith pr l3 p n (interfaceDecls p n) other).items, Known (key p m) c.ty := by
  intro c hc
  simp only [constProgramWith] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨f, d⟩, hfd, e⟩ := List.mem_filterMap.mp hc0
  obtain ⟨⟨v, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp e
  have mem := (List.mem_filter.mp hfd).1
  have hret : retained p m n f d := by
    rcases hn with rfl | hn
    · exact own_retained (inventory_decls (List.mem_filter.mp mem).1)
    · exact .inr ⟨hn, mem⟩
  exact (const_ty C L E hret).2

/-- A nominal declaration of module `n`. -/
def ModAt (n : ModId) (x : ModId × FileId × DeclView) : Bool := x.1 == n

theorem nominals_mod {ms : List ModId} {decls : ModId → List (FileId × DeclView)} {n : ModId}
    (hn : n ∈ ms) : (nominalsFrom ms decls).filter (ModAt n) = ((decls n).filter nominal).map (n, ·) := by
  have h := nominalsFrom_filter (decls := decls) hn (fun _ => true)
  refine (List.filter_congr (fun x _ => ?_)).trans (h.trans ?_)
  · simp [ModAt]
  · rw [List.filter_eq_self.mpr fun _ _ => rfl]

theorem starts_filter (inv : Inventory) (m : ModId) :
    ∀ ds : List (ModId × FileId × DeclView),
      LayoutReports.starts inv ds m = LayoutReports.starts inv (ds.filter (ModAt m)) m
  | [] => rfl
  | ⟨n, f, d⟩ :: xs => by
    have ih := starts_filter inv m xs
    unfold LayoutReports.starts at ih ⊢
    by_cases e : (m == n) = true
    · have e' : ModAt m (n, f, d) = true := by
        unfold ModAt
        rw [eq_of_beq e]
        exact beq_self_eq_true n
      rw [List.filter_cons_of_pos e', List.filterMap_cons, List.filterMap_cons, ih]
    · have e' : ¬ ModAt m (n, f, d) = true := by
        unfold ModAt
        intro h
        have h' : n = m := eq_of_beq h
        exact e (by rw [h']; exact beq_self_eq_true m)
      rw [List.filter_cons_of_neg e', List.filterMap_cons, ih]
      simp only [e, Bool.false_eq_true, ↓reduceIte]

/-- TYPE-2 starts from the module's own declarations in the same order,
with the same rows. -/
theorem starts_eq (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (E : Expansions pr l3 p m)
    (hm : m ∈ p.unitModules) :
    LayoutReports.starts ((read p m).inventory pr l3) (read p m).nominals m =
      LayoutReports.starts (Inventory.ofProgram pr l3 p) p.nominals m := by
  have hin : m ∈ (read p m).target :: (read p m).interfaces := List.mem_cons_self
  have rs : (read p m).nominals.filter (ModAt m) = ((moduleDecls p m).filter nominal).map (m, ·) := by
    refine (nominals_mod (decls := fun n' =>
      if n' == (read p m).target then moduleDecls (read p m).program n'
      else ((read p m).program.view n'.interfaceFile).decls.map (n'.interfaceFile, ·)) hin).trans ?_
    have target : (read p m).target = m := rfl
    try dsimp only
    simp only [target, beq_self_eq_true, ↓reduceIte]
    rw [L.own]
  have ws : p.nominals.filter (ModAt m) = ((moduleDecls p m).filter nominal).map (m, ·) :=
    nominals_mod (decls := moduleDecls p) hm
  have fe : ∀ k, ((read p m).inventory pr l3).find? (.program m k) =
      (Inventory.ofProgram pr l3 p).find? (.program m k) :=
    fun k => find_eq (rows_agree C L E hm _ (Or.inl rfl))
  rw [starts_filter _ _ (read p m).nominals, starts_filter _ _ p.nominals, rs, ws]
  unfold LayoutReports.starts
  apply filterMap_congr'
  rintro ⟨n, f, d⟩ _
  try dsimp only
  by_cases h : (m == n) = true
  · rw [ite_eq_left h, ite_eq_left h, ← eq_of_beq h, fe]
  · rw [ite_eq_right h, ite_eq_right h]

end Kernel.L3.ModuleInput
