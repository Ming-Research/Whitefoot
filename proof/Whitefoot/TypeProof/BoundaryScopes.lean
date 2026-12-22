import Whitefoot.TypeProof.BoundaryNames

/-! # The scopes of an interface declaration and of its definition (#1671)

The definition's scope and the scope of the interface declaration MOD-15
compares with it read related tokens alike. `InterfaceTermsApart` keeps a type
name of one and a const term of the other apart, `InterfaceHeadsAgree` gives
two related heads one group, one parameter list and one introduction, and
`InterfaceConstsAgree` gives two related const arguments one answer to the
question `slotQuestion` asks at literals.

Only the lemmas on names read an identity: those of `BoundaryNames.lean` and
`Side.fnImage` here. The others read what these give. -/

namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Generic Target WTok TyW NTok STok CTerm ConstW)

/-! ## Relations read the other way -/

section Symmetry

variable {res₁ res₂ : Modules.Path → String} {g₁ g₂ : List String}

theorem StokRel.symm {a b : STok} (h : StokRel res₁ g₁ res₂ g₂ a b) : StokRel res₂ g₂ res₁ g₁ b a := by
  cases h with
  | lit s => exact .lit s
  | binder ha hb e => exact .binder hb ha e.symm
  | path e => exact .path e.symm

theorem OpRel.symm {a b : Option (String × String × CTerm)} (h : OpRel res₁ g₁ res₂ g₂ a b) :
    OpRel res₂ g₂ res₁ g₁ b a := by
  cases h with
  | none => exact .none
  | some h => exact .some h.symm

theorem TokRel.symm {a b : WTok} (h : TokRel res₁ g₁ res₂ g₂ a b) : TokRel res₂ g₂ res₁ g₁ b a := by
  cases h with
  | prim kw => exact .prim kw
  | name h => exact .name h.symm
  | const l o => exact .const l.symm o.symm
  | fnArg e => exact .fnArg e.symm
  | run => exact .run
  | nameConst h => exact .constName h.symm
  | constName h => exact .nameConst h.symm

theorem items_symm {xs ys : List TyW} (h : Pointwise (Pointwise (TokRel res₁ g₁ res₂ g₂)) xs ys) :
    Pointwise (Pointwise (TokRel res₂ g₂ res₁ g₁)) ys xs :=
  (pointwise_flip h).imp_mem fun _ _ _ _ inner => (pointwise_flip inner).imp_mem fun _ _ _ _ r => r.symm

end Symmetry

theorem HeadersAgree.symm {sc₁ sc₂ : NameScope} (H : HeadersAgree sc₁ sc₂) : HeadersAgree sc₂ sc₁ :=
  ⟨H.length.symm, fun i g₂ g₁ h₂ h₁ =>
    ⟨(H.position i g₁ g₂ h₁ h₂).1.symm, fun k =>
      ⟨((H.position i g₁ g₂ h₁ h₂).2 ((H.position i g₁ g₂ h₁ h₂).1.trans k)).1.symm,
        ((H.position i g₁ g₂ h₁ h₂).2 ((H.position i g₁ g₂ h₁ h₂).1.trans k)).2.symm⟩⟩⟩

/-! ## Functions -/

/-- A function argument's name whose lookup finds an ordinary function. -/
def FnRead (sc : NameScope) (pt : Point) (q : Modules.Path) : Prop :=
  ∃ s t c, lookup sc (fnArgUse q pt s) = .ok (.target t c)

section Functions

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

/-- TYPE-6 condition 3 on a function of the module: PRE-1 declares no
function of its spelling. -/
theorem Side.callable_free (S : Side pr l3 p m f d) {e : DeclView} (vis : e ∈ Modules.visibleDecls p m f)
    (func : e.kind = .func) : DeclClass.function ∉ prelClasses pr l3 e.name := by
  intro mem
  obtain ⟨g, inv⟩ := visible_inventory S.record vis
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_map.mpr ⟨_, inv, rfl⟩ :
    e ∈ (Modules.inventory p m).map (·.2))
  have clean := S.inventory
  unfold type6Inventory at clean
  try dsimp only at clean
  have top := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).1 (i, e) (indexed_iff.mpr hi)
  try dsimp only at top
  unfold topCondition at top
  try dsimp only at top
  split at top
  · cases top
  split at top
  · cases top
  rename_i none3
  have := preludeConflicts_nil none3 .function (by rw [func]; exact List.mem_cons_self) .function mem
  exact absurd this (by decide)

theorem lookupIn_visible {nm : String} {dom : Modules.Domain} {e : DeclView}
    (h : Modules.lookupIn p m f m nm dom = some e) : e ∈ Modules.visibleDecls p m f := by
  unfold Modules.lookupIn at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  exact List.mem_of_find?_eq_some h

/-- What a function argument's name that finds an ordinary function is,
beside its identity. -/
inductive FnImage (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView)
    (pt : Point) (q : Modules.Path) : String → Prop
  | decl (k : ModId) (nm id : String) (e : DeclView) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s) = .ok (.target (.decl (.decl k nm) e) c)) →
      Modules.lookupIn p m f k nm .callable = some e → e.kind = .func →
      id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m) →
      FnImage pr l3 p m f d pt q id
  | prel (nm id : String) (dm : Modules.Domain) :
      (∀ s, ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s) = .ok (.target (.prelude nm dm) c)) →
      .function ∈ prelClasses pr l3 nm →
      id = "prelude::" ++ nm ∨ (id = Modules.declarationKey m nm ∧ Modules.isTypeId nm = true) →
      FnImage pr l3 p m f d pt q id

/-- The identity of a name that finds one of PRE-1's functions. It is the
key of a type of the module where that type has the function's spelling,
which only a `Params` with an uppercase function allows. -/
theorem Side.prelude_identity (S : Side pr l3 p m f d) {q : Modules.Path} {nm : String} {dom dm : Modules.Domain}
    (h : Modules.resolvePath pr p m f dom q = some (.prelude nm dm)) (cls : .function ∈ prelClasses pr l3 nm) :
    Modules.identity pr p m f q = "prelude::" ++ nm ∨
      (Modules.identity pr p m f q = Modules.declarationKey m nm ∧ Modules.isTypeId nm = true) := by
  obtain ⟨root, name⟩ := resolvePath_prelude h
  obtain ⟨last, -, free, -, -⟩ := resolveName_prelude name
  have at' (dom : Modules.Domain) : Modules.resolvePath pr p m f dom q = Modules.resolveName pr p m f dom nm := by
    unfold Modules.resolvePath
    rw [root, ← last]
    all_goals rfl
  rw [← last] at free
  have callable : Modules.resolveName pr p m f .callable nm = some (.prelude nm .callable) := by
    unfold Modules.resolveName
    rw [free]
    dsimp only
    cases hv : (Modules.visibleDecls p m f).find? (fun e => e.name == nm && e.kind.domain == .callable) with
    | some e =>
      exfalso
      have at₁ := List.find?_some hv
      simp only [Bool.and_eq_true, beq_iff_eq] at at₁
      have func : e.kind = .func := by
        have := domain_of_beq at₁.2
        revert this
        cases e.kind <;> decide
      exact S.callable_free (List.mem_of_find?_eq_some hv) func (by rw [at₁.1]; exact cls)
    | none =>
      dsimp only
      rw [(prelClasses_lexical cls rfl).2]
      all_goals rfl
  unfold Modules.identity
  simp only [at']
  cases ty : Modules.resolveName pr p m f .typeName nm with
  | none =>
    left
    simp only [List.findSome?, ty, callable]
    rfl
  | some t =>
    simp only [List.findSome?, ty]
    unfold Modules.resolveName at ty
    rw [free] at ty
    dsimp only at ty
    split at ty
    · rename_i e hv
      cases ty
      right
      refine ⟨rfl, ?_⟩
      have at₁ := List.find?_some hv
      simp only [Bool.and_eq_true, beq_iff_eq] at at₁
      obtain ⟨g, hg⟩ := visible_member (List.mem_of_find?_eq_some hv)
      rw [← at₁.1]
      exact (member_kind S.source hg).mpr (domain_of_beq at₁.2)
    · split at ty
      · cases ty
        exact .inl rfl
      · cases ty

theorem Side.fnImage (S : Side pr l3 p m f d) {pt : Point} {q : Modules.Path}
    (h : FnRead (NameScope.of pr l3 p m f d) pt q) :
    FnImage pr l3 p m f d pt q (Modules.identity pr p m f q) := by
  obtain ⟨s, t, c, get⟩ := h
  have get' : ∀ s', ∃ c, lookup (NameScope.of pr l3 p m f d) (fnArgUse q pt s') = .ok (.target t c) :=
    fun _ => ⟨c, get⟩
  obtain ⟨⟨md, _, res⟩, cls, adm⟩ := lexical_source (by rfl) get
  have res' : Modules.resolvePath pr p m f md q = some t := res
  have adm' : c = .function ∨ c = .fnParam := by simpa [fnArgUse] using adm
  cases t with
  | module k => cases cls
  | variant r e v =>
    have : c = .enumVariant := List.mem_singleton.mp cls
    subst this
    rcases adm' with e | e <;> cases e
  | decl r e =>
    obtain ⟨k, nm, rfl, hit⟩ := resolvePath_found res'
    have cls' : c ∈ kindClasses e.kind := cls
    have func : e.kind = .func := by
      rcases adm' with x | x <;> subst x <;> revert cls' <;> cases e.kind <;> decide
    have dom : md = .callable := by
      have := lookupIn_domain hit
      rw [func] at this
      exact this.symm
    subst dom
    exact .decl k nm _ e get' hit func (S.lower_identity res' (.inl rfl))
  | prelude nm dm =>
    have cls' : c ∈ prelClasses pr l3 nm := cls
    have lex : c.domain = .lexical := by rcases adm' with x | x <;> subst x <;> rfl
    have fn := (prelClasses_lexical cls' lex).1
    subst fn
    exact .prel nm _ dm get' cls' (S.prelude_identity res' cls')

/-- A function argument with arguments of its own selects an ordinary
function. -/
theorem fnRead_of_selected {sc : NameScope} {pt : Point} {s : Modules.Site} {q : Modules.Path} {items : List TyW}
    (h : ArgumentExpansion.Selected sc q pt s [] items) (ne : items ≠ []) : FnRead sc pt q := by
  obtain ⟨t, target, takes⟩ := h
  cases args : t.takesArguments sc with
  | false => exact absurd (takes args) ne
  | true =>
    unfold fnArgTarget at target
    dsimp only at target
    split at target
    · repeat' split at target
      all_goals first
        | (cases target; cases args; done)
        | (cases target; done)
    · repeat' split at target
      all_goals first
        | (cases target; cases args; done)
        | (cases target; done)
    · have ordinary : ordinaryFnArgTarget sc q pt s = .ok t := target
      unfold ordinaryFnArgTarget at ordinary
      cases hit : lookup sc (fnArgUse q pt s) with
      | error miss => rw [hit] at ordinary; cases ordinary
      | ok x =>
        cases x with
        | target t c => exact ⟨s, t, c, hit⟩
        | «local» l =>
          rw [hit] at ordinary
          dsimp only at ordinary
          split at ordinary
          · cases ordinary
            cases args
          · cases ordinary

theorem functions_agree {f₁ f₂ : FileId} {d₁ d₂ : DeclView} (S₁ : Side pr l3 p m f₁ d₁)
    (S₂ : Side pr l3 p m f₂ d₂) {pt₁ pt₂ : Point} {q₁ q₂ : Modules.Path}
    (r₁ : FnRead (NameScope.of pr l3 p m f₁ d₁) pt₁ q₁) (r₂ : FnRead (NameScope.of pr l3 p m f₂ d₂) pt₂ q₂)
    (same : Modules.identity pr p m f₁ q₁ = Modules.identity pr p m f₂ q₂) (s₁ s₂ : Modules.Site) :
    functionParams (NameScope.of pr l3 p m f₁ d₁) (fnArgUse q₁ pt₁ s₁) =
      functionParams (NameScope.of pr l3 p m f₂ d₂) (fnArgUse q₂ pt₂ s₂) := by
  have a := S₁.fnImage r₁
  have b := S₂.fnImage r₂
  rw [← same] at b
  generalize Modules.identity pr p m f₁ q₁ = id at a b
  have lower {f : FileId} {k nm} {e : DeclView} (hit : Modules.lookupIn p m f k nm .callable = some e) :
      Modules.isTypeId nm = false := by
    cases x : Modules.isTypeId nm
    · rfl
    · cases (lookupIn_kind S₁.source hit).mp x
  have cross {f : FileId} {d : DeclView} (S : Side pr l3 p m f d) {k nm nm' id} {e : DeclView}
      (hit : Modules.lookupIn p m f k nm .callable = some e) (func : e.kind = .func)
      (cls : .function ∈ prelClasses pr l3 nm')
      (h : id = Modules.declarationKey k nm ∨ (id = "prelude::" ++ nm ∧ k = m))
      (h' : id = "prelude::" ++ nm' ∨ (id = Modules.declarationKey m nm' ∧ Modules.isTypeId nm' = true)) :
      False := by
    rcases h with x | ⟨x, own⟩ <;> rcases h' with y | ⟨y, up⟩ <;> have e' := x.symm.trans y
    · exact decl_ne_prelude _ _ _ e'
    · have := (Names.key_injective e').2
      rw [← this, lower hit] at up
      cases up
    · have := prelude_inj e'
      subst this own
      have name := lookupIn_name hit
      subst name
      exact S.callable_free (lookupIn_visible hit) func cls
    · exact decl_ne_prelude _ _ _ e'.symm
  cases a with
  | decl k nm _ e get hit func hid =>
    cases b with
    | decl k' nm' _ e' get' hit' _ hid' =>
      have key : k = k' ∧ nm = nm' := by
        rcases hid with x | ⟨x, own⟩ <;> rcases hid' with y | ⟨y, own'⟩ <;> have e' := x.symm.trans y
        · exact Names.key_injective e'
        · exact absurd e' (decl_ne_prelude _ _ _)
        · exact absurd e'.symm (decl_ne_prelude _ _ _)
        · exact ⟨own.trans own'.symm, prelude_inj e'⟩
      obtain ⟨rfl, rfl⟩ := key
      have eq := lookupIn_unique S₁.once S₁.record S₂.record hit hit'
      subst eq
      obtain ⟨_, g₁⟩ := get s₁
      obtain ⟨_, g₂⟩ := get' s₂
      unfold functionParams
      rw [g₁, g₂]
      all_goals rfl
    | prel nm' _ dm get' cls hid' => exact (cross S₁ hit func cls hid hid').elim
  | prel nm _ dm get cls hid =>
    cases b with
    | decl k' nm' _ e' get' hit' func hid' => exact (cross S₂ hit' func cls hid' hid).elim
    | prel nm' _ dm' get' cls' hid' =>
      have key : nm = nm' := by
        rcases hid with x | ⟨x, _⟩ <;> rcases hid' with y | ⟨y, _⟩ <;> have e' := x.symm.trans y
        · exact prelude_inj e'
        · exact absurd e'.symm (decl_ne_prelude _ _ _)
        · exact absurd e' (decl_ne_prelude _ _ _)
        · exact (Names.key_injective e').2
      subst key
      obtain ⟨_, g₁⟩ := get s₁
      obtain ⟨_, g₂⟩ := get' s₂
      unfold functionParams
      rw [g₁, g₂]
      all_goals rfl

end Functions

/-! ## The positions of a header's names -/

theorem indexOf_get {n : String} : ∀ {xs : List String}, n ∈ xs → xs[Modules.indexOf n xs]? = some n
  | [], h => by cases h
  | x :: xs, h => by
    by_cases e : x = n
    · subst e
      simp [Modules.indexOf]
    · have tail : n ∈ xs := by
        rcases List.mem_cons.mp h with y | y
        · exact absurd y.symm e
        · exact y
      simp [Modules.indexOf, e, indexOf_get tail]

theorem indexOf_le {n : String} : ∀ {xs : List String} {i : Nat}, xs[i]? = some n → Modules.indexOf n xs ≤ i
  | [], i, h => by simp at h
  | x :: xs, i, h => by
    by_cases e : x = n
    · simp [Modules.indexOf, e]
    · cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        exact absurd (Option.some.inj h) e
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        have := indexOf_le h
        simp [Modules.indexOf, e]
        exact this

theorem pointwise_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, Pointwise R l l
  | [] => .nil
  | a :: l => .cons (h a) (pointwise_refl h l)

/-- A header's names and its local declarations have one order. -/
theorem tags_locals (site : Modules.Site) (gs : List Generic) :
    Pointwise (fun (e : String × Option Bool) l => ∀ v, e.2 = some v →
        l = headerLocal site e.1 (if v then .typeName else .value) (if v then .typeParam else .constParam))
      (headerTags gs) (gs.flatMap (headerLocals site)) := by
  unfold headerTags
  refine (pointwise_refl (R := Eq) (fun _ => rfl) gs).flatMap ?_
  rintro g _ rfl
  unfold headerTag headerLocals
  cases hi : g.kind == "interface" with
  | true =>
    simp only [↓reduceIte]
    refine (pointwise_refl (R := Eq) (fun _ => rfl) g.binders).map ?_
    rintro b _ rfl v hv
    have hv' := Option.some.inj hv
    dsimp only
    rw [← hv']
    cases t : Modules.isTypeId b <;> simp [Modules.groupBinder, t]
  | false =>
    cases hf : g.kind == "fn" with
    | true =>
      have hc : (g.kind == "const") = false := by
        rw [eq_of_beq hf]
        decide
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .cons (fun v hv => by cases hv) .nil
    | false =>
      cases hc : g.kind == "const" with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .cons (fun v hv => by cases hv; rfl) .nil
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .cons (fun v hv => by cases hv; rfl) .nil

section Positions

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}

/-- A header's type and const binders are distinct: TYPE-6 condition 4. -/
theorem Side.name_index (S : Side pr l3 p m f d) {i : Nat} {n : String} (h : (typeGens d.header)[i]? = some n)
    (ne : n ≠ "") : Modules.indexOf n (typeGens d.header) = i := by
  have mem : n ∈ typeGens d.header := List.mem_of_getElem? h
  have first := S.name_at mem ne
  have here : (headerTags d.header.generics)[i]? = some (n, some (Modules.isTypeId n)) := by
    rw [typeGens_tags, List.getElem?_map] at h
    obtain ⟨⟨a, v⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
    dsimp only at e
    subst e
    have t := S.tags _ (List.mem_of_getElem? hv)
    cases v with
    | none => exact absurd (t.1 rfl) ne
    | some v =>
      have := t.2 v rfl
      dsimp only at this
      rw [hv, this]
  have le := indexOf_le h
  generalize Modules.indexOf n (typeGens d.header) = j at first le ⊢
  rcases Nat.lt_or_ge j i with lt | ge
  · exfalso
    obtain ⟨rest, all⟩ := localDecls_prefix d
    obtain ⟨x, hx, ex⟩ := (tags_locals d.site d.header.generics).getElem? first
    obtain ⟨y, hy, ey⟩ := (tags_locals d.site d.header.generics).getElem? here
    have same : x = y := (ex _ rfl).trans (ey _ rfl).symm
    subst same
    have form := ex _ rfl
    have loc {k : Nat} (hk : (d.header.generics.flatMap (headerLocals d.site))[k]? = some x) :
        (localsOf d)[k]? = some (Modules.LocalName.decl x) := by
      unfold localsOf
      rw [all, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]
      rfl
    have cond : localCondition pr l3 d.stmts ((Modules.inventory p m).map (·.2)) (localsOf d) i
        (Modules.LocalName.decl x) = none := by
      have := List.filterMap_eq_nil_iff.mp
        (List.append_eq_nil_iff.mp (local_faults_nil S.inventory S.listed)).2 (i, _) (indexed_iff.mpr (loc hy))
      simpa using this
    have none := redeclared_none cond
    have earlier : Modules.LocalName.decl x ∈ (localsOf d).take i := by
      rw [List.mem_iff_getElem?]
      exact ⟨j, by rw [List.getElem?_take_of_lt lt]; exact loc hx⟩
    apply List.find?_eq_none.mp none _ earlier
    obtain ⟨scope, cls, _⟩ := decl_header (l := x) (by rw [form]; rfl)
    have sort : x.sort = if Modules.isTypeId n then .typeParam else .constParam := by rw [form]; rfl
    rw [scope, cls, sort]
    simp only [beq_self_eq_true, Bool.true_and]
    cases Modules.isTypeId n <;> decide
  · omega

end Positions

theorem flat_at {α β : Type} (f : α → List β) : ∀ (gs : List α) (i : Nat) {g : α}, gs[i]? = some g →
    ∀ j, j < (f g).length → (gs.flatMap f)[((gs.take i).flatMap f).length + j]? = (f g)[j]?
  | [], i, g, h, _, _ => by simp at h
  | x :: gs, 0, g, h, j, lt => by
    rw [List.getElem?_cons_zero] at h
    cases h
    rw [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.flatMap_cons,
      List.getElem?_append_left lt]
  | x :: gs, i + 1, g, h, j, lt => by
    rw [List.getElem?_cons_succ] at h
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
      List.getElem?_append_right (by omega)]
    have idx : (f x).length + ((gs.take i).flatMap f).length + j - (f x).length =
        ((gs.take i).flatMap f).length + j := by omega
    rw [idx]
    exact flat_at f gs i h j lt

theorem flat_offset {α β γ : Type} {f : α → List γ} {g : β → List γ} {l₁ : List α} {l₂ : List β}
    (h : Pointwise (fun a b => (f a).length = (g b).length) l₁ l₂) :
    ∀ i, ((l₁.take i).flatMap f).length = ((l₂.take i).flatMap g).length := by
  induction h with
  | nil => intro i; simp
  | cons r _ ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons, List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, List.length_append,
        List.length_append, r, ih]

/-! ## Introductions -/

/-- One generic's part of `typeGens`. -/
def genericNames (g : Generic) : List String :=
  if g.kind == "interface" then g.binders else if g.kind == "fn" then [""] else [g.name]

theorem typeGens_eq (s : Modules.Sig) : typeGens s = s.generics.flatMap genericNames := rfl

theorem genericNames_interface {g : Generic} (h : g.kind = "interface") : genericNames g = g.binders := by
  simp [genericNames, h]

/-- An item that writes one of `g₁`'s binders alone is one that writes a
binder of `g₂` at the same position alone. -/
def NameLink (g₁ g₂ : List String) (w₁ w₂ : TyW) : Prop :=
  ∀ b ∈ g₁, itemName w₁ = some b →
    ∃ b' ∈ g₂, itemName w₂ = some b' ∧ Modules.indexOf b g₁ = Modules.indexOf b' g₂

theorem nameTok_single {g : List String} {q : Modules.Path} {k : Nat} {x : String}
    (h : Modules.nameTok g q k = .binder x) : q.single? = some x := by
  unfold Modules.nameTok at h
  split at h
  · rename_i eq
    split at h
    · cases h
      exact eq
    · cases h
  · cases h

theorem termStok_single {g : List String} {t : CTerm} {x : String} (h : termStok g t = .binder x) :
    t = .name x := by
  cases t with
  | num n =>
    change STok.lit _ = STok.binder x at h
    cases h
  | name s =>
    simp only [termStok] at h
    split at h
    · cases h
      rfl
    · cases h

theorem StokRel.of_binder {res₁ res₂ : Modules.Path → String} {g₁ g₂ : List String} {b : String} {t : STok}
    (h : StokRel res₁ g₁ res₂ g₂ (.binder b) t) :
    ∃ b' ∈ g₂, t = .binder b' ∧ Modules.indexOf b g₁ = Modules.indexOf b' g₂ := by
  cases h with
  | binder _ hb e => exact ⟨_, hb, rfl, e⟩

theorem name_link {res₁ res₂ : Modules.Path → String} {g₁ g₂ : List String} {w₁ w₂ : TyW}
    (h : Pointwise (TokRel res₁ g₁ res₂ g₂) w₁ w₂) : NameLink g₁ g₂ w₁ w₂ := by
  intro b hb hn
  unfold itemName at hn
  split at hn
  · rename_i q
    have tok : Modules.nameTok g₁ q 0 = .binder b := by
      simp [Modules.nameTok, hn, hb]
    cases h with
    | cons r tail =>
      cases tail
      cases r with
      | name r =>
        rw [tok] at r
        obtain ⟨b', hb', e, idx⟩ := r.of_binder
        exact ⟨b', hb', nameTok_single e, idx⟩
      | nameConst r =>
        rw [tok] at r
        obtain ⟨b', hb', e, idx⟩ := r.of_binder
        have := termStok_single e
        cases this
        exact ⟨_, hb', rfl, idx⟩
  · rename_i s
    have hs : s = b := Option.some.inj hn
    subst hs
    have tok : termStok g₁ (.name s) = .binder s := by
      simp [termStok, hb]
    cases h with
    | cons r tail =>
      cases tail
      cases r with
      | const left op =>
        rename_i c
        obtain ⟨l, o⟩ := c
        have left' : StokRel res₁ g₁ res₂ g₂ (termStok g₁ (.name s)) (termStok g₂ l) := left
        rw [tok] at left'
        obtain ⟨b', hb', e, idx⟩ := left'.of_binder
        have := termStok_single e
        subst this
        have op' : OpRel res₁ g₁ res₂ g₂ none o := op
        cases op'
        exact ⟨b', hb', rfl, idx⟩
      | constName r =>
        rw [tok] at r
        obtain ⟨b', hb', e, idx⟩ := r.of_binder
        exact ⟨b', hb', nameTok_single e, idx⟩
  · cases hn

section Introductions

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {d₁ d₂ : DeclView}

theorem interface_binder (S : Side pr l3 p m f₁ d₁) {g : Generic} (mem : g ∈ d₁.header.generics)
    (k : g.kind = "interface") : ∀ b ∈ g.binders, b ≠ "" := by
  rcases generic_token (generic_shape S.shape S.func mem) with ⟨k', _⟩ | ⟨k', _⟩ | ⟨k', _⟩ | ⟨_, h⟩
  · rw [k] at k'; exact absurd k' (by decide)
  · rw [k] at k'; exact absurd k' (by decide)
  · rw [k] at k'; exact absurd k' (by decide)
  · exact h

/-- Items that write an introduction's binders in order are related to items
that write the binders of the introduction at its position. -/
theorem binders_match (S₁ : Side pr l3 p m f₁ d₁) (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁)
      (NameScope.of pr l3 p m f₂ d₂)) {i : Nat} {g₁ g₂ : Generic} (h₁ : d₁.header.generics[i]? = some g₁)
    (h₂ : d₂.header.generics[i]? = some g₂) (k : g₁.kind = "interface") {is₁ is₂ : List TyW}
    (links : Pointwise (NameLink (typeGens d₁.header) (typeGens d₂.header)) is₁ is₂)
    (e : g₁.binders.map some = is₁.map itemName) : g₂.binders.map some = is₂.map itemName := by
  obtain ⟨kind, group⟩ := H.position i g₁ g₂ h₁ h₂
  have k₂ : g₂.kind = "interface" := kind.symm.trans k
  have count : g₁.binders.length = g₂.binders.length := by
    simpa using congrArg List.length (group k).2
  have len₁ : g₁.binders.length = is₁.length := by simpa using congrArg List.length e
  have offset : ((d₁.header.generics.take i).flatMap genericNames).length =
      ((d₂.header.generics.take i).flatMap genericNames).length := by
    refine flat_offset (H.generics.imp_mem fun a _ b _ r => ?_) i
    by_cases hi : a.kind = "interface"
    · rw [genericNames_interface hi, genericNames_interface (r.1.symm.trans hi)]
      simpa using congrArg List.length (r.2 hi).2
    · have hi' : b.kind ≠ "interface" := fun x => hi (r.1.trans x)
      by_cases hf : a.kind = "fn"
      · simp [genericNames, hf, r.1.symm.trans hf]
      · have hf' : b.kind ≠ "fn" := fun x => hf (r.1.trans x)
        simp [genericNames, hi, hi', hf, hf']
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  cases hb : is₂[j]? with
  | none =>
    have : is₂.length ≤ j := List.getElem?_eq_none_iff.mp hb
    have : g₂.binders[j]? = none := List.getElem?_eq_none_iff.mpr (by rw [← links.length_eq] at this; omega)
    simp [this]
  | some w₂ =>
    obtain ⟨w₁, hw, link⟩ := (pointwise_flip links).getElem? hb
    have lt : j < g₁.binders.length := by
      rw [len₁]
      exact (List.getElem?_eq_some_iff.mp hw).1
    have get₁ : g₁.binders[j]? = some g₁.binders[j] := List.getElem?_eq_getElem lt
    have name : itemName w₁ = some g₁.binders[j] := by
      have := congrArg (·[j]?) e
      simp only [List.getElem?_map, get₁, hw, Option.map_some] at this
      exact (Option.some.inj this).symm
    generalize g₁.binders[j] = b at get₁ name
    have at₁ := flat_at genericNames _ i h₁ j (by rw [genericNames_interface k]; exact lt)
    rw [genericNames_interface k, get₁, ← typeGens_eq] at at₁
    have ne := interface_binder S₁ (List.mem_of_getElem? h₁) k b (List.mem_of_getElem? get₁)
    have idx := S₁.name_index at₁ ne
    obtain ⟨b', mem', name', idx'⟩ := link b (List.mem_of_getElem? at₁) name
    have at₂ := flat_at genericNames _ i h₂ j (by rw [genericNames_interface k₂, ← count]; exact lt)
    rw [genericNames_interface k₂, ← offset, ← idx, idx', ← typeGens_eq, indexOf_get mem'] at at₂
    rw [← at₂]
    simp [name']

theorem indexed_at {α : Type} {xs : List α} {i : Nat} {y : Nat × α} (h : (Modules.indexed xs)[i]? = some y) :
    y.1 = i ∧ xs[i]? = some y.2 := by
  unfold Modules.indexed at h
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have bound : i < xs.length := by simpa using lt
  rw [List.getElem_zip, List.getElem_range] at eq
  subst eq
  exact ⟨rfl, List.getElem?_eq_getElem bound⟩

theorem indexed_length {α : Type} (xs : List α) : (Modules.indexed xs).length = xs.length := by
  simp [Modules.indexed]

/-- The two generic lists position by position, each with its index. -/
theorem HeadersAgree.indexed (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂)) :
    Pointwise (fun x y => x.1 = y.1 ∧ d₁.header.generics[x.1]? = some x.2 ∧ d₂.header.generics[x.1]? = some y.2)
      (Modules.indexed d₁.header.generics) (Modules.indexed d₂.header.generics) := by
  refine pointwise_of_getElem (by rw [indexed_length, indexed_length]; exact H.length) fun i x y hx hy => ?_
  obtain ⟨rfl, x'⟩ := indexed_at hx
  obtain ⟨e, y'⟩ := indexed_at hy
  exact ⟨e.symm, x', y'⟩

/-- `find?` in two filtered lists related element by element. -/
theorem find_agree {α β : Type} {R : α → β → Prop} {p₁ q₁ : α → Bool} {p₂ q₂ : β → Bool} {l₁ : List α}
    {l₂ : List β} (h : Pointwise R l₁ l₂) (same : ∀ a b, R a b → p₁ a = p₂ b ∧ (p₁ a = true → q₁ a = q₂ b)) :
    ((l₁.filter p₁).find? q₁ = none ∧ (l₂.filter p₂).find? q₂ = none) ∨
      ∃ a b, R a b ∧ (l₁.filter p₁).find? q₁ = some a ∧ (l₂.filter p₂).find? q₂ = some b := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons r _ ih =>
    rename_i a b l₁ l₂ _
    obtain ⟨hp, hq⟩ := same a b r
    cases pa : p₁ a with
    | false =>
      have pb : p₂ b = false := hp.symm.trans pa
      simpa [List.filter_cons, pa, pb] using ih
    | true =>
      have pb : p₂ b = true := hp.symm.trans pa
      have hq := hq pa
      cases qa : q₁ a with
      | true =>
        have qb : q₂ b = true := hq.symm.trans qa
        exact .inr ⟨a, b, r, by simp [List.filter_cons, pa, qa], by simp [List.filter_cons, pb, qb]⟩
      | false =>
        have qb : q₂ b = false := hq.symm.trans qa
        simpa [List.filter_cons, pa, pb, qa, qb] using ih

/-! ### The function parameters an introduction forwards -/

/-- The function parameters one generic declares. -/
def generatedNames (sc : NameScope) (x : Nat × Generic) : List String :=
  if x.2.kind == "interface" then
    match groupScope sc x.2 with
    | some (_, isc) => (Modules.indexed isc.d.members).map fun y => s!"#{x.1}.{y.1} {y.2.name}"
    | none => []
  else if x.2.kind == "const" then []
  else if x.2.kind == "fn" then [x.2.name]
  else []

private def paramFn : XParam → Option String
  | .fn n _ => some n
  | _ => none

private theorem append_of_nil {xs ys zs : List String} (h : xs = []) (k : ys = zs) : xs ++ ys = zs := by
  subst h
  exact k

theorem fnBinders_eq (sc : NameScope) :
    fnBinders sc = (Modules.indexed sc.d.header.generics).flatMap (generatedNames sc) := by
  show (expandParams sc sc.d.header.generics).filterMap paramFn = _
  unfold expandParams
  rw [List.filterMap_flatMap]
  congr 1
  funext ⟨k, g⟩
  unfold generatedNames
  dsimp only
  by_cases hi : (g.kind == "interface") = true
  · rw [ite_eq_left hi, ite_eq_left hi]
    cases groupScope sc g with
    | none =>
      dsimp only
      apply List.filterMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      split <;> rfl
    | some y =>
      obtain ⟨r, isc⟩ := y
      dsimp only
      rw [List.filterMap_append]
      refine append_of_nil (List.filterMap_eq_nil_iff.mpr ?_) ?_
      · intro x hx
        obtain ⟨⟨j, b⟩, _, rfl⟩ := List.mem_map.mp hx
        dsimp only
        repeat' split
        all_goals rfl
      · generalize Modules.indexed isc.d.members = members
        induction members with
        | nil => rfl
        | cons y members ih =>
          obtain ⟨j, mem⟩ := y
          rw [List.map_cons, List.map_cons, ← ih]
          rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hc : (g.kind == "const") = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hf : (g.kind == "fn") = true
      · rw [ite_eq_left hf, ite_eq_left hf]
        rfl
      · rw [ite_eq_right hf, ite_eq_right hf]
        rfl

theorem not_generated {n : String} (h : SourceRecord.token [.ident] n = true) (gi : Nat) :
    n.startsWith s!"#{gi}." = false := by
  cases e : n.startsWith s!"#{gi}." with
  | false => rfl
  | true =>
    exfalso
    rw [String.startsWith_string_iff] at e
    obtain ⟨c, cs, hn, ne⟩ := ident_start h
    have start : ∃ xs, (s!"#{gi}.").toList = '#' :: xs := by
      refine ⟨(toString gi ++ ".").toList, ?_⟩
      show ("#" ++ toString gi ++ ".").toList = _
      rw [String.append_assoc, String.toList_append]
      rfl
    obtain ⟨xs, hx⟩ := start
    obtain ⟨tail, eq⟩ := e
    rw [hx, hn, List.cons_append] at eq
    exact ne (List.cons.inj eq).1.symm

theorem generated_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂)
    (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂)) (gi : Nat) :
    (fnBinders (NameScope.of pr l3 p m f₁ d₁)).filter (·.startsWith s!"#{gi}.") =
      (fnBinders (NameScope.of pr l3 p m f₂ d₂)).filter (·.startsWith s!"#{gi}.") := by
  rw [fnBinders_eq, fnBinders_eq, List.filter_flatMap, List.filter_flatMap]
  apply pointwise_flatMap_eq
  refine H.indexed.imp_mem fun x _ y _ h => ?_
  obtain ⟨i, g₁⟩ := x
  obtain ⟨i', g₂⟩ := y
  obtain ⟨e, h₁, h₂⟩ := h
  dsimp only at e h₁ h₂
  subst e
  obtain ⟨kind, group⟩ := H.position i g₁ g₂ h₁ h₂
  unfold generatedNames
  dsimp only
  rw [← kind]
  by_cases hi : g₁.kind = "interface"
  · have hi' : (g₁.kind == "interface") = true := beq_iff_eq.mpr hi
    simp only [hi', ↓reduceIte, (group hi).1]
  · have hi' : (g₁.kind == "interface") = false := by simpa using hi
    by_cases hf : g₁.kind = "fn"
    · have own {f : FileId} {d : DeclView} {g : Generic} (S : Side pr l3 p m f d) (mem : g ∈ d.header.generics)
          (k : g.kind = "fn") : [g.name].filter (·.startsWith s!"#{gi}.") = [] := by
        rcases generic_token (generic_shape S.shape S.func mem) with ⟨k', _⟩ | ⟨k', _⟩ | ⟨_, t⟩ | ⟨k', _⟩
        · rw [k] at k'; exact absurd k' (by decide)
        · rw [k] at k'; exact absurd k' (by decide)
        · simp only [List.filter_cons, not_generated t gi, List.filter_nil, Bool.false_eq_true, ↓reduceIte]
        · rw [k] at k'; exact absurd k' (by decide)
      have hf' : (g₁.kind == "fn") = true := beq_iff_eq.mpr hf
      have hc : (g₁.kind == "const") = false := by
        rw [hf]
        decide
      simp only [hi', hc, hf', Bool.false_eq_true, ↓reduceIte]
      exact (own S₁ (List.mem_of_getElem? h₁) hf).trans
        (own S₂ (List.mem_of_getElem? h₂) (kind.symm.trans hf)).symm
    · have hf' : (g₁.kind == "fn") = false := by simpa using hf
      simp only [hi', hf', Bool.false_eq_true, ↓reduceIte, ite_self]

theorem forwarded_length (sc : NameScope) (gi : Nat) (g : Generic) : (forwardedArgs sc gi g).length =
    g.binders.length + ((fnBinders sc).filter (·.startsWith s!"#{gi}.")).length := by
  have pairs : ∀ L : List (Nat × String), (L.filterMap fun x =>
      if x.2.startsWith s!"#{gi}." then some (XArg.formal x.1) else none).length =
        ((L.map Prod.snd).filter (·.startsWith s!"#{gi}.")).length := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨k, n⟩ := x
      rw [List.filterMap_cons, List.map_cons, List.filter_cons]
      cases c : n.startsWith s!"#{gi}." with
      | true => simp only [c, ↓reduceIte, List.length_cons, ih]
      | false => simp only [c, Bool.false_eq_true, ↓reduceIte, ih]
  have names : (Modules.indexed (fnBinders sc)).map Prod.snd = fnBinders sc := by
    unfold Modules.indexed
    apply List.map_snd_zip
    simp
  unfold forwardedArgs
  rw [List.length_append, List.length_map]
  refine congrArg (g.binders.length + ·) ((pairs (Modules.indexed (fnBinders sc))).trans ?_)
  rw [names]

/-- Items related token by token name the introduction at one position, which
forwards as many arguments on both sides, or none on either side. -/
theorem introductions_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂)
    (H : HeadersAgree (NameScope.of pr l3 p m f₁ d₁) (NameScope.of pr l3 p m f₂ d₂)) (r : DeclRef)
    {is₁ is₂ : List TyW} (rel : Pointwise (Pointwise (SigTokRel (Modules.identity pr p m f₁) d₁.header
      (Modules.identity pr p m f₂) d₂.header)) is₁ is₂) :
    (introductionOf (NameScope.of pr l3 p m f₁ d₁) r is₁).map
        (fun x => (x.1, (forwardedArgs (NameScope.of pr l3 p m f₁ d₁) x.1 x.2).length)) =
      (introductionOf (NameScope.of pr l3 p m f₂ d₂) r is₂).map
        (fun x => (x.1, (forwardedArgs (NameScope.of pr l3 p m f₂ d₂) x.1 x.2).length)) := by
  have links := rel.imp_mem (R' := NameLink (typeGens d₁.header) (typeGens d₂.header))
    fun _ _ _ _ h => name_link h
  have links' := (items_symm rel).imp_mem (R' := NameLink (typeGens d₂.header) (typeGens d₁.header))
    fun _ _ _ _ h => name_link h
  have found := find_agree (p₁ := fun x : Nat × Generic => x.2.kind == "interface" &&
      ((groupScope (NameScope.of pr l3 p m f₁ d₁) x.2).map (·.1 == r)).getD false)
    (p₂ := fun x : Nat × Generic => x.2.kind == "interface" &&
      ((groupScope (NameScope.of pr l3 p m f₂ d₂) x.2).map (·.1 == r)).getD false)
    (q₁ := fun x : Nat × Generic => x.2.binders.map some == is₁.map itemName)
    (q₂ := fun x : Nat × Generic => x.2.binders.map some == is₂.map itemName) H.indexed (by
      rintro ⟨i, g₁⟩ ⟨i', g₂⟩ ⟨e, h₁, h₂⟩
      dsimp only at e h₁ h₂ ⊢
      obtain ⟨kind, group⟩ := H.position i g₁ g₂ h₁ h₂
      refine ⟨?_, fun ok => ?_⟩
      · rw [← kind]
        by_cases hi : g₁.kind = "interface"
        · rw [(group hi).1]
        · have hi' : (g₁.kind == "interface") = false := by simpa using hi
          simp only [hi', Bool.false_and]
      · have hi : g₁.kind = "interface" := eq_of_beq (Bool.and_eq_true_iff.mp ok).1
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨binders_match S₁ H h₁ h₂ hi links, binders_match S₂ H.symm h₂ h₁ (kind.symm.trans hi) links'⟩)
  rcases found with ⟨a, b⟩ | ⟨⟨i, g₁⟩, ⟨i', g₂⟩, ⟨e, h₁, h₂⟩, a, b⟩
  · have a' : introductionOf (NameScope.of pr l3 p m f₁ d₁) r is₁ = none := a
    have b' : introductionOf (NameScope.of pr l3 p m f₂ d₂) r is₂ = none := b
    rw [a', b']
    rfl
  · dsimp only at e h₁ h₂
    subst e
    have a' : introductionOf (NameScope.of pr l3 p m f₁ d₁) r is₁ = some (i, g₁) := a
    have b' : introductionOf (NameScope.of pr l3 p m f₂ d₂) r is₂ = some (i, g₂) := b
    have kind : g₁.kind = "interface" := by
      have mem := (List.mem_filter.mp (List.mem_of_find?_eq_some a)).2
      exact eq_of_beq (Bool.and_eq_true_iff.mp mem).1
    have count : g₁.binders.length = g₂.binders.length := by
      simpa using congrArg List.length ((H.position i g₁ g₂ h₁ h₂).2 kind).2
    rw [a', b', Option.map_some, Option.map_some]
    dsimp only
    rw [forwarded_length, forwarded_length, generated_agree S₁ S₂ H, count]

end Introductions

/-! ## Const arguments -/

/-- Two const arguments that differ in the spelling of a named const alone,
whose value both readings give alike. -/
inductive ArgRel (v₁ v₂ : String → Option Int) : CArg → CArg → Prop
  | lit (n : Nat) : ArgRel v₁ v₂ (.lit n) (.lit n)
  | param (k : Nat) : ArgRel v₁ v₂ (.param k) (.param k)
  | named {a b : String} : v₁ a = v₂ b → ArgRel v₁ v₂ (.named a) (.named b)
  | op (o : String) {a b a' b' : CArg} : ArgRel v₁ v₂ a a' → ArgRel v₁ v₂ b b' →
      ArgRel v₁ v₂ (.op o a b) (.op o a' b')

namespace ArgRel

variable {v₁ v₂ : String → Option Int} {a b : CArg} {ρ : List CArg}

theorem value (h : ArgRel v₁ v₂ a b) : a.value v₁ = b.value v₂ := by
  induction h with
  | lit => rfl
  | param => rfl
  | named e => simp only [CArg.value, e]
  | op o _ _ iha ihb => simp only [CArg.value, iha, ihb]

theorem ready (h : ArgRel v₁ v₂ a b) : a.inputsReady ρ = b.inputsReady ρ := by
  induction h with
  | lit => rfl
  | param => rfl
  | named => rfl
  | op o _ _ iha ihb => simp only [CArg.inputsReady, iha, ihb]

theorem subst (lits : ∀ c ∈ ρ, ∃ n, c = .lit n) (h : ArgRel v₁ v₂ a b) :
    ArgRel v₁ v₂ (a.subst ρ) (b.subst ρ) := by
  induction h with
  | lit n => exact .lit n
  | named e => exact .named e
  | param k =>
    show ArgRel v₁ v₂ (ρ.getD k (.param k)) (ρ.getD k (.param k))
    rw [List.getD_eq_getElem?_getD]
    cases hk : ρ[k]? with
    | none => exact .param k
    | some c =>
      obtain ⟨n, rfl⟩ := lits c (List.mem_of_getElem? hk)
      exact .lit n
  | op o _ _ iha ihb =>
    rename_i a b a' b' _ _
    simp only [CArg.subst]
    generalize a.subst ρ = x at iha ⊢
    generalize a'.subst ρ = x' at iha ⊢
    generalize b.subst ρ = y at ihb ⊢
    generalize b'.subst ρ = y' at ihb ⊢
    have ka := iha
    have kb := ihb
    cases iha <;> cases ihb <;> first
      | exact .op o ka kb
      | dsimp only
        split
        · exact .lit _
        · exact .op o (.lit _) (.lit _)

end ArgRel

section Constants

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f₁ f₂ : FileId} {d₁ d₂ : DeclView}

/-- CONST-2's value of a named const is one for every scope of a program. -/
theorem namedConstValue_scope : ∀ (fuel : Nat) (r : DeclRef) (e : DeclView),
    namedConstValue (NameScope.of pr l3 p m f₁ d₁) fuel r e =
      namedConstValue (NameScope.of pr l3 p m f₂ d₂) fuel r e
  | 0, _, _ => rfl
  | fuel + 1, r, e => by
    have same : scopeOf (NameScope.of pr l3 p m f₁ d₁) r e = scopeOf (NameScope.of pr l3 p m f₂ d₂) r e := rfl
    have ih := namedConstValue_scope fuel
    simp only [namedConstValue, same, ih]

theorem namedConstInt_scope (r : DeclRef) (e : DeclView) :
    namedConstInt (NameScope.of pr l3 p m f₁ d₁) r e = namedConstInt (NameScope.of pr l3 p m f₂ d₂) r e := by
  unfold namedConstInt
  rw [namedConstValue_scope (f₁ := f₁) (d₁ := d₁) (f₂ := f₂) (d₂ := d₂)]
  all_goals rfl

theorem filter_at {α : Type} (q : α → Bool) : ∀ (xs : List α) (i : Nat) {x : α}, xs[i]? = some x → q x = true →
    (xs.filter q)[((xs.take i).filter q).length]? = some x
  | [], _, _, h, _ => by simp at h
  | y :: xs, 0, x, h, hx => by
    rw [List.getElem?_cons_zero] at h
    cases h
    simp [hx]
  | y :: xs, i + 1, x, h, hx => by
    rw [List.getElem?_cons_succ] at h
    have ih := filter_at q xs i h hx
    rw [List.take_succ_cons, List.filter_cons, List.filter_cons]
    cases q y with
    | true => simpa using ih
    | false => simpa using ih

/-- A const binder's parameter is the number of const binders before it. -/
theorem Side.param_index {f : FileId} {d : DeclView} (S : Side pr l3 p m f d) {n : String}
    (h : n ∈ constBinders d.header.generics) : constParamIndex d n =
      (((headerTags d.header.generics).take (Modules.indexOf n (typeGens d.header))).filter
        (·.2 == some false)).length := by
  have tag := constBinders_tag.mp h
  have kind := (S.tags _ tag).2 false rfl
  have ne := S.tag_ne tag
  have pos := S.name_at (tag_name tag) ne
  rw [show Modules.isTypeId n = false from kind] at pos
  unfold constParamIndex
  apply findIdx_of_nodup (constBinders_nodup (local_faults_nil S.inventory S.listed))
  rw [constBinders_tags, List.getElem?_map, filter_at (·.2 == some false) _ _ pos (by simp)]
  all_goals rfl

theorem param_index_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {n₁ n₂ : String} (h₁ : n₁ ∈ constBinders d₁.header.generics) (h₂ : n₂ ∈ constBinders d₂.header.generics)
    (same : Modules.indexOf n₁ (typeGens d₁.header) = Modules.indexOf n₂ (typeGens d₂.header)) :
    constParamIndex d₁ n₁ = constParamIndex d₂ n₂ := by
  have count (xs : List (String × Option Bool)) (i : Nat) :
      ((xs.take i).filter (·.2 == some false)).length =
        (((xs.map Prod.snd).take i).filter (· == some false)).length := by
    rw [← List.map_take, List.filter_map, List.length_map]
    all_goals rfl
  have tags' : (headerTags d₁.header.generics).map Prod.snd = (headerTags d₂.header.generics).map Prod.snd := tags
  rw [S₁.param_index h₁, S₂.param_index h₂, count, count, tags', same]

/-- What the elaboration of a term gives beside its relation to the other
side's. -/
theorem terms_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {pt₁ pt₂ : Point} {t₁ t₂ : CTerm} (r₁ : ∀ n, t₁ = .name n → ConstRead (NameScope.of pr l3 p m f₁ d₁) pt₁ n)
    (r₂ : ∀ n, t₂ = .name n → ConstRead (NameScope.of pr l3 p m f₂ d₂) pt₂ n)
    (rel : HeadTok pr p m f₁ d₁ f₂ d₂ (termStok (typeGens d₁.header) t₁) (termStok (typeGens d₂.header) t₂))
    (s₁ s₂ : Modules.Site) :
    ∃ a b, elabCTerm (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁ t₁ = .ok a ∧
      elabCTerm (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂ t₂ = .ok b ∧
      ArgRel (constNameInt (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁)
        (constNameInt (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂) a b ∧
      ctermSymbolic (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁ t₁ =
        ctermSymbolic (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂ t₂ := by
  cases t₁ with
  | num n =>
    cases t₂ with
    | name k =>
      generalize e : termStok (typeGens d₂.header) (.name k) = t at rel
      have rel' : HeadTok pr p m f₁ d₁ f₂ d₂ (.lit (toString n)) t := rel
      cases rel'
      exact absurd e (termStok_nonlit _ k _)
    | num k =>
      have rel' : HeadTok pr p m f₁ d₁ f₂ d₂ (.lit (toString n)) (.lit (toString k)) := rel
      have same : toString n = toString k := by
        generalize toString n = x at rel' ⊢
        generalize toString k = y at rel' ⊢
        cases rel'
        rfl
      have : n = k := Nat.repr_inj.mp same
      subst this
      exact ⟨_, _, rfl, rfl, .lit n, rfl⟩
  | name n =>
    cases t₂ with
    | num k =>
      generalize e : termStok (typeGens d₁.header) (.name n) = t at rel
      have rel' : HeadTok pr p m f₁ d₁ f₂ d₂ t (.lit (toString k)) := rel
      cases rel'
      exact absurd e (termStok_nonlit _ n _)
    | name k =>
      have a := S₁.constImage (r₁ n rfl)
      have b := S₂.constImage (r₂ k rfl)
      rw [← ntok_of_stokRel rel] at b
      generalize Modules.ntok (Modules.identity pr p m f₁) (typeStreamNames d₁.header)
        (termStok (typeGens d₁.header) (.name n)) = t at a b
      cases a with
      | binder mem hit =>
        generalize idx : Modules.indexOf n (typeGens d₁.header) = i at b
        cases b with
        | binder mem' hit' =>
          obtain ⟨l, hl⟩ := hit s₁
          obtain ⟨l', hl'⟩ := hit' s₂
          refine ⟨.param (constParamIndex d₁ n), .param (constParamIndex d₂ k), ?_, ?_, ?_, ?_⟩
          · simp only [elabCTerm, hl] <;> rfl
          · simp only [elabCTerm, hl'] <;> rfl
          · rw [param_index_agree S₁ S₂ tags mem mem' idx]
            exact .param _
          · simp only [ctermSymbolic, hl, hl']
      | decl c nm _ e get hit hid =>
        cases b with
        | decl c' nm' _ e' get' hit' hid' =>
          have key : c = c' ∧ nm = nm' := by
            rcases hid with x | ⟨x, own⟩ <;> rcases hid' with y | ⟨y, own'⟩ <;> have e' := x.symm.trans y
            · exact Names.key_injective e'
            · exact absurd e' (decl_ne_prelude _ _ _)
            · exact absurd e'.symm (decl_ne_prelude _ _ _)
            · exact ⟨own.trans own'.symm, prelude_inj e'⟩
          obtain ⟨rfl, rfl⟩ := key
          have eq := lookupIn_unique S₁.once S₁.record S₂.record hit hit'
          subst eq
          have v := namedConstInt_scope (pr := pr) (l3 := l3) (p := p) (m := m) (f₁ := f₁) (d₁ := d₁) (f₂ := f₂)
            (d₂ := d₂) (.decl c nm) e
          have v₁ : constNameInt (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁ n =
              namedConstInt (NameScope.of pr l3 p m f₂ d₂) (.decl c nm) e := by
            rw [← v]
            simp only [constNameInt, get s₁]
          have v₂ : constNameInt (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂ k =
              namedConstInt (NameScope.of pr l3 p m f₂ d₂) (.decl c nm) e := by
            simp only [constNameInt, get' s₂]
          have named := v₁.trans v₂.symm
          refine ⟨match namedConstInt (NameScope.of pr l3 p m f₁ d₁) (.decl c nm) e with
              | some z => if z ≥ 0 then .lit z.toNat else .named n
              | none => .named n,
            match namedConstInt (NameScope.of pr l3 p m f₂ d₂) (.decl c nm) e with
              | some z => if z ≥ 0 then .lit z.toNat else .named k
              | none => .named k,
            by simp only [elabCTerm, get s₁] <;> rfl, by simp only [elabCTerm, get' s₂] <;> rfl, ?_, ?_⟩
          · rw [v]
            cases namedConstInt (NameScope.of pr l3 p m f₂ d₂) (.decl c nm) e with
            | none => exact .named named
            | some z =>
              dsimp only
              split
              · exact .lit _
              · exact .named named
          · simp only [ctermSymbolic, get s₁, get' s₂]

/-- The lookups of a const argument's names succeed. -/
def ConstReads (sc : NameScope) (pt : Point) (c : ConstW) : Prop :=
  ∀ n, (c.left = .name n ∨ ∃ o mode, c.op = some (o, mode, .name n)) → ConstRead sc pt n

/-- Two related const arguments elaborate to related values, and one names a
const generic when the other does. -/
theorem arguments_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {pt₁ pt₂ : Point} {c₁ c₂ : ConstW} (r₁ : ConstReads (NameScope.of pr l3 p m f₁ d₁) pt₁ c₁)
    (r₂ : ConstReads (NameScope.of pr l3 p m f₂ d₂) pt₂ c₂)
    (rel : SigTokRel (Modules.identity pr p m f₁) d₁.header (Modules.identity pr p m f₂) d₂.header
      (.const c₁) (.const c₂)) (s₁ s₂ : Modules.Site) :
    ∃ a b, elabConst (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁ c₁ = .ok a ∧
      elabConst (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂ c₂ = .ok b ∧
      ArgRel (constNameInt (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁)
        (constNameInt (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂) a b ∧
      (c₁.left :: (c₁.op.map (·.2.2)).toList).any (ctermSymbolic (NameScope.of pr l3 p m f₁ d₁) pt₁ s₁) =
        (c₂.left :: (c₂.op.map (·.2.2)).toList).any (ctermSymbolic (NameScope.of pr l3 p m f₂ d₂) pt₂ s₂) := by
  obtain ⟨l₁, o₁⟩ := c₁
  obtain ⟨l₂, o₂⟩ := c₂
  cases rel with
  | const left op =>
    obtain ⟨a, b, ea, eb, ab, sym⟩ := terms_agree S₁ S₂ tags (fun n h => r₁ n (.inl h)) (fun n h => r₂ n (.inl h))
      left s₁ s₂
    try dsimp only at ea eb sym op
    cases op with
    | none =>
      refine ⟨a, b, ?_, ?_, ab, ?_⟩
      · simp only [elabConst, ea] <;> rfl
      · simp only [elabConst, eb] <;> rfl
      · simp only [Option.map_none, Option.toList_none, List.any_cons, List.any_nil, sym]
    | some right =>
      rename_i o mode x y
      obtain ⟨a', b', ea', eb', ab', sym'⟩ := terms_agree S₁ S₂ tags
        (fun n h => r₁ n (.inr ⟨o, mode, by subst h; rfl⟩)) (fun n h => r₂ n (.inr ⟨o, mode, by subst h; rfl⟩))
        right s₁ s₂
      refine ⟨.op (o ++ mode) a a', .op (o ++ mode) b b', ?_, ?_, .op _ ab ab', ?_⟩
      · simp only [elabConst, ea, ea'] <;> rfl
      · simp only [elabConst, eb, eb'] <;> rfl
      · simp only [Option.map_some, Option.toList_some, List.any_cons, List.any_nil, sym, sym']

theorem const4_isSome {sc : NameScope} {pt : Point} {s : Modules.Site} {P : Option Ty} {c : ConstW} {a : CArg} :
    (const4Fault sc pt s P c a).isSome =
      (match evalConstArg P (constNameInt sc pt s) a with | some (.error _) => true | _ => false) := by
  unfold const4Fault
  cases evalConstArg P (constNameInt sc pt s) a with
  | none => rfl
  | some r => cases r <;> rfl

/-- Two slots of related const arguments with one receiver ask a failed
question at the same literals. -/
theorem questions_agree (S₁ : Side pr l3 p m f₁ d₁) (S₂ : Side pr l3 p m f₂ d₂) (tags : TagsAgree d₁ d₂)
    {ρ : List CArg} (lits : ∀ c ∈ ρ, ∃ n, c = .lit n) {b c : ConstSlot}
    (hb : b.source = NameScope.of pr l3 p m f₁ d₁) (hc : c.source = NameScope.of pr l3 p m f₂ d₂)
    (receiver : b.receiver = c.receiver) (r₁ : ConstReads (NameScope.of pr l3 p m f₁ d₁) b.point b.value)
    (r₂ : ConstReads (NameScope.of pr l3 p m f₂ d₂) c.point c.value)
    (rel : SigTokRel (Modules.identity pr p m f₁) d₁.header (Modules.identity pr p m f₂) d₂.header
      (.const b.value) (.const c.value)) : (slotQuestion ρ b).isSome = (slotQuestion ρ c).isSome := by
  obtain ⟨x, y, ex, ey, xy, sym⟩ := arguments_agree S₁ S₂ tags r₁ r₂ rel b.sites.argument c.sites.argument
  unfold slotQuestion
  dsimp only
  rw [hb, hc, ex, ey, sym]
  split
  · show (if x.inputsReady ρ then _ else none : Option Modules.Rejection).isSome =
      (if y.inputsReady ρ then _ else none : Option Modules.Rejection).isSome
    rw [xy.ready]
    split
    · rw [Option.isSome_map, Option.isSome_map, const4_isSome, const4_isSome, receiver]
      unfold evalConstArg
      rw [(xy.subst lits).value]
    · rfl
  · rfl

end Constants

/-! ## The lookups of an accepted declaration -/

/-- The head of a written application whose items can be taken is a name
whose lookup succeeds. -/
theorem typeRead_of_head {sc : NameScope} {pt : Point} {s : Modules.Site} {root k : Nat} {pre rest tail : TyW}
    {q : Modules.Path} {ws : List TyW} (o : ArgumentExpansion.Head sc pt s root pre q k rest)
    (clean : ArgumentExpansion.Clean sc) (names : ArgumentNamesResolved sc)
    (token : SourceToken (.name q k)) (take : takeItems (rest.length + 1) k rest = some (ws, tail)) :
    TypeRead sc pt q := by
  refine ⟨token, ?_⟩
  cases group : groupTarget sc pt s q with
  | none => exact .inr ⟨s, (o.ordinary clean names group take).1⟩
  | some t =>
    left
    unfold groupTarget at group
    split at group
    · rename_i hit
      exact ⟨s, _, hit⟩
    · cases group

/-- The names of a const argument written at a root of an accepted module's
declaration. -/
theorem constReads_of_root {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u) {m : ModId} (unit : m ∈ p.unitModules)
    {f : FileId} {d : DeclView} (mem : (f, d) ∈ moduleDecls p m) {root tok : Nat} {pt : Point} {w : TyW}
    {s : Modules.Site} {c : ConstW} (hroot : d.constRoots[root]? = some (pt, w, s))
    (htok : w[tok]? = some (.const c)) (token : SourceToken (.const c)) :
    ConstReads (NameScope.of pr l3 p m f d) pt c := by
  intro n named
  have form : SourceRecord.constArgument c = true := token
  unfold SourceRecord.constArgument at form
  obtain ⟨left, op⟩ := Bool.and_eq_true_iff.mp form
  rcases named with h | ⟨o, mode, h⟩
  · rw [h] at left
    obtain ⟨x, hit⟩ := constNameFound pass unit mem hroot htok (.inl ⟨h, rfl⟩)
    exact ⟨left, _, x, hit⟩
  · rw [h] at op
    simp only [Option.all_some, Bool.and_eq_true] at op
    obtain ⟨x, hit⟩ := constNameFound pass unit mem hroot htok (.inr ⟨o, mode, h, rfl⟩)
    exact ⟨op.2, _, x, hit⟩

/-! ## The statements -/

/-- A type name of one of the two headers and a const argument's name of the
other never have one normal form, where the lookups of both succeed. -/
def InterfaceTermsApart : Prop :=
  ∀ pr l3 sel p u m f d dI, InterfacePair pr l3 sel p u m f d dI →
    let sb := NameScope.of pr l3 p m m.interfaceFile dI
    let sc := NameScope.of pr l3 p m f d
    ∀ (pt₁ pt₂ : Point) (q : Modules.Path) (k : Nat) (n : String),
      (TypeRead sb pt₁ q → ConstRead sc pt₂ n →
        ¬HeadTok pr p m m.interfaceFile dI f d (Modules.nameTok (typeGens dI.header) q k)
          (termStok (typeGens d.header) (.name n))) ∧
      (ConstRead sb pt₁ n → TypeRead sc pt₂ q →
        ¬HeadTok pr p m m.interfaceFile dI f d (termStok (typeGens dI.header) (.name n))
          (Modules.nameTok (typeGens d.header) q k))

/-- Two related heads read one declaration in the two scopes: a type name one
group and one parameter list, a function argument one parameter list, and the
items of an introduction the one at its position, which forwards as many
arguments on both sides. -/
def InterfaceHeadsAgree : Prop :=
  ∀ pr l3 sel p u m f d dI, InterfacePair pr l3 sel p u m f d dI →
    let sb := NameScope.of pr l3 p m m.interfaceFile dI
    let sc := NameScope.of pr l3 p m f d
    let Related := SigTokRel (Modules.identity pr p m m.interfaceFile) dI.header (Modules.identity pr p m f) d.header
    (∀ (pt₁ pt₂ : Point) (q₁ q₂ : Modules.Path) (k : Nat), TypeRead sb pt₁ q₁ → TypeRead sc pt₂ q₂ →
      Related (.name q₁ k) (.name q₂ k) →
        (∀ s₁ s₂, groupTarget sb pt₁ s₁ q₁ = groupTarget sc pt₂ s₂ q₂) ∧
          nominalParams sb q₁ pt₁ = nominalParams sc q₂ pt₂) ∧
    (∀ (pt₁ pt₂ : Point) (q₁ q₂ : Modules.Path) (k a : Nat), FnRead sb pt₁ q₁ → FnRead sc pt₂ q₂ →
      Related (.fnArg q₁ k a) (.fnArg q₂ k a) →
        ∀ s₁ s₂, functionParams sb (fnArgUse q₁ pt₁ s₁) = functionParams sc (fnArgUse q₂ pt₂ s₂)) ∧
    ∀ (r : DeclRef) (is₁ is₂ : List TyW), Pointwise (Pointwise Related) is₁ is₂ →
      (introductionOf sb r is₁).map (fun x => (x.1, (forwardedArgs sb x.1 x.2).length)) =
        (introductionOf sc r is₂).map (fun x => (x.1, (forwardedArgs sc x.1 x.2).length))

/-- Two related const arguments with one receiver, whose names' lookups
succeed, ask a failed question at the same literals. -/
def InterfaceConstsAgree : Prop :=
  ∀ pr l3 sel p u m f d dI, InterfacePair pr l3 sel p u m f d dI →
    let sb := NameScope.of pr l3 p m m.interfaceFile dI
    let sc := NameScope.of pr l3 p m f d
    ∀ ρ : List CArg, (∀ c ∈ ρ, ∃ n, c = .lit n) → ∀ b c : ConstSlot, b.source = sb → c.source = sc →
      b.receiver = c.receiver → ConstReads sb b.point b.value → ConstReads sc c.point c.value →
        SigTokRel (Modules.identity pr p m m.interfaceFile) dI.header (Modules.identity pr p m f) d.header
          (.const b.value) (.const c.value) →
        (slotQuestion ρ b).isSome = (slotQuestion ρ c).isSome

section Pair

variable {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program} {u : Modules.BoundUnit} {m : ModId}
  {f : FileId} {d dI : DeclView}

theorem InterfacePair.declaredSide (pair : InterfacePair pr l3 sel p u m f d dI) :
    Side pr l3 p m m.interfaceFile dI :=
  side_of pair.pass pair.unit pair.declared pair.declaredFunc

theorem InterfacePair.definedSide (pair : InterfacePair pr l3 sel p u m f d dI) : Side pr l3 p m f d :=
  side_of pair.pass pair.unit pair.defined pair.func

theorem InterfacePair.agree (pair : InterfacePair pr l3 sel p u m f d dI) :
    HeadersAgree (NameScope.of pr l3 p m m.interfaceFile dI) (NameScope.of pr l3 p m f d) :=
  headersAgree_of pair.declaredSide pair.definedSide pair.headers

end Pair

theorem interfaceTermsApart : InterfaceTermsApart := by
  intro pr l3 sel p u m f d dI pair
  have tags := pair.agree.tags pair.declaredSide
  intro sb sc pt₁ pt₂ q k n
  exact ⟨fun ty co rel => terms_apart pair.declaredSide pair.definedSide tags ty co k (ntok_of_stokRel rel),
    fun co ty rel => terms_apart pair.definedSide pair.declaredSide (Eq.symm tags) ty co k (ntok_of_stokRel rel).symm⟩

theorem interfaceHeadsAgree : InterfaceHeadsAgree := by
  intro pr l3 sel p u m f d dI pair sb sc Related
  refine ⟨fun pt₁ pt₂ q₁ q₂ k r₁ r₂ rel => ?_, fun pt₁ pt₂ q₁ q₂ k a r₁ r₂ rel => ?_, fun r is₁ is₂ rel => ?_⟩
  · cases rel with
    | name h => exact heads_agree pair.declaredSide pair.definedSide r₁ r₂ h
  · cases rel with
    | fnArg h => exact functions_agree pair.declaredSide pair.definedSide r₁ r₂ h
  · exact introductions_agree pair.declaredSide pair.definedSide pair.agree r rel

theorem interfaceConstsAgree : InterfaceConstsAgree := by
  intro pr l3 sel p u m f d dI pair sb sc ρ lits b c hb hc receiver r₁ r₂ rel
  exact questions_agree pair.declaredSide pair.definedSide (pair.agree.tags pair.declaredSide) lits hb hc receiver
    r₁ r₂ rel

end L3
end Kernel
