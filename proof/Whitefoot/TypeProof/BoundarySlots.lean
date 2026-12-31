module

public import Whitefoot.TypeProof.BoundaryScopes
public import Whitefoot.TypeProof.InputConstSlots
public import Whitefoot.TypeProof.ApplicationChecks

/-! # The const slots of an interface declaration and of its definition (#1672)

Under MOD-15 each slot of a defined function's interface declaration that
asks a failed const question has a slot of the definition that asks one
(`interfaceSlotsCovered`). `rootsCorrespond` relates the two declarations'
roots token by token and `BoundaryScopes.lean` gives related tokens one
meaning in the two scopes, where their lookups succeed. The lookups of a
checked root succeed (`root_reads`): a function argument with arguments of
its own selects its function because binding members are acyclic. The walk
then takes both roots through `constSteps` and `slotsIn` together. -/

@[expose] public section


namespace Kernel
namespace L3

open Modules (Params ModId FileId DeclView Program DeclRef Site WTok TyW ConstW)
open Traced (innerOf)

/-! ## The lookups of a checked root -/

/-- The lookups a slot reader makes at a token succeed. -/
def Reads (sc : NameScope) : WTok → Prop
  | .name q _ => TypeRead sc none q
  | .const c => ConstReads sc none c
  | .fnArg q k 0 => k ≠ 0 → FnRead sc none q
  | _ => True

/-- A root of a function's header or of a const parameter's type is one
complete argument, after the mark of a contiguous reference if it has one. -/
theorem root_slice {d : DeclView} (shape : SourceRecord.shape d = true) (kind : SourceRecord.kindShape d = true)
    (func : d.kind = .func) {w : TyW} {s : Site} (part : (none, w, s) ∈ d.constHeader ++ constTypes d) :
    ∃ v, (w = v ∨ w = .run :: v) ∧ ArgumentExpansion.Slice d none s v ∧
      SourceRecord.arguments 1 v = true := by
  rcases List.mem_append.mp part with header | const
  · have binds : d.bindsTo = none := (function_parts kind func).2.2.1
    have inside : (none, w, s) ∈ ArgumentExpansion.headerTypes d := by
      rw [ArgumentExpansion.header_eq] at header
      simpa [ArgumentExpansion.bindingHeader, binds] using header
    obtain ⟨written, full⟩ := ArgumentExpansion.header_row shape inside
    have src := ArgumentExpansion.Slice.of_type written (ArgumentExpansion.header_at inside)
    change ArgumentExpansion.TypeRowShape w at full
    rcases full with ok | ⟨ts, rfl, ok⟩
    · exact ⟨w, .inl rfl, src, ok⟩
    · exact ⟨ts, .inr rfl, src.contiguous, ok⟩
  · unfold constTypes at const
    rw [← constTypes_flat] at const
    have pos := ArgumentExpansion.generic_at const
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp const
    cases eq
    obtain ⟨hm, isConst⟩ := List.mem_filter.mp hg
    have written : ((none : Point), g.ty, d.site) ∈ expansionItems d := by
      apply ArgumentExpansion.type_written
      simp only [Modules.DeclView.writtenTypes, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)))))
    have parts := shape
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at parts
    exact ⟨g.ty, .inl rfl, ArgumentExpansion.Slice.of_type written pos,
      ArgumentExpansion.argument_of_type
        (Resolution.generic_const_ok (SourceRecord.generic_ok parts.1 hm) (eq_of_beq isConst))⟩

/-- In an accepted unit the lookups a slot reader makes at the tokens of a
function's header root or const parameter type succeed. -/
theorem root_reads {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} (pass : ModulesPass pr l3 sel p u) {m : ModId} (unit : m ∈ p.unitModules)
    {f : FileId} {d : DeclView} (mem : (f, d) ∈ moduleDecls p m) (func : d.kind = .func) {root : Nat}
    {w : TyW} {s : Site} (hroot : d.constRoots[root]? = some (none, w, s))
    (part : (none, w, s) ∈ d.constHeader ++ constTypes d) (tokens : ∀ t ∈ w, SourceToken t) :
    ∀ t ∈ w, Reads (NameScope.of pr l3 p m f d) t := by
  have S : Side pr l3 p m f d := side_of pass unit mem func
  have passed := argumentsPass_of_sources moduleReportSources
    (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce) pass
  have names : ArgumentNamesResolved (NameScope.of pr l3 p m f d) := ((passed m unit).2.2 f d mem).2.1
  obtain ⟨v, whole, src, complete⟩ := root_slice S.shape (pass.source.kinds f d S.member) func part
  intro t ht
  by_cases mark : t = .run
  · subst mark
    trivial
  have inside : t ∈ v := by
    rcases whole with rfl | rfl
    · exact ht
    · exact (List.mem_cons.mp ht).resolve_left mark
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  obtain ⟨n, rest⟩ := ArgumentExpansion.Prefix.token_tail complete
  cases t with
  | prim kw => trivial
  | run => trivial
  | const c =>
    obtain ⟨tok, htok⟩ := List.mem_iff_getElem?.mp ht
    exact constReads_of_root pass unit mem hroot htok (tokens _ ht)
  | name q k =>
    change SourceRecord.arguments (n + k) after = true at rest
    obtain ⟨items, later, take, size, _, _, each⟩ :=
      ArgumentExpansion.Prefix.split rest (Nat.lt_succ_self after.length)
    have cut := Selection.partition_items take
    subst size
    rw [← cut] at src
    have here : ArgumentExpansion.Slice d none s (.name q items.length :: items.flatten) :=
      src.sub (before := before) (after := later)
    obtain ⟨_, _, _, _, head, taken⟩ :=
      ArgumentExpansion.Slice.name (sc := NameScope.of pr l3 p m f d) here each
    exact typeRead_of_head head S.clean names (tokens _ ht) taken
  | fnArg q k a =>
    cases a with
    | succ a => trivial
    | zero =>
      intro ne
      have rest' : SourceRecord.arguments (n + k) after = true := by
        simpa [ArgumentExpansion.Prefix.children] using rest
      obtain ⟨items, later, take, size, _, _, each⟩ :=
        ArgumentExpansion.Prefix.split rest' (Nat.lt_succ_self after.length)
      have cut := Selection.partition_items take
      subst size
      rw [← cut] at src
      have here : ArgumentExpansion.Slice d none s (.fnArg q items.length 0 :: items.flatten) :=
        src.sub (before := before) (after := later)
      obtain ⟨site, qs, raw⟩ := ArgumentExpansion.Slice.function (sc := NameScope.of pr l3 p m f d)
        (qualifier := []) here each
      have selected := ArgumentExpansion.raw_selected bindingCycleChecks applicationReportChecks
        argumentEncoding pr l3 p m unit (passed m unit).1 f d mem passed pass.source.shape
        none site qs q [] items raw
      exact fnRead_of_selected selected fun empty => ne (by rw [empty]; rfl)

/-! ## The walk of two related roots -/

/-- Two related tokens whose lookups succeed, of one form each. -/
inductive ReadTok (R : WTok → WTok → Prop) (sb sc : NameScope) : WTok → WTok → Prop
  | prim (kw : String) : R (.prim kw) (.prim kw) → ReadTok R sb sc (.prim kw) (.prim kw)
  | run : R .run .run → ReadTok R sb sc .run .run
  | name {q₁ q₂ : Modules.Path} {k : Nat} : R (.name q₁ k) (.name q₂ k) → TypeRead sb none q₁ →
      TypeRead sc none q₂ → ReadTok R sb sc (.name q₁ k) (.name q₂ k)
  | const {c₁ c₂ : ConstW} : R (.const c₁) (.const c₂) → ConstReads sb none c₁ → ConstReads sc none c₂ →
      ReadTok R sb sc (.const c₁) (.const c₂)
  | fnArg {q₁ q₂ : Modules.Path} {k a : Nat} : R (.fnArg q₁ k a) (.fnArg q₂ k a) →
      Reads sb (.fnArg q₁ k a) → Reads sc (.fnArg q₂ k a) → ReadTok R sb sc (.fnArg q₁ k a) (.fnArg q₂ k a)

/-- What the two scopes of an interface pair give related tokens. -/
structure Agree (R : WTok → WTok → Prop) (sb sc : NameScope) : Prop where
  program : sb.p = sc.p
  scopes : ∀ r d, scopeOf sb r d = scopeOf sc r d
  heads : ∀ q₁ q₂ k, TypeRead sb none q₁ → TypeRead sc none q₂ → R (.name q₁ k) (.name q₂ k) →
    (∀ s₁ s₂, groupTarget sb none s₁ q₁ = groupTarget sc none s₂ q₂) ∧
      nominalParams sb q₁ none = nominalParams sc q₂ none
  functions : ∀ q₁ q₂ k a, FnRead sb none q₁ → FnRead sc none q₂ → R (.fnArg q₁ k a) (.fnArg q₂ k a) →
    ∀ s₁ s₂, functionParams sb (fnArgUse q₁ none s₁) = functionParams sc (fnArgUse q₂ none s₂)
  introductions : ∀ (r : DeclRef) (is₁ is₂ : List TyW), Pointwise (Pointwise R) is₁ is₂ →
    (introductionOf sb r is₁).map (fun x => (x.1, (forwardedArgs sb x.1 x.2).length)) =
      (introductionOf sc r is₂).map (fun x => (x.1, (forwardedArgs sc x.1 x.2).length))

/-- Related steps at one position of two argument lists. -/
inductive StepRel (R : WTok → WTok → Prop) (sb sc : NameScope) : ConstStep → ConstStep → Prop
  | direct (tok : Nat) {c₁ c₂ : ConstW} : ReadTok R sb sc (.const c₁) (.const c₂) →
      StepRel R sb sc (.direct tok c₁) (.direct tok c₂)
  | binding (tok : Nat) (src : NameScope) (k : Nat) : StepRel R sb sc (.binding tok src k) (.binding tok src k)
  | other : StepRel R sb sc .other .other

/-- Two slots with one receiver: each written in its own scope, with related
const arguments, or both supplied by one position of one binding. -/
def SlotRel (R : WTok → WTok → Prop) (sb sc : NameScope) (b c : ConstSlot) : Prop :=
  b.receiver = c.receiver ∧
    ((b.source = sb ∧ c.source = sc ∧ b.point = none ∧ c.point = none ∧
        ReadTok R sb sc (.const b.value) (.const c.value)) ∨
      (b.source = c.source ∧ b.point = c.point ∧ b.value = c.value))

section Walk

variable {R : WTok → WTok → Prop} {sb sc : NameScope}

theorem ReadTok.related {a b : WTok} (h : ReadTok R sb sc a b) : R a b := by
  cases h <;> assumption

theorem ReadTok.inner_eq {a b : WTok} (h : ReadTok R sb sc a b) : innerOf a = innerOf b := by
  cases h <;> rfl

theorem others_rel : ∀ n : Nat, Pointwise (StepRel R sb sc) (List.replicate n .other) (List.replicate n .other)
  | 0 => .nil
  | n + 1 => by
    rw [List.replicate_succ]
    exact .cons .other (others_rel n)

theorem indexed_rel {α β : Type} {Q : α → β → Prop} {xs : List α} {ys : List β} (h : Pointwise Q xs ys) :
    Pointwise (fun x y => x.1 = y.1 ∧ Q x.2 y.2) (Modules.indexed xs) (Modules.indexed ys) := by
  refine pointwise_of_getElem (by rw [indexed_length, indexed_length]; exact h.length_eq) fun i x y hx hy => ?_
  obtain ⟨i₁, at₁⟩ := indexed_at hx
  obtain ⟨i₂, at₂⟩ := indexed_at hy
  obtain ⟨z, hz, rel⟩ := h.getElem? at₁
  cases hz.symm.trans at₂
  exact ⟨i₁.trans i₂.symm, rel⟩

/-- Related items contribute related steps at the same positions. -/
theorem itemSteps_rel (A : Agree R sb sc) (tok : Nat) {xs ys : TyW} (h : Pointwise (ReadTok R sb sc) xs ys) :
    Pointwise (StepRel R sb sc) (constItemSteps sb none tok xs) (constItemSteps sc none tok ys) := by
  cases h with
  | nil => exact .cons .other .nil
  | cons t tail =>
    cases t with
    | prim => exact .cons .other .nil
    | run => exact .cons .other .nil
    | fnArg => exact .cons .other .nil
    | const rel r₁ r₂ =>
      cases tail with
      | nil => exact .cons (.direct _ (.const rel r₁ r₂)) .nil
      | cons => exact .cons .other .nil
    | @name q₁ q₂ k rel r₁ r₂ =>
      rename_i rest₁ rest₂
      simp only [constItemSteps]
      rw [(A.heads q₁ q₂ k r₁ r₂ rel).1 default default]
      cases groupTarget sc none default q₂ with
      | none => exact .cons .other .nil
      | some t =>
        cases t with
        | binding r b =>
          dsimp only
          rw [A.scopes r b]
          cases scopeOf sc r b with
          | none => cases b.bindsTo <;> exact .nil
          | some src =>
            cases b.bindsTo with
            | none => exact .nil
            | some pair =>
              obtain ⟨target, args⟩ := pair
              refine Pointwise.append ?_ (others_rel _)
              exact (pointwise_refl (R := Eq) (fun _ => rfl) _).map fun i j e => by
                subst e
                exact .binding _ _ _
        | iface r i =>
          dsimp only
          have take := takeItems_rel_length (fun _ _ x => x.inner_eq) k tail
          generalize takeItems (rest₁.length + 1) k rest₁ = x at take ⊢
          generalize takeItems (rest₂.length + 1) k rest₂ = y at take ⊢
          cases take with
          | none => exact .nil
          | some items left =>
            rename_i is₁ is₂ _ _
            cases left with
            | cons => exact .nil
            | nil =>
              dsimp only
              have same := A.introductions r is₁ is₂
                (items.imp_mem fun _ _ _ _ w => w.imp_mem fun _ _ _ _ t => t.related)
              cases hx : introductionOf sb r is₁ with
              | none =>
                cases hy : introductionOf sc r is₂ with
                | none => exact .nil
                | some y =>
                  rw [hx, hy] at same
                  cases same
              | some x =>
                cases hy : introductionOf sc r is₂ with
                | none =>
                  rw [hx, hy] at same
                  cases same
                | some y =>
                  rw [hx, hy] at same
                  obtain ⟨gi, g⟩ := x
                  obtain ⟨gj, g'⟩ := y
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
                  dsimp only
                  rw [same.2, items.length_eq]
                  refine Pointwise.append ?_ (others_rel _)
                  refine (indexed_rel items).map fun a b ab => ?_
                  obtain ⟨i, v⟩ := a
                  obtain ⟨j, w⟩ := b
                  obtain ⟨e, vw⟩ := ab
                  dsimp only at e vw ⊢
                  subst e
                  cases vw with
                  | nil => exact .other
                  | cons t more =>
                    cases t with
                    | prim => exact .other
                    | run => exact .other
                    | fnArg => exact .other
                    | name => exact .other
                    | const rel r₁ r₂ =>
                      cases more with
                      | nil => exact .direct _ (.const rel r₁ r₂)
                      | cons => exact .other

/-- Related argument lists have related steps position by position. -/
theorem constSteps_rel (A : Agree R sb sc) (start : Nat) {xs ys : List TyW}
    (h : Pointwise (Pointwise (ReadTok R sb sc)) xs ys) :
    Pointwise (StepRel R sb sc) (constSteps sb none start xs) (constSteps sc none start ys) := by
  have fold : ∀ (i : Nat) (as bs : List (List ConstStep)), Pointwise (Pointwise (StepRel R sb sc)) as bs →
      Pointwise (Pointwise (StepRel R sb sc))
        (xs.foldl (fun (acc : Nat × List (List ConstStep)) it =>
          (acc.1 + it.length, constItemSteps sb none acc.1 it :: acc.2)) (i, as)).2
        (ys.foldl (fun (acc : Nat × List (List ConstStep)) it =>
          (acc.1 + it.length, constItemSteps sc none acc.1 it :: acc.2)) (i, bs)).2 := by
    induction h with
    | nil => exact fun _ _ _ done => done
    | cons r _ ih =>
      intro i as bs done
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [r.length_eq]
      exact ih _ _ _ (.cons (itemSteps_rel A i r) done)
  exact (fold start [] [] .nil).reverse.flatten

theorem stepSlot_rel (A : Agree R sb sc) {x y : ConstStep} (h : StepRel R sb sc x y) {parent₁ parent₂ : Site}
    {root₁ root₂ head : Nat} {ps : List XParam} {j : Nat} {b : ConstSlot}
    (hb : stepSlot sb none parent₁ root₁ head ps j x = some b) :
    ∃ c, stepSlot sc none parent₂ root₂ head ps j y = some c ∧ SlotRel R sb sc b c := by
  cases h with
  | direct tok read =>
    simp only [stepSlot, Option.some.injEq] at hb
    subst hb
    exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl, read⟩⟩
  | binding tok src k =>
    simp only [stepSlot] at hb
    obtain ⟨⟨owner, atTok, c⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hit' : bindingConst (FullArguments.bound sc.p) src k = some (owner, atTok, c) := by
      rw [← A.program]
      exact hit
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨_, hit', rfl⟩, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | other => simp [stepSlot] at hb

theorem applicationSlots_rel (A : Agree R sb sc) {xs ys : List TyW}
    (h : Pointwise (Pointwise (ReadTok R sb sc)) xs ys) {parent₁ parent₂ : Site} {root₁ root₂ head : Nat}
    {ps : List XParam} {b : ConstSlot} (hb : b ∈ applicationSlots sb none parent₁ root₁ head ps xs) :
    ∃ c ∈ applicationSlots sc none parent₂ root₂ head ps ys, SlotRel R sb sc b c := by
  unfold applicationSlots at hb ⊢
  obtain ⟨⟨j, x⟩, at_, slot⟩ := List.mem_filterMap.mp hb
  obtain ⟨y, hy, step⟩ := (constSteps_rel A (head + 1) h).getElem? (indexed_iff.mp at_)
  obtain ⟨c, hc, rel⟩ := stepSlot_rel A step (parent₂ := parent₂) (root₂ := root₂) slot
  exact ⟨c, List.mem_filterMap.mpr ⟨(j, y), indexed_iff.mpr hy, hc⟩, rel⟩

open ModuleInput (slotsAt_name slotsAt_fnArg slotsAt_fnArg_ne) in
theorem slotsAt_rel (A : Agree R sb sc) {t₁ t₂ : WTok} (t : ReadTok R sb sc t₁ t₂) {rest₁ rest₂ : TyW}
    (tail : Pointwise (ReadTok R sb sc) rest₁ rest₂) {parent₁ parent₂ : Site} {root₁ root₂ head : Nat}
    {b : ConstSlot} (hb : b ∈ slotsAt sb none parent₁ root₁ head t₁ rest₁) :
    ∃ c ∈ slotsAt sc none parent₂ root₂ head t₂ rest₂, SlotRel R sb sc b c := by
  cases t with
  | prim => cases hb
  | run => cases hb
  | const => cases hb
  | @name q₁ q₂ k rel r₁ r₂ =>
    obtain ⟨group, params⟩ := A.heads q₁ q₂ k r₁ r₂ rel
    rw [slotsAt_name] at hb ⊢
    by_cases hk : (k == 0) = true
    · simp only [hk, ↓reduceIte] at hb
      cases hb
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      have take := takeItems_rel_length (fun _ _ x => x.inner_eq) k tail
      generalize takeItems (rest₁.length + 1) k rest₁ = x at take hb
      generalize takeItems (rest₂.length + 1) k rest₂ = y at take ⊢
      cases take with
      | none => cases hb
      | some items _ =>
        dsimp only at hb ⊢
        rw [group parent₁ parent₂, params] at hb
        by_cases skip : (head != 0 && (groupTarget sc none parent₂ q₂).isSome) = true
        · simp only [skip, ↓reduceIte] at hb
          cases hb
        · simp only [skip, Bool.false_eq_true, ↓reduceIte] at hb ⊢
          exact applicationSlots_rel A items hb
  | @fnArg q₁ q₂ k a rel r₁ r₂ =>
    by_cases qualified : a = 0
    · subst qualified
      rw [slotsAt_fnArg] at hb ⊢
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte] at hb
        cases hb
      · have ne : k ≠ 0 := fun e => hk (by rw [e]; rfl)
        have params := A.functions q₁ q₂ k 0 (r₁ ne) (r₂ ne) rel parent₁ parent₂
        simp only [hk, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        have take := takeItems_rel_length (fun _ _ x => x.inner_eq) k tail
        generalize takeItems (rest₁.length + 1) k rest₁ = x at take hb
        generalize takeItems (rest₂.length + 1) k rest₂ = y at take ⊢
        cases take with
        | none => cases hb
        | some items _ =>
          dsimp only at hb ⊢
          rw [params] at hb
          exact applicationSlots_rel A items hb
    · rw [slotsAt_fnArg_ne _ _ _ _ _ _ _ _ _ qualified] at hb
      cases hb

/-- Each slot of a root has a related slot of a related root. -/
theorem slotsIn_rel (A : Agree R sb sc) {w₁ w₂ : TyW} (h : Pointwise (ReadTok R sb sc) w₁ w₂)
    {parent₁ parent₂ : Site} {root₁ root₂ : Nat} {b : ConstSlot} : ∀ {head : Nat},
      b ∈ slotsIn sb none parent₁ root₁ head w₁ →
        ∃ c ∈ slotsIn sc none parent₂ root₂ head w₂, SlotRel R sb sc b c := by
  induction h with
  | nil => exact fun hb => nomatch hb
  | cons t tail ih =>
    intro head hb
    simp only [slotsIn] at hb ⊢
    rcases List.mem_append.mp hb with here | later
    · obtain ⟨c, hc, rel⟩ := slotsAt_rel A t tail (parent₂ := parent₂) (root₂ := root₂) here
      exact ⟨c, List.mem_append_left _ hc, rel⟩
    · obtain ⟨c, hc, rel⟩ := ih later
      exact ⟨c, List.mem_append_right _ hc, rel⟩

end Walk

/-! ## The cover -/

/-- Two slots that one position supplies ask a failed question at the same
literals, wherever the two uses are written. -/
theorem question_site (ρ : List CArg) {b c : ConstSlot} (receiver : b.receiver = c.receiver)
    (source : b.source = c.source) (point : b.point = c.point) (value : b.value = c.value) :
    (slotQuestion ρ b).isSome = (slotQuestion ρ c).isSome := by
  unfold slotQuestion
  dsimp only
  rw [receiver, source, point, value]
  generalize b.sites = s₁
  generalize c.sites = s₂
  generalize c.source = src
  generalize c.point = pt
  generalize c.value = v
  generalize c.receiver = ty
  have use (n : String) : lookup src (constNameUse n pt s₁.argument) = lookup src (constNameUse n pt s₂.argument) :=
    lookupByRoleOnly src _ _ rfl rfl rfl rfl
  have symbolic : ctermSymbolic src pt s₁.argument = ctermSymbolic src pt s₂.argument := by
    funext t
    cases t with
    | num => rfl
    | name n => simp only [ctermSymbolic, use]
  have ints : constNameInt src pt s₁.argument = constNameInt src pt s₂.argument := by
    funext n
    simp only [constNameInt, use]
  rw [symbolic, PartTypes.const_site lookupByRoleOnly src pt s₁.argument s₂.argument v]
  split
  · cases (elabConst src pt s₂.argument v).toOption with
    | none => rfl
    | some a =>
      rw [Option.bind_some, Option.bind_some]
      split
      · rw [Option.isSome_map, Option.isSome_map, const4_isSome, const4_isSome, ints]
      · rfl
  · rfl

/-- The tokens of two related roots whose lookups succeed have one form. -/
theorem readTok_of_related {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d dI : DeclView}
    (pair : InterfacePair pr l3 sel p u m f d dI) {a b : WTok}
    (rel : SigTokRel (Modules.identity pr p m m.interfaceFile) dI.header (Modules.identity pr p m f) d.header a b)
    (r₁ : Reads (NameScope.of pr l3 p m m.interfaceFile dI) a) (r₂ : Reads (NameScope.of pr l3 p m f d) b) :
    ReadTok (SigTokRel (Modules.identity pr p m m.interfaceFile) dI.header (Modules.identity pr p m f) d.header)
      (NameScope.of pr l3 p m m.interfaceFile dI) (NameScope.of pr l3 p m f d) a b := by
  have apart := interfaceTermsApart pr l3 sel p u m f d dI pair
  dsimp only at apart
  have whole := rel
  cases rel with
  | prim kw => exact .prim kw whole
  | run => exact .run whole
  | name => exact .name whole r₁ r₂
  | const => exact .const whole r₁ r₂
  | fnArg => exact .fnArg whole r₁ r₂
  | @nameConst q n h => exact ((apart none none q 0 n).1 r₁ (r₂ n (.inl rfl)) h).elim
  | @constName n q h => exact ((apart none none q 0 n).2 (r₁ n (.inl rfl)) r₂ h).elim

theorem InterfacePair.scopesAgree {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Program}
    {u : Modules.BoundUnit} {m : ModId} {f : FileId} {d dI : DeclView}
    (pair : InterfacePair pr l3 sel p u m f d dI) :
    Agree (SigTokRel (Modules.identity pr p m m.interfaceFile) dI.header (Modules.identity pr p m f) d.header)
      (NameScope.of pr l3 p m m.interfaceFile dI) (NameScope.of pr l3 p m f d) := by
  obtain ⟨heads, functions, introductions⟩ := interfaceHeadsAgree pr l3 sel p u m f d dI pair
  exact ⟨rfl, fun _ _ => rfl, fun q₁ q₂ k => heads none none q₁ q₂ k,
    fun q₁ q₂ k a => functions none none q₁ q₂ k a, introductions⟩

theorem interfaceSlotsCovered : InterfaceSlotsCovered := by
  intro pr l3 sel p u m f d dI pair ρ _ lits sb sc b hb asks
  obtain ⟨⟨root, pt, w, s⟩, at_, inside⟩ := List.mem_flatMap.mp hb
  have hroot : dI.constRoots[root]? = some (pt, w, s) := indexed_iff.mp at_
  obtain ⟨rfl, w', s', hroot', related, tokens, tokens', part'⟩ := rootsCorrespond pair hroot
  have part : (none, w, s) ∈ dI.constHeader ++ constTypes dI := by
    have mem := List.mem_of_getElem? hroot
    rwa [bodiless_roots (pair.pass.source.kinds _ _ (decl_of_decl pair.declared)) pair.declaredFunc
      pair.bodyless] at mem
  have reads := root_reads pair.pass pair.unit pair.declared pair.declaredFunc hroot part tokens
  have reads' := root_reads pair.pass pair.unit pair.defined pair.func hroot' part' tokens'
  have both := related.imp_mem fun x hx y hy rel => readTok_of_related pair rel (reads x hx) (reads' y hy)
  obtain ⟨c, hc, receiver, slot⟩ := slotsIn_rel pair.scopesAgree both (parent₂ := s')
    (root₂ := if root < dI.constHeader.length then root else root + d.applicationRoots.length) inside
  refine ⟨c, List.mem_flatMap.mpr ⟨(_, none, w', s'), indexed_iff.mpr hroot', hc⟩, ?_⟩
  refine Eq.trans (Eq.symm ?_) asks
  rcases slot with ⟨hsb, hsc, ptb, ptc, value⟩ | ⟨source, point, value⟩
  · cases value with
    | const rel r₁ r₂ =>
      exact interfaceConstsAgree pr l3 sel p u m f d dI pair ρ lits b c hsb hsc receiver
        (by rw [ptb]; exact r₁) (by rw [ptc]; exact r₂) rel
  · exact question_site ρ receiver source point value

end L3
end Kernel
