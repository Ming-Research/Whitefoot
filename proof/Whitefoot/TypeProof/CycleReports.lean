import Whitefoot.TypeProof.CycleSearch
import Whitefoot.TypeProof.Names

/-! # TYPE-2 condition 4, part 16.4: the report of a returning cycle (#1564)

A nonempty cycle that returns to its first owner contains a step from a
program declaration's field whose elaborated type starts with a nominal.
Every other step enters a type argument of its owner, which is strictly
smaller, or reaches a type with no layout step, which no cycle can
continue from. A fixed declaration's field is a parameter, an integer
or a leaf (`PartTypes.fixed_step`). Substitution keeps the field's head,
so its identity is the next owner's on the cycle. The field's ordinal
finds the written field that elaborated it, and the written field's
first name resolves to that identity. So the report has at least one
eligible field, and the fold of `first` keeps the earliest of all of
them in source order. -/

namespace Kernel.L3.LayoutReports

open Modules (ModId FileId DeclView FieldView Rejection)

/-! ## Equality of sites and rejections

Lean's derived `BEq` compares a structure's fields as
`a1 == b1 && (a2 == b2 && ...)`. -/

theorem site_eq_of_beq {a b : Modules.Site} (h : (a == b) = true) : a = b := by
  rcases a with ⟨f1, s1, e1⟩
  rcases b with ⟨f2, s2, e2⟩
  have h2 : (f1 == f2 && (s1 == s2 && e1 == e2)) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [h2.1, h2.2.1, h2.2.2]

theorem site_beq_refl (a : Modules.Site) : (a == a) = true := by
  rcases a with ⟨f1, s1, e1⟩
  exact (show (f1 == f1 && (s1 == s1 && e1 == e1)) = true by simp)

instance : LawfulBEq Modules.Site where
  eq_of_beq h := site_eq_of_beq h
  rfl := site_beq_refl _

theorem rejection_eq_of_beq {a b : Rejection} (h : (a == b) = true) : a = b := by
  rcases a with ⟨r1, s1, p1, q1⟩
  rcases b with ⟨r2, s2, p2, q2⟩
  have h2 : (r1 == r2 && (s1 == s2 && (p1 == p2 && q1 == q2))) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

theorem rejection_beq_refl (a : Rejection) : (a == a) = true := by
  rcases a with ⟨r1, s1, p1, q1⟩
  exact (show (r1 == r1 && (s1 == s1 && (p1 == p1 && q1 == q1))) = true by simp)

instance : LawfulBEq Rejection where
  eq_of_beq h := rejection_eq_of_beq h
  rfl := rejection_beq_refl _

/-! ## The fold that keeps a first minimum -/

section Fold

variable {α : Type} {lt : α → α → Bool}

/-- One step of the fold in `first`. -/
def pick (lt : α → α → Bool) (best : Option α) (a : α) : Option α :=
  match best with
  | none => some a
  | some b => if lt a b then some a else best

theorem first_eq (src : Source) (steps : List LayoutStep) :
    first src steps = (eligible src steps).foldl (pick (earlier src)) none := by
  unfold first
  congr 1
  funext best a
  cases best <;> rfl

/-- `c` occurs in `xs` with every earlier element strictly after it and
no later element strictly before it. -/
def Least (lt : α → α → Bool) (xs : List α) (c : α) : Prop :=
  ∃ prior rest, xs = prior ++ c :: rest ∧ (∀ a ∈ prior, lt c a = true) ∧ (∀ a ∈ rest, lt a c = false)

theorem pick_cases (lt : α → α → Bool) (init : Option α) (x b : α) (h : pick lt init x = some b) :
    b = x ∨ init = some b := by
  cases init with
  | none => exact .inl (Option.some.inj h).symm
  | some c =>
    unfold pick at h
    by_cases hl : lt x c = true
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      exact .inl h.symm
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr h

theorem pick_some (b a : α) : ∃ c, pick lt (some b) a = some c := by
  unfold pick
  by_cases h : lt a b = true
  · exact ⟨a, by simp only [h, ↓reduceIte]⟩
  · exact ⟨b, by simp only [h, Bool.false_eq_true, ↓reduceIte]⟩

theorem fold_isSome : ∀ (xs : List α) (b : α), ∃ c, xs.foldl (pick lt) (some b) = some c
  | [], b => ⟨b, rfl⟩
  | x :: xs, b => by
    rw [List.foldl_cons]
    obtain ⟨c, hc⟩ := pick_some (lt := lt) b x
    rw [hc]
    exact fold_isSome xs c

theorem fold_mem : ∀ (xs : List α) (init : Option α) (c : α),
    xs.foldl (pick lt) init = some c → init = some c ∨ c ∈ xs
  | [], _, _, h => .inl h
  | x :: xs, init, c, h => by
    rw [List.foldl_cons] at h
    rcases fold_mem xs _ c h with e | e
    · rcases pick_cases lt init x c e with e' | e'
      · rw [e']
        exact .inr List.mem_cons_self
      · exact .inl e'
    · exact .inr (List.mem_cons_of_mem _ e)

theorem fold_keep : ∀ (xs : List α) (c : α), (∀ a ∈ xs, lt a c = false) →
    xs.foldl (pick lt) (some c) = some c
  | [], _, _ => rfl
  | x :: xs, c, h => by
    rw [List.foldl_cons]
    have hx : pick lt (some c) x = some c := by
      simp only [pick, h x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    rw [hx]
    exact fold_keep xs c (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The fold keeps the first of the least elements of a strict weak order. -/
theorem fold_least (trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (cotrans : ∀ a b c, lt a b = true → lt a c = true ∨ lt c b = true) :
    ∀ (xs : List α) (b c : α), xs.foldl (pick lt) (some b) = some c → Least lt (b :: xs) c
  | [], b, c, h => by
    have e : b = c := Option.some.inj h
    subst e
    exact ⟨[], [], rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, b, c, h => by
    rw [List.foldl_cons] at h
    by_cases hx : lt x b = true
    · have hp : pick lt (some b) x = some x := by simp only [pick, hx, ↓reduceIte]
      rw [hp] at h
      obtain ⟨prior, rest, he, hpr, hre⟩ := fold_least trans cotrans xs x c h
      refine ⟨b :: prior, rest, by simp [he], ?_, hre⟩
      intro a ha
      rcases List.mem_cons.mp ha with e | ha
      · rw [e]
        cases prior with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [← he.1]
          exact hx
        | cons q prior' =>
          simp only [List.cons_append, List.cons.injEq] at he
          have hq : lt q b = true := by rw [← he.1]; exact hx
          exact trans _ _ _ (hpr q List.mem_cons_self) hq
      · exact hpr a ha
    · have hp : pick lt (some b) x = some b := by
        simp only [pick, hx, Bool.false_eq_true, ↓reduceIte]
      rw [hp] at h
      obtain ⟨prior, rest, he, hpr, hre⟩ := fold_least trans cotrans xs b c h
      cases prior with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨e1, e2⟩ := he
        subst e1
        subst e2
        refine ⟨[], x :: xs, rfl, fun _ h => absurd h List.not_mem_nil, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with e | ha
        · rw [e]
          simpa using hx
        · exact hre a ha
      | cons q prior' =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨e1, he⟩ := he
        subst e1
        refine ⟨b :: x :: prior', rest, by simp [he], ?_, hre⟩
        intro a ha
        rcases List.mem_cons.mp ha with e | ha
        · rw [e]
          exact hpr _ List.mem_cons_self
        · rcases List.mem_cons.mp ha with e | ha
          · rw [e]
            rcases cotrans c b x (hpr _ List.mem_cons_self) with h1 | h1
            · exact h1
            · exact absurd h1 hx
          · exact hpr a (List.mem_cons_of_mem _ ha)

/-- Folds whose comparisons agree on the elements they compare agree. -/
theorem fold_congr {lt' : α → α → Bool} (S : α → Prop)
    (agree : ∀ a b, S a → S b → lt a b = lt' a b) :
    ∀ (xs : List α) (init : Option α), (∀ a ∈ xs, S a) → (∀ b, init = some b → S b) →
      xs.foldl (pick lt) init = xs.foldl (pick lt') init
  | [], _, _, _ => rfl
  | x :: xs, init, hx, hi => by
    rw [List.foldl_cons, List.foldl_cons]
    have hs : pick lt init x = pick lt' init x := by
      cases init with
      | none => rfl
      | some b => simp only [pick, agree x b (hx x List.mem_cons_self) (hi b rfl)]
    rw [hs]
    apply fold_congr S agree xs _ (fun a ha => hx a (List.mem_cons_of_mem _ ha))
    intro b hb
    rcases pick_cases lt' init x b hb with e | e
    · rw [e]
      exact hx x List.mem_cons_self
    · exact hi b e

end Fold

/-! ## Source order -/

theorem earlier_irrefl (src : Source) (a : Candidate) : earlier src a a = false := by
  first
  | (simp only [earlier, decide_eq_false_iff_not]; omega)
  | simp [earlier]

theorem earlier_trans (src : Source) :
    ∀ a b c, earlier src a b = true → earlier src b c = true → earlier src a c = true := by
  intro a b c h1 h2
  simp only [earlier, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem earlier_cotrans (src : Source) :
    ∀ a b c, earlier src a b = true → earlier src a c = true ∨ earlier src c b = true := by
  intro a b c h
  simp only [earlier, decide_eq_true_eq] at h ⊢
  omega

theorem not_earlier {src : Source} {a b : Candidate} (h : earlier src a b = false) :
    ¬(src.ordinal a.file < src.ordinal b.file ∨
      (src.ordinal a.file = src.ordinal b.file ∧ a.field.site.start < b.field.site.start)) :=
  of_decide_eq_false h

theorem minimum_law (src : Source) (steps : List LayoutStep) (c : Candidate) :
    first src steps = some c ↔ FirstAt src steps c := by
  constructor
  · intro h
    rw [first_eq] at h
    unfold FirstAt
    cases hxs : eligible src steps with
    | nil =>
      rw [hxs] at h
      simp at h
    | cons x xs =>
      rw [hxs, List.foldl_cons] at h
      exact fold_least (earlier_trans src) (earlier_cotrans src) xs x c h
  · rintro ⟨prior, rest, he, hpr, hre⟩
    rw [first_eq, he, List.foldl_append, List.foldl_cons]
    have hc : pick (earlier src) (prior.foldl (pick (earlier src)) none) c = some c := by
      cases hp : prior.foldl (pick (earlier src)) none with
      | none => rfl
      | some b =>
        have hb : b ∈ prior := by
          rcases fold_mem prior none b hp with e | e
          · cases e
          · exact e
        simp only [pick, hpr b hb, ↓reduceIte]
    rw [hc]
    exact fold_keep rest c hre

theorem first_some {src : Source} {steps : List LayoutStep} {c : Candidate}
    (h : c ∈ eligible src steps) : ∃ b, first src steps = some b := by
  rw [first_eq]
  cases hxs : eligible src steps with
  | nil =>
    rw [hxs] at h
    exact absurd h List.not_mem_nil
  | cons x xs =>
    rw [List.foldl_cons]
    exact fold_isSome xs x

theorem first_least {src : Source} {steps : List LayoutStep} {c : Candidate}
    (h : FirstAt src steps c) :
    c ∈ eligible src steps ∧ ∀ g ∈ eligible src steps, earlier src g c = false := by
  obtain ⟨prior, rest, he, hpr, hre⟩ := h
  rw [he]
  refine ⟨List.mem_append_right _ List.mem_cons_self, ?_⟩
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · cases e : earlier src g c
    · rfl
    · have bad := earlier_trans src _ _ _ (hpr g hg) e
      rw [earlier_irrefl] at bad
      cases bad
  · rcases List.mem_cons.mp hg with e | hg
    · rw [e]
      exact earlier_irrefl src c
    · exact hre g hg

/-! ## Agreement -/

theorem filterMap_agree {α β : Type} {xs : List α} {f g : α → Option β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

theorem eligible_congr {a b : Source} {steps : List LayoutStep}
    (h : ∀ key ∈ keys steps, a.records key = b.records key) :
    eligible a steps = eligible b steps := by
  simp only [eligible]
  rw [EntryChange.flatMap_agree h]

theorem first_congr {a b : Source} {steps : List LayoutStep} (h : Correspond a b steps) :
    first a steps = first b steps := by
  rw [first_eq, first_eq, ← eligible_congr h.1]
  exact fold_congr (· ∈ eligible a steps) (fun x y hx hy => h.2 x hx y hy) _ none
    (fun _ hx => hx) (fun _ e => by cases e)

theorem report_congr {a b : Source} {steps : List LayoutStep} (h : Correspond a b steps) :
    report a steps = report b steps := by
  unfold report
  rw [first_congr h]

theorem reports_law : ∀ (a b : Source) (inv inv' : Inventory) (roots roots' : List Ty),
    roots = roots' →
    (∀ t ∈ roots, LayoutSearch.search inv .belowRoot t = LayoutSearch.search inv' .belowRoot t) →
    CorrespondOn a b inv roots → faults a inv roots = faults b inv' roots' := by
  intro a b inv inv' roots roots' hr hs hc
  subst hr
  unfold faults
  rw [filterMap_agree]
  intro t ht
  rw [← hs t ht]
  cases h : LayoutSearch.search inv .belowRoot t with
  | found r => exact report_congr (hc t ht r h)
  | blocked _ => rfl
  | done => rfl

/-! ## Selection -/

theorem mem_identities {steps : List LayoutStep} {id : DeclId} :
    id ∈ identities steps ↔ ∃ s ∈ steps, ∃ ts cs fas fs, s.owner = .named id ts cs fas fs := by
  unfold identities
  rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨owner, index, child⟩, hs, h⟩
    cases owner with
    | named d ts cs fas fs =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, hs, ts, cs, fas, fs, rfl⟩
    | _ => simp at h
  · rintro ⟨s, hs, ts, cs, fas, fs, ho⟩
    exact ⟨s, hs, by simp [ho]⟩

theorem mem_keys {steps : List LayoutStep} {k : Key} :
    k ∈ keys steps ↔ ∃ s ∈ steps, ∃ m name ts cs fas fs,
      s.owner = .named (.program m name) ts cs fas fs ∧ k = (.program m name, s.index) := by
  unfold keys
  rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨owner, index, child⟩, hs, h⟩
    cases owner with
    | named d ts cs fas fs =>
      cases d with
      | program m name =>
        simp only [Option.some.injEq] at h
        exact ⟨_, hs, m, name, ts, cs, fas, fs, rfl, h.symm⟩
      | prelude n => simp at h
      | host n => simp at h
    | _ => simp at h
  · rintro ⟨s, hs, m, name, ts, cs, fas, fs, ho, rfl⟩
    exact ⟨s, hs, by simp [ho]⟩

theorem ordinals_law : ∀ (steps : List LayoutStep) (m : ModId) (name : String) (i : Nat),
    (DeclId.program m name, i) ∈ keys steps ↔
      ∃ s ∈ steps, ∃ ts cs fas fs, s.owner = .named (.program m name) ts cs fas fs ∧ s.index = i := by
  intro steps m name i
  rw [mem_keys]
  constructor
  · rintro ⟨s, hs, m', name', ts, cs, fas, fs, ho, he⟩
    simp only [Prod.mk.injEq, DeclId.program.injEq] at he
    obtain ⟨⟨e1, e2⟩, e3⟩ := he
    subst e1 e2 e3
    exact ⟨s, hs, ts, cs, fas, fs, ho, rfl⟩
  · rintro ⟨s, hs, ts, cs, fas, fs, ho, rfl⟩
    exact ⟨s, hs, m, name, ts, cs, fas, fs, ho, rfl⟩

theorem records_law : ∀ (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (ds : List (ModId × FileId × DeclView)) (m : ModId) (name : String) (i : Nat),
    fields pr l3 p ds (.program m name, i) =
      ds.filterMap fun (n, file, d) =>
        if m == n && name == d.name then
          (d.fields.filter (!·.payload) ++
            d.variants.flatMap fun v => d.fields.filter (·.variant == some v))[i]?.map fun f =>
            ⟨n, file, f, resolved (NameScope.of pr l3 p n file d) f⟩
        else none := by
  intro pr l3 p ds m name i
  unfold fields writtenFields
  apply filterMap_agree
  rintro ⟨n, file, d⟩ _
  have e : (DeclId.program m name == DeclId.program n d.name) = (m == n && name == d.name) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, DeclId.program.injEq, Bool.and_eq_true])
  simp only [e]

theorem resolution_law : ∀ (sc : NameScope) (f : FieldView) (id : DeclId),
    id ∈ resolved sc f ↔ NamesNominal sc f id := by
  intro sc f id
  unfold resolved NamesNominal
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨tok, ht, h⟩
    cases tok with
    | name q k =>
      refine ⟨q, k, ht, ?_⟩
      dsimp only at h
      generalize lookup sc (typeNameUse q none f.site) = res at h ⊢
      split at h <;> (try cases h) <;> rfl
    | _ => simp at h
  · rintro ⟨q, k, ht, h⟩
    refine ⟨.name q k, ht, ?_⟩
    dsimp only
    generalize lookup sc (typeNameUse q none f.site) = res at h ⊢
    split at h
    all_goals first
      | (subst h; rfl)
      | exact h.elim

theorem candidates_law : ∀ (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (steps : List LayoutStep) (m : ModId) (file : FileId) (f : FieldView),
    CycleField pr l3 p steps m file f ↔
      ∃ c ∈ eligible (source pr l3 p p.nominals p.unitOrdinal) steps,
        c.owner = m ∧ c.file = file ∧ c.field = f := by
  intro pr l3 p steps m file f
  constructor
  · rintro ⟨d, hd, ⟨s, hs, ts, cs, fas, fs, ho, hf⟩, ⟨s', hs', id, ts', cs', fas', fs', ho', hn⟩⟩
    refine ⟨⟨m, file, f, resolved (NameScope.of pr l3 p m file d) f⟩, ?_, rfl, rfl, rfl⟩
    simp only [eligible, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨(.program m d.name, s.index), mem_keys.mpr ⟨s, hs, m, d.name, ts, cs, fas, fs, ho, rfl⟩, ?_⟩, ?_⟩
    · show _ ∈ fields pr l3 p p.nominals _
      unfold fields
      rw [List.mem_filterMap]
      refine ⟨(m, file, d), hd, ?_⟩
      have hw : (writtenFields d)[s.index]? = some f := hf
      simp [hw]
    · rw [List.any_eq_true]
      exact ⟨id, (resolution_law _ f id).mpr hn,
        List.contains_iff_mem.mpr (mem_identities.mpr ⟨s', hs', ts', cs', fas', fs', ho'⟩)⟩
  · rintro ⟨c, hc, rfl, rfl, rfl⟩
    simp only [eligible, List.mem_filter, List.mem_flatMap, List.any_eq_true] at hc
    obtain ⟨⟨key, hkey, hrec⟩, x, hx, hcont⟩ := hc
    obtain ⟨s, hs, m', n', ts, cs, fas, fs, ho, rfl⟩ := mem_keys.mp hkey
    change c ∈ fields pr l3 p p.nominals _ at hrec
    unfold fields at hrec
    rw [List.mem_filterMap] at hrec
    obtain ⟨⟨n, file, d⟩, hd, h⟩ := hrec
    dsimp only at h
    by_cases e : (DeclId.program m' n' == DeclId.program n d.name) = true
    · rw [ite_eq_left e, Option.map_eq_some_iff] at h
      obtain ⟨fv, hfv, rfl⟩ := h
      simp only [beq_iff_eq, DeclId.program.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨s'', hs'', ts'', cs'', ho''⟩ := mem_identities.mp (List.contains_iff_mem.mp hcont)
      exact ⟨d, hd, ⟨s, hs, ts, cs, fas, fs, ho, hfv⟩,
        ⟨s'', hs'', x, ts'', cs'', ho'', (resolution_law _ fv x).mp hx⟩⟩
    · rw [ite_eq_right e] at h
      cases h

/-! ## Issued reports -/

theorem mem_starts {inv : Inventory} {ds : List (ModId × FileId × DeclView)} {m : ModId} {t : Ty} :
    t ∈ starts inv ds m ↔ Start ds inv m t := by
  unfold starts Start
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, file, d⟩, hm, h⟩
    by_cases e : m = n
    · subst e
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨decl, get, rfl⟩ := h
      exact ⟨file, d, decl, hm, get, rfl⟩
    · simp [e] at h
  · rintro ⟨file, d, decl, hm, get, rfl⟩
    exact ⟨(m, file, d), hm, by simp [get]⟩

theorem issued_law : ∀ (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (inv : Inventory)
    (ds : List (ModId × FileId × DeclView)) (order : FileId → Nat) (m : ModId) (r : Rejection),
    r ∈ layoutCycleFaults pr l3 p inv ds order m ↔
      ∃ t result, Start ds inv m t ∧ LayoutSearch.search inv .belowRoot t = .found result ∧
        report (source pr l3 p ds order) result.cycle = some r := by
  intro pr l3 p inv ds order m r
  unfold layoutCycleFaults faults
  rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    cases hs : LayoutSearch.search inv .belowRoot t with
    | found result =>
      rw [hs] at h
      exact ⟨t, result, mem_starts.mp ht, hs, h⟩
    | blocked b =>
      rw [hs] at h
      simp at h
    | done =>
      rw [hs] at h
      simp at h
  · rintro ⟨t, result, start, hs, h⟩
    refine ⟨t, mem_starts.mpr start, ?_⟩
    rw [hs]
    exact h

/-! ## A written field on every returning cycle -/

theorem size_mem {c : Ty} : ∀ {ts : List Ty}, c ∈ ts → sizeOf c < sizeOf ts
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    simp only [List.cons.sizeOf_spec]
    rcases List.mem_cons.mp h with e | h
    · subst e
      omega
    · have := size_mem h
      omega

theorem size_lt {c : Ty} {id : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {fs : List FnTy} (h : c ∈ ts) :
    sizeOf c < sizeOf (Ty.named id ts cs fas fs) := by
  have := size_mem h
  simp only [Ty.named.sizeOf_spec]
  omega

theorem no_steps {inv : Inventory} {c : Ty} (h : ownedStepTys inv c = []) :
    layoutStepTys inv c = [] := by
  rcases RootCycles.layout_cases inv c with e | e
  · rw [e]
    exact h
  · exact e

theorem step_child {inv : Inventory} {t c : Ty} {i : Nat} {name : Option String}
    (get : (layoutFieldSteps inv t)[i]? = some (c, name)) : c ∈ layoutStepTys inv t := by
  rw [← RootCycles.fieldSteps_fst]
  exact List.mem_map.mpr ⟨(c, name), List.mem_of_getElem? get, rfl⟩

theorem named_of_step {inv : Inventory} {t c : Ty} (mem : c ∈ layoutStepTys inv t) :
    ∃ id ts cs fas fs, t = .named id ts cs fas fs := by
  cases t with
  | named id ts cs fas fs => exact ⟨id, ts, cs, fas, fs, rfl⟩
  | _ =>
    exfalso
    have h := RootCycles.layout_owned mem
    simp [ownedStepTys] at h

/-- The step's field belongs to a program declaration and its elaborated
type starts with the nominal `x`, which the substituted child keeps. -/
def Written (inv : Inventory) (t : Ty) (i : Nat) (c : Ty) : Prop :=
  ∃ m n ts cs fas fs decl f x us ds gas gs, t = .named (.program m n) ts cs fas fs ∧ inv.find? (.program m n) = some decl ∧
    decl.allFields[i]? = some f ∧ f.ty = .named x us ds gas gs ∧ c = (Ty.named x us ds gas gs).subst ts cs fas fs

/-- Each layout step comes from a program field with a nominal head,
enters a type argument, or reaches a type with no layout step. -/
theorem step_kind {inv : Inventory} (program : ProgramInventory inv) {t c : Ty} {i : Nat}
    {name : Option String} (get : (layoutFieldSteps inv t)[i]? = some (c, name)) :
    Written inv t i c ∨ sizeOf c < sizeOf t ∨ layoutStepTys inv c = [] := by
  have mem := step_child get
  obtain ⟨id, ts, cs, fas, fs, rfl⟩ := named_of_step mem
  by_cases hf : (rowOf inv (.named id ts cs fas fs)).layout = .fieldsInSequence ∨
      (rowOf inv (.named id ts cs fas fs)).layout = .tagThenPayloads
  · cases hd : inv.find? id with
    | none =>
      have empty : layoutFieldSteps inv (.named id ts cs fas fs) = [] := by
        unfold layoutFieldSteps
        rcases hf with e | e <;> simp [e, Inventory.declOf, hd]
      rw [empty] at get
      simp at get
    | some decl =>
      have eq : layoutFieldSteps inv (.named id ts cs fas fs) =
          decl.allFields.map fun f => (f.ty.subst ts cs fas fs, some f.name) := by
        unfold layoutFieldSteps
        rcases hf with e | e <;> simp [e, Inventory.declOf, hd]
      rw [eq, List.getElem?_map, Option.map_eq_some_iff] at get
      obtain ⟨f, hf', he⟩ := get
      have hc : c = f.ty.subst ts cs := (congrArg Prod.fst he).symm
      obtain ⟨own, peq⟩ := program
      have row := find_mem hd
      rw [peq] at row
      rcases List.mem_append.mp row with fixed | source
      · rcases PartTypes.fixed_step (inv := inv) (ts := ts) (cs := cs) ⟨own, peq⟩ fixed
            (List.mem_of_getElem? hf') with arg | leaf
        · right; left
          rw [hc]
          exact size_lt arg
        · right; right
          rw [hc]
          exact no_steps leaf
      · obtain ⟨⟨m, n, d0⟩, _, e2⟩ := List.mem_map.mp source
        have hid : id = .program m n := (congrArg Prod.fst e2).symm
        subst hid
        cases hty : f.ty with
        | named x us ds gas gs =>
          exact .inl ⟨m, n, ts, cs, fas, fs, decl, f, x, us, ds, gas, gs, rfl, hd, hf', hty, by rw [hc, hty]⟩
        | param j =>
          rw [hty, Ty.subst] at hc
          by_cases hj : j < ts.length
          · right; left
            rw [hc]
            exact size_lt (getD_mem hj _)
          · right; right
            rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
              Option.getD_none]
            apply no_steps
            rfl
        | int b s =>
          right; right
          rw [hc, hty]
          apply no_steps
          rfl
        | float b =>
          right; right
          rw [hc, hty]
          apply no_steps
          rfl
        | unit =>
          right; right
          rw [hc, hty]
          apply no_steps
          rfl
        | run b e =>
          right; right
          rw [hc, hty]
          apply no_steps
          rfl
  · right; left
    unfold layoutStepTys at mem
    generalize e : (rowOf inv (.named id ts cs fas fs)).layout = cell at mem hf
    cases cell
    all_goals first
      | exact absurd (Or.inl rfl) hf
      | exact absurd (Or.inr rfl) hf
      | exact size_lt (List.mem_of_mem_take mem)
      | exact absurd mem List.not_mem_nil

theorem trace_steps {inv : Inventory} {a b : Ty} {steps : List LayoutStep}
    (tr : LayoutTrace inv a steps b) :
    ∀ s ∈ steps, ∃ name, (layoutFieldSteps inv s.owner)[s.index]? = some (s.child, name) := by
  induction steps generalizing a with
  | nil =>
    intro s hs
    exact absurd hs List.not_mem_nil
  | cons x xs ih =>
    obtain ⟨ho, ⟨name, h⟩, rest⟩ := tr
    intro s hs
    rcases List.mem_cons.mp hs with e | hs
    · rw [e, ho]
      exact ⟨name, h⟩
    · exact ih rest s hs

theorem trace_next {inv : Inventory} {a b : Ty} {steps : List LayoutStep}
    (tr : LayoutTrace inv a steps b) :
    ∀ s ∈ steps, s.child = b ∨ ∃ s' ∈ steps, s'.owner = s.child := by
  induction steps generalizing a with
  | nil =>
    intro s hs
    exact absurd hs List.not_mem_nil
  | cons x xs ih =>
    obtain ⟨-, -, rest⟩ := tr
    intro s hs
    rcases List.mem_cons.mp hs with e | hs
    · rw [e]
      cases xs with
      | nil => exact .inl rest
      | cons y ys =>
        obtain ⟨hy, -, -⟩ := rest
        exact .inr ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hy⟩
    · rcases ih rest s hs with e | ⟨s', hs', e⟩
      · exact .inl e
      · exact .inr ⟨s', List.mem_cons_of_mem _ hs', e⟩

theorem trace_size {inv : Inventory} {a b : Ty} {steps : List LayoutStep}
    (tr : LayoutTrace inv a steps b) (down : ∀ s ∈ steps, sizeOf s.child < sizeOf s.owner) :
    sizeOf b + steps.length ≤ sizeOf a := by
  induction steps generalizing a with
  | nil =>
    have e : a = b := tr
    subst e
    simp
  | cons x xs ih =>
    obtain ⟨ho, -, rest⟩ := tr
    have h1 := ih rest (fun s hs => down s (List.mem_cons_of_mem _ hs))
    have h2 := down x List.mem_cons_self
    rw [ho] at h2
    simp only [List.length_cons]
    omega

/-- Type depth: a returning cycle cannot only descend into arguments. -/
theorem written_step {inv : Inventory} (program : ProgramInventory inv) {u : Ty}
    {cycle : List LayoutStep} (ne : cycle ≠ []) (tr : LayoutTrace inv u cycle u) :
    ∃ s ∈ cycle, Written inv s.owner s.index s.child ∧ ∃ s' ∈ cycle, s'.owner = s.child := by
  obtain ⟨x0, xs0, rfl⟩ : ∃ x0 xs0, cycle = x0 :: xs0 := by
    cases cycle with
    | nil => exact (ne rfl).elim
    | cons x xs => exact ⟨x, xs, rfl⟩
  have steps := trace_steps tr
  have first_owner : x0.owner = u := by
    obtain ⟨hx, -, -⟩ := tr
    exact hx
  have next (s : LayoutStep) (hs : s ∈ x0 :: xs0) : ∃ s' ∈ x0 :: xs0, s'.owner = s.child := by
    rcases trace_next tr s hs with e | found
    · exact ⟨x0, List.mem_cons_self, first_owner.trans e.symm⟩
    · exact found
  by_cases good : ∃ s ∈ x0 :: xs0, Written inv s.owner s.index s.child
  · obtain ⟨s, hs, w⟩ := good
    exact ⟨s, hs, w, next s hs⟩
  · exfalso
    have down : ∀ s ∈ x0 :: xs0, sizeOf s.child < sizeOf s.owner := by
      intro s hs
      obtain ⟨name, h⟩ := steps s hs
      rcases step_kind program h with w | lt | leaf
      · exact (good ⟨s, hs, w⟩).elim
      · exact lt
      · obtain ⟨s', hs', e⟩ := next s hs
        obtain ⟨name', h'⟩ := steps s' hs'
        have mem := step_child h'
        rw [e, leaf] at mem
        exact absurd mem List.not_mem_nil
    have size := trace_size tr down
    simp only [List.length_cons] at size
    omega

/-- The ordinal of an elaborated field is the ordinal of its written field. -/
theorem elaborate_allFields (sc : NameScope) (d : DeclView) :
    (elaborate sc d).allFields = (writtenFields d).map fun x =>
      ({ name := x.name, ty := elabTy! sc none x.ty, readonly := x.readonly } : Field) := by
  simp [Decl.allFields, elaborate, writtenFields, List.map_append, List.flatMap_map,
    List.map_flatMap]

/-- Every returning cycle has an eligible written field. -/
theorem cycle_field {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    (decls : Declarations (Inventory.ofProgram pr l3 p)) {u : Ty} {cycle : List LayoutStep}
    (ne : cycle ≠ []) (tr : LayoutTrace (Inventory.ofProgram pr l3 p) u cycle u) :
    ∃ m file f, CycleField pr l3 p cycle m file f := by
  obtain ⟨s, hs, ⟨m, n, ts, cs, fas, fs, decl, f, x, us, ds, gas, gs, ho, hd, hf, hty, hc⟩, s', hs', e⟩ :=
    written_step (inv := Inventory.ofProgram pr l3 p) decls.1 ne tr
  obtain ⟨-, file, dv, hn, rfl, rfl⟩ := PartTypes.program_entry hd
  rw [elaborate_allFields, List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨fv, hfv, rfl⟩ := hf
  have read : elabTy (NameScope.of pr l3 p m file dv) none default fv.ty = .ok (.named x us ds gas gs) := by
    have hty' : elabTy! (NameScope.of pr l3 p m file dv) none fv.ty = .named x us ds gas gs := hty
    unfold elabTy! at hty'
    cases h : elabTy (NameScope.of pr l3 p m file dv) none default fv.ty with
    | ok t =>
      rw [h] at hty'
      exact congrArg Except.ok hty'
    | error _ =>
      rw [h] at hty'
      cases hty'
  have read' : elabTy (NameScope.of pr l3 p m file dv) none fv.site fv.ty = .ok (.named x us ds gas gs) := by
    have eq := PartTypes.type_site lookupByRoleOnly (NameScope.of pr l3 p m file dv) none default
      fv.site fv.ty
    rw [read] at eq
    cases h : elabTy (NameScope.of pr l3 p m file dv) none fv.site fv.ty <;> rw [h] at eq <;> cases eq
    rfl
  obtain ⟨q, k, rest, dst, cls, hw, get, -, hid⟩ := PartTypes.named_head read'
  have owner : s'.owner = .named x (us.map (Ty.subst ts cs fas fs)) (ds.map (CArg.subst cs)) := by
    rw [e, hc]
    simp only [Ty.subst, substList_eq_map]
  refine ⟨m, file, fv, dv, hn, ⟨s, hs, ts, cs, fas, fs, ho, hfv⟩, ⟨s', hs', x, _, _, owner, q, k, ?_, ?_⟩⟩
  · rw [hw]
    exact List.mem_cons_self
  · rw [get]
    cases dst <;> exact hid

/-! ## The staged diagnostic -/

theorem selected_law : ∀ (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (unit : Modules.BoundUnit),
    Modules.boundUnit p = .ok unit → PassesFN6 pr l3 p →
    let inv := Inventory.ofProgram pr l3 p
    Declarations inv → (∀ m ∈ p.unitModules, type6Inventory pr l3 p m = []) →
    ∀ m t result, Start p.nominals inv m t → LayoutSearch.search inv .belowRoot t = .found result →
      LayoutSearch.Replay inv t .belowRoot result →
      ∃ r owner, report (source pr l3 p p.nominals p.unitOrdinal) result.cycle = some r ∧
        CycleDiagnostic pr l3 p unit owner result.cycle r ∧
        (Modules.Stage.semantic, r) ∈ moduleStaged pr l3 p m := by
  intro pr l3 p unit bound _ inv decls _ m t result start found replay
  obtain ⟨-, u, -, ne, tr⟩ := replay
  obtain ⟨mo, file, f, field⟩ := cycle_field (pr := pr) (l3 := l3) (p := p) decls ne tr
  obtain ⟨c, hc, -⟩ := (candidates_law pr l3 p result.cycle mo file f).mp field
  obtain ⟨best, hbest⟩ := first_some hc
  obtain ⟨hbe, least⟩ := first_least ((minimum_law _ _ _).mp hbest)
  have bestField := (candidates_law pr l3 p result.cycle best.owner best.file best.field).mpr
    ⟨best, hbe, rfl, rfl, rfl⟩
  have hord : p.unitOrdinal = unit.ordinal := by
    unfold Modules.Program.unitOrdinal
    rw [bound]
    try rfl
  have hrep : report (source pr l3 p p.nominals p.unitOrdinal) result.cycle =
      some { condRej "TYPE-2" 4 best.field.site (cycleNames result.cycle) with
        repair := some (reprStr Repair.given) } := by
    rw [report, hbest]
    try rfl
  refine ⟨_, best.owner, hrep, ⟨best.file, best.field, bestField, ?_, rfl, rfl⟩, ?_⟩
  · intro n other g hg
    obtain ⟨g', hg', -, e2, e3⟩ := (candidates_law pr l3 p result.cycle n other g).mp hg
    have h := not_earlier (least g' hg')
    change ¬(p.unitOrdinal g'.file < p.unitOrdinal best.file ∨
      (p.unitOrdinal g'.file = p.unitOrdinal best.file ∧
        g'.field.site.start < best.field.site.start)) at h
    rw [← e2, ← e3, ← hord]
    omega
  · exact RootCycles.cycle_staged
      ((issued_law pr l3 p _ p.nominals p.unitOrdinal m _).mpr ⟨t, result, start, found, hrep⟩)

end Kernel.L3.LayoutReports

namespace Kernel

open L3

/-- #1564. Every report comes from a start of the checking module, and a
replayable returning cycle gives the staged report at the earliest of
all its eligible fields. -/
theorem layoutReportsExact : LayoutReportsExact :=
  LayoutReports.Laws.mk ⟨LayoutReports.reports_law⟩
    ⟨fun _ _ => LayoutReports.mem_identities, LayoutReports.ordinals_law,
      fun _ => ⟨dedup_nodup _, dedup_nodup _⟩, LayoutReports.records_law,
      LayoutReports.resolution_law, LayoutReports.candidates_law, LayoutReports.minimum_law⟩
    LayoutReports.issued_law LayoutReports.selected_law

/-- With search (#1563) and reporting proved, `LayoutCyclesBelow` waits
only for field retention (#1562). -/
theorem layoutCyclesBelow_of_fields (fields : LayoutFieldsRetained) : LayoutCyclesBelow :=
  layoutCyclesBelow_of_parts fields layoutReportsExact

end Kernel
