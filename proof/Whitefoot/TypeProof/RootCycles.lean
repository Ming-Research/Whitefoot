import Whitefoot.TypeProof.Roots
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.Capabilities
import Whitefoot.TypeProof.Instances
import Whitefoot.TypeProof.ModuleReports

/-! # A layout cycle below a root lies below an open instance

Part 7's seventh item. A layout step of a substituted program nominal is
the substituted step of its open instance, so a path from a concrete root
either stays above the actual arguments or enters one of them, a smaller
type. A path that stays above them visits finitely many open types, by the
finiteness of owned parts, so it repeats one: a cycle below the open
instance. The module verdicts exclude that cycle through
`LayoutCyclesBelow`.
-/

namespace Kernel.L3
namespace RootCycles

open PartTypes

variable {inv : Inventory} {t u : Ty} {n c : Nat}

/-! ## Layout steps and owned steps -/

/-- The parts cell a layout cell expands. -/
private def cellsAgree (r : TypeRow) : Bool :=
  match r.layout with
  | .fieldsInSequence | .tagThenPayloads => r.parts == .fieldsOwned || r.parts == .payloadFieldsOwned
  | .elementsRepeated | .elementsRepeatedThenWord | .elementsRepeatedThenTwoWords =>
    r.parts == .elementsOwned
  | _ => true

private theorem rowOf_agrees (inv : Inventory) (t : Ty) : cellsAgree (rowOf inv t) = true := by
  unfold rowOf
  split
  any_goals rfl
  split
  · rename_i r hr
    unfold namedRow at hr
    split at hr <;> (try split at hr) <;> cases hr <;> rfl
  · split
    · unfold classRow
      split <;> (try split) <;> (try split) <;> rfl
    · rfl

private theorem field_parts (inv : Inventory) (t : Ty)
    (h : (rowOf inv t).layout = .fieldsInSequence ∨ (rowOf inv t).layout = .tagThenPayloads) :
    (rowOf inv t).parts = .fieldsOwned ∨ (rowOf inv t).parts = .payloadFieldsOwned := by
  have cell := rowOf_agrees inv t
  unfold cellsAgree at cell
  rcases h with e | e <;> simp only [e, Bool.or_eq_true, beq_iff_eq] at cell <;> exact cell

private theorem element_parts (inv : Inventory) (t : Ty)
    (h : (rowOf inv t).layout = .elementsRepeated ∨ (rowOf inv t).layout = .elementsRepeatedThenWord ∨
      (rowOf inv t).layout = .elementsRepeatedThenTwoWords) :
    (rowOf inv t).parts = .elementsOwned := by
  have cell := rowOf_agrees inv t
  unfold cellsAgree at cell
  rcases h with e | e | e <;> simp only [e, beq_iff_eq] at cell <;> exact cell

/-- A layout cell that reads parts reads the owned parts; every other
cell reads none. -/
theorem layout_cases (inv : Inventory) (t : Ty) :
    layoutStepTys inv t = ownedStepTys inv t ∨ layoutStepTys inv t = [] := by
  cases t with
  | named d ts cs =>
    unfold layoutStepTys
    cases e : (rowOf inv (.named d ts cs)).layout
    case fieldsInSequence => exact .inl rfl
    case tagThenPayloads => exact .inl rfl
    case elementsRepeated =>
      left
      rw [ownedStepTys, element_parts inv _ (.inl e)]
      rfl
    case elementsRepeatedThenWord =>
      left
      rw [ownedStepTys, element_parts inv _ (.inr (.inl e))]
      rfl
    case elementsRepeatedThenTwoWords =>
      left
      rw [ownedStepTys, element_parts inv _ (.inr (.inr e))]
      rfl
    all_goals exact .inr rfl
  | int b s =>
    right
    unfold layoutStepTys
    cases (rowOf inv (.int b s)).layout <;> rfl
  | float b =>
    right
    unfold layoutStepTys
    cases (rowOf inv (.float b)).layout <;> rfl
  | unit =>
    right
    unfold layoutStepTys
    cases (rowOf inv .unit).layout <;> rfl
  | param k =>
    right
    unfold layoutStepTys
    cases (rowOf inv (.param k)).layout <;> rfl
  | run b e =>
    right
    unfold layoutStepTys
    cases (rowOf inv (.run b e)).layout <;> rfl

theorem layout_owned (h : u ∈ layoutStepTys inv t) : u ∈ ownedStepTys inv t := by
  rcases layout_cases inv t with e | e <;> rw [e] at h
  · exact h
  · cases h

theorem layoutReach_owned (path : Reach (layoutStepTys inv) t u) : OwnedPart inv t u := by
  unfold OwnedPart
  induction path with
  | refl => exact Reach.refl _
  | step _ _ _ edge _ ih => exact Reach.step _ _ _ (layout_owned edge) ih

theorem layoutStep_applied (decls : Declarations inv) (ok : Applied inv t ∧ Scoped n c t)
    (edge : u ∈ layoutStepTys inv t) : Applied inv u ∧ Scoped n c u :=
  ownedPart_applied decls ok (Reach.step _ _ _ (layout_owned edge) (Reach.refl _))

/-- The fields of a layout cell are the owned parts of its fields cell. -/
private theorem fields_layout {d : DeclId} {ts : List Ty} {cs : List CArg}
    (cell : (rowOf inv (.named d ts cs)).layout = .fieldsInSequence ∨
      (rowOf inv (.named d ts cs)).layout = .tagThenPayloads) :
    layoutStepTys inv (.named d ts cs) = declFieldTys inv (.named d ts cs) ts cs := by
  have parts := field_parts inv _ cell
  rcases cell with e | e <;> simp only [layoutStepTys, e] <;>
    rcases parts with q | q <;> simp only [ownedStepTys, q, partsStepTys]

/-- The walk of `layoutCycles` reads the same steps, each with its field. -/
theorem fieldSteps_fst (inv : Inventory) (t : Ty) :
    (layoutFieldSteps inv t).map Prod.fst = layoutStepTys inv t := by
  have fallback :
      ((layoutStepTys inv t).map fun x => (x, (none : Option String))).map Prod.fst =
        layoutStepTys inv t := by
    rw [List.map_map]
    exact List.map_id _
  unfold layoutFieldSteps
  cases e : (rowOf inv t).layout
  case fieldsInSequence =>
    cases t with
    | named d ts cs =>
      simp only []
      rw [fields_layout (.inl e), declFieldTys]
      cases inv.declOf (.named d ts cs) <;> simp [List.map_map]
    | _ => exact fallback
  case tagThenPayloads =>
    cases t with
    | named d ts cs =>
      simp only []
      rw [fields_layout (.inr e), declFieldTys]
      cases inv.declOf (.named d ts cs) <;> simp [List.map_map]
    | _ => exact fallback
  all_goals exact fallback

/-! ## Substitution -/

theorem layoutStep_subst {id : DeclId} {ts : List Ty} {cs : List CArg} (decls : Declarations inv)
    (ok : Applied inv (.named id ts cs)) (σ : List Ty) (ρ : List CArg) :
    layoutStepTys inv ((Ty.named id ts cs).subst σ ρ) =
      (layoutStepTys inv (.named id ts cs)).map (Ty.subst σ ρ) := by
  have shape : (Ty.named id ts cs).subst σ ρ =
      .named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)) := by
    simp only [Ty.subst, substList_eq_map]
  have row : rowOf inv (.named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ))) =
      rowOf inv (.named id ts cs) := by simp only [rowOf, namedRow_map]
  have owned := ownedStep_subst decls ok σ ρ
  rw [shape] at owned ⊢
  unfold layoutStepTys
  rw [row]
  cases (rowOf inv (.named id ts cs)).layout
  all_goals first | exact owned | rfl | simp [List.map_take]

/-- A path from a substituted type is a substituted path from the open
type, or it enters an actual argument at a type parameter. -/
theorem layoutReach_subst (decls : Declarations inv) (ok : Applied inv t ∧ Scoped n c t)
    (σ : List Ty) (ρ : List CArg) (path : Reach (layoutStepTys inv) (t.subst σ ρ) u) :
    ∃ v, Reach (layoutStepTys inv) t v ∧ (u = v.subst σ ρ ∨
      ∃ j, v = .param j ∧ Reach (layoutStepTys inv) (σ.getD j (.param j)) u) := by
  generalize eq : Ty.subst σ ρ t = start at path
  induction path generalizing t with
  | refl => exact ⟨t, Reach.refl _, .inl eq.symm⟩
  | step x y z edge rest ih =>
    subst x
    cases t with
    | param j =>
      exact ⟨_, Reach.refl _, .inr ⟨j, rfl, Reach.step _ _ _ edge rest⟩⟩
    | named i us ds =>
      rw [layoutStep_subst decls ok.1] at edge
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp edge
      obtain ⟨w, hw, choice⟩ := ih (layoutStep_applied decls ok hv) ev
      exact ⟨w, Reach.step _ _ _ hv hw, choice⟩
    | _ =>
      have h := layout_owned edge
      simp [Ty.subst, ownedStepTys] at h

/-! ## Walks and cycles -/

theorem reach_trans {next : Ty → List Ty} {a b d : Ty} (h : Reach next a b) (k : Reach next b d) :
    Reach next a d := by
  induction h with
  | refl => exact k
  | step x y _ e _ ih => exact Reach.step x y d e (ih k)

/-- At least one layout step from `x` to `y`. -/
def Descends (inv : Inventory) (x y : Ty) : Prop :=
  ∃ w ∈ layoutStepTys inv x, Reach (layoutStepTys inv) w y

theorem Descends.reach {x y : Ty} (h : Descends inv x y) : Reach (layoutStepTys inv) x y := by
  obtain ⟨w, hw, r⟩ := h
  exact Reach.step _ _ _ hw r

theorem Descends.trans {x y z : Ty} (h : Descends inv x y) (k : Descends inv y z) : Descends inv x z := by
  obtain ⟨w, hw, r⟩ := h
  exact ⟨w, hw, reach_trans r k.reach⟩

/-- A layout path from `t` reaches a type that returns to itself. -/
def Recurs (inv : Inventory) (t : Ty) : Prop :=
  ∃ u, Reach (layoutStepTys inv) t u ∧ Descends inv u u

theorem Recurs.first (h : Recurs inv t) : ∃ t1 ∈ layoutStepTys inv t, Recurs inv t1 := by
  obtain ⟨u, path, loop⟩ := h
  cases path with
  | refl =>
    obtain ⟨w, hw, back⟩ := loop
    exact ⟨w, hw, t, back, ⟨w, hw, back⟩⟩
  | step _ t1 _ edge rest => exact ⟨t1, edge, u, rest, loop⟩

/-- The types after `t`, each a layout step of the one before, ending at `v`. -/
inductive Chain (inv : Inventory) : Ty → List Ty → Ty → Prop where
  | nil (t : Ty) : Chain inv t [] t
  | cons {t u : Ty} {xs : List Ty} {v : Ty} :
      u ∈ layoutStepTys inv t → Chain inv u xs v → Chain inv t (u :: xs) v

theorem Chain.suffix {t x v : Ty} {as bs : List Ty} (w : Chain inv t (as ++ x :: bs) v) :
    Chain inv x bs v := by
  induction as generalizing t with
  | nil =>
    rw [List.nil_append] at w
    cases w with
    | cons _ rest => exact rest
  | cons a as ih =>
    rw [List.cons_append] at w
    cases w with
    | cons _ rest => exact ih rest

theorem chain_of_reach {v e : Ty} (edge : v ∈ layoutStepTys inv t)
    (path : Reach (layoutStepTys inv) v e) :
    ∃ ys y, Chain inv t ys y ∧ e ∈ layoutStepTys inv y := by
  induction path generalizing t with
  | refl => exact ⟨[], t, .nil t, edge⟩
  | step x w _ hw _ ih =>
    obtain ⟨ys, y, chain, last⟩ := ih hw
    exact ⟨x :: ys, y, .cons edge chain, last⟩

/-- Cutting out the loops of a chain keeps its ends and drops no avoided
type into it. -/
theorem simple_chain {start : Ty} {avoid : Ty → Prop} {y : Ty} {ys : List Ty}
    (chain : Chain inv t ys y) :
    start ∈ layoutStepTys inv y → (∀ x ∈ ys, ¬ avoid x) →
      ∃ zs z, Chain inv t zs z ∧ start ∈ layoutStepTys inv z ∧ (∀ x ∈ zs, ¬ avoid x) ∧
        start ∉ zs ∧ zs.Nodup := by
  induction chain with
  | nil t =>
    intro last _
    exact ⟨[], t, .nil t, last, by simp, by simp, List.nodup_nil⟩
  | @cons t u xs v edge rest ih =>
    intro last clear
    obtain ⟨zs, z, chain, last', clear', fresh, nodup⟩ :=
      ih last (fun x hx => clear x (List.mem_cons_of_mem _ hx))
    by_cases hu : u = start
    · subst hu
      exact ⟨[], t, .nil t, edge, by simp, by simp, List.nodup_nil⟩
    · have head : ¬ avoid u := clear u List.mem_cons_self
      by_cases mem : u ∈ zs
      · obtain ⟨as, bs, rfl⟩ := List.append_of_mem mem
        have nd : (u :: bs).Nodup := (List.pairwise_append.mp nodup).2.1
        refine ⟨u :: bs, z, .cons edge chain.suffix, last', ?_, ?_, nd⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact head
          · exact clear' x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        · intro hs
          rcases List.mem_cons.mp hs with e | hs
          · exact hu e.symm
          · exact fresh (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
      · refine ⟨u :: zs, z, .cons edge chain, last', ?_, ?_, List.nodup_cons.mpr ⟨mem, nodup⟩⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact head
          · exact clear' x hx
        · intro hs
          rcases List.mem_cons.mp hs with e | hs
          · exact hu e.symm
          · exact fresh hs

mutual
theorem ty_beq_self : (t : Ty) → t.beq t = true
  | .int b s => by simp [Ty.beq]
  | .float b => by simp [Ty.beq]
  | .unit => rfl
  | .named d ts cs => by simp [Ty.beq, ty_beqList_self ts]
  | .param k => by simp [Ty.beq]
  | .run p e => by simp [Ty.beq, ty_beq_self e]

theorem ty_beqList_self : (ts : List Ty) → Ty.beqList ts ts = true
  | [] => rfl
  | t :: ts => by simp [Ty.beqList, ty_beq_self t, ty_beqList_self ts]
end

theorem ty_beq_refl (t : Ty) : (t == t) = true := ty_beq_self t

/-- A simple chain that returns to `start`, avoiding the path so far, is
found by the walk of `layoutCycles` within its length. -/
theorem cycles_found {start : Ty} (zs : List Ty) :
    ∀ {t z : Ty} {path : List (Ty × Option String)} {n : Nat},
      Chain inv t zs z → start ∈ layoutStepTys inv z → start ∉ zs → zs.Nodup →
      (∀ x ∈ zs, ∀ q ∈ path, q.1 ≠ x) → zs.length < n → layoutCycles inv start n path t ≠ [] := by
  induction zs with
  | nil =>
    intro t z path n chain last _ _ _ size
    cases chain
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at size; omega⟩
    have mem : start ∈ (layoutFieldSteps inv t).map Prod.fst := by
      rw [fieldSteps_fst]
      exact last
    obtain ⟨⟨u, fld⟩, hp, e⟩ := List.mem_map.mp mem
    have e' : u = start := e
    subst e'
    apply List.ne_nil_of_mem (a := path ++ [(u, fld)])
    simp only [layoutCycles]
    exact List.mem_flatMap.mpr ⟨(u, fld), hp, by simp [ty_beq_refl]⟩
  | cons u zs ih =>
    intro t z path n chain last fresh nodup clear size
    cases chain with
    | cons edge rest =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at size; omega⟩
    have mem : u ∈ (layoutFieldSteps inv t).map Prod.fst := by
      rw [fieldSteps_fst]
      exact edge
    obtain ⟨⟨u', fld⟩, hp, e⟩ := List.mem_map.mp mem
    have e' : u' = u := e
    subst e'
    have nd := List.nodup_cons.mp nodup
    have hne : u' ≠ start := fun h => fresh (h ▸ List.mem_cons_self)
    have b1 : (u' == start) = false := by
      cases hb : (u' == start)
      · rfl
      · exact absurd (Capabilities.eq_ty _ _ hb) hne
    have b2 : path.any (fun q => q.1 == u') = false := by
      cases hb : path.any (fun q => q.1 == u')
      · rfl
      · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hb
        exact absurd (Capabilities.eq_ty _ _ e) (clear u' List.mem_cons_self q hq)
    have clear' : ∀ x ∈ zs, ∀ q ∈ path ++ [(u', fld)], q.1 ≠ x := by
      intro x hx q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact clear x (List.mem_cons_of_mem _ hx) q hq
      · rw [List.mem_singleton.mp hq]
        intro h
        have h' : u' = x := h
        apply nd.1
        rw [h']
        exact hx
    have below := @ih _ _ _ m rest last (fun h => fresh (List.mem_cons_of_mem _ h)) nd.2 clear'
      (by simp only [List.length_cons] at size; omega)
    cases hl : layoutCycles inv start m (path ++ [(u', fld)]) u' with
    | nil => exact absurd hl below
    | cons c cs =>
      apply List.ne_nil_of_mem (a := c)
      simp only [layoutCycles]
      refine List.mem_flatMap.mpr ⟨(u', fld), hp, ?_⟩
      simp only [b1, b2, Bool.false_eq_true, ↓reduceIte, hl, List.mem_cons, true_or]

/-- Every chain `layoutCycles` reports returns to its start. -/
theorem reach_of_cycles {start : Ty} (n : Nat) :
    ∀ {path : List (Ty × Option String)} {t : Ty} {c : List (Ty × Option String)},
      c ∈ layoutCycles inv start n path t → Descends inv t start := by
  induction n with
  | zero =>
    intro path t c h
    simp [layoutCycles] at h
  | succ m ih =>
    intro path t c h
    simp only [layoutCycles] at h
    obtain ⟨⟨u, fld⟩, hp, hc⟩ := List.mem_flatMap.mp h
    have edge : u ∈ layoutStepTys inv t := by
      rw [← fieldSteps_fst]
      exact List.mem_map.mpr ⟨(u, fld), hp, rfl⟩
    simp only at hc
    split at hc
    · rename_i hb
      have e : u = start := Capabilities.eq_ty _ _ hb
      rw [← e]
      exact ⟨u, edge, Reach.refl u⟩
    · split at hc
      · cases hc
      · obtain ⟨v, hv, back⟩ := ih hc
        exact ⟨u, edge, Reach.step _ _ _ hv back⟩

theorem recurs_of_cyclicBelow (h : CyclicBelow inv t) : Recurs inv t := by
  obtain ⟨u, path, n, found⟩ := h
  cases hl : layoutCycles inv u n [] u with
  | nil => exact absurd hl found
  | cons c cs =>
    have mem : c ∈ layoutCycles inv u n [] u := by
      rw [hl]
      exact List.mem_cons_self
    exact ⟨u, path, reach_of_cycles n mem⟩

theorem layoutCycle_of_descends {w : Ty} (h : Descends inv w w) : LayoutCycle inv w := by
  obtain ⟨v, hv, back⟩ := h
  obtain ⟨ys, y, chain, last⟩ := chain_of_reach hv back
  obtain ⟨zs, z, chain', last', -, fresh, nodup⟩ :=
    simple_chain (avoid := fun _ => False) chain last (fun _ _ h => h)
  exact ⟨zs.length + 1, cycles_found zs chain' last' fresh nodup (fun _ _ _ hq => by cases hq)
    (Nat.lt_succ_self _)⟩

/-- A finite set of types in which each has a strict layout descendant
contains a type that returns to itself. -/
theorem cycle_of_cover {P : Ty → Prop} {F : List Ty} (cover : ∀ x, P x → x ∈ F) {a : Ty} (ha : P a)
    (next : ∀ x, P x → ∃ y, P y ∧ Descends inv x y) : ∃ x, P x ∧ Descends inv x x := by
  induction F generalizing P a with
  | nil => exact absurd (cover a ha) (by simp)
  | cons f F ih =>
    by_cases done : ∃ x, P x ∧ Descends inv x x
    · exact done
    · by_cases hf : P f
      · obtain ⟨y, hy, fy⟩ := next f hf
        have inner : ∀ x, (P x ∧ Descends inv f x) → x ∈ F := by
          rintro x ⟨hx, fx⟩
          refine (List.mem_cons.mp (cover x hx)).resolve_left ?_
          intro e
          subst e
          exact done ⟨x, hx, fx⟩
        obtain ⟨x, ⟨hx, _⟩, loop⟩ := ih (P := fun x => P x ∧ Descends inv f x) inner ⟨hy, fy⟩
          (fun x ⟨hx, fx⟩ =>
            let ⟨z, hz, xz⟩ := next x hx
            ⟨z, ⟨hz, fx.trans xz⟩, xz⟩)
        exact ⟨x, hx, loop⟩
      · refine ih (fun x hx => (List.mem_cons.mp (cover x hx)).resolve_left ?_) ha next
        intro e
        subst e
        exact hf hx

/-- One return of a substituted type is a strict descent of the open type
to a type with the same substitution, or a cycle inside an argument. -/
theorem descends_lift (decls : Declarations inv) {x : Ty} {σ : List Ty} {ρ : List CArg}
    (ok : Applied inv x ∧ Scoped σ.length ρ.length x)
    (loop : Descends inv (x.subst σ ρ) (x.subst σ ρ)) :
    (∃ y, Descends inv x y ∧ y.subst σ ρ = x.subst σ ρ) ∨
      ∃ j < σ.length, Recurs inv (σ.getD j (.param j)) := by
  cases x with
  | param j =>
    exact .inr ⟨j, ok.2.1 j (by simp [Ty.paramsIn]), _, Reach.refl _, loop⟩
  | named i us ds =>
    obtain ⟨w, hw, back⟩ := loop
    have hw' := hw
    rw [layoutStep_subst decls ok.1] at hw
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    have ok0 := layoutStep_applied decls ok hw0
    obtain ⟨y, hy, same | ⟨j, rfl, rest⟩⟩ := layoutReach_subst decls ok0 σ ρ back
    · exact .inl ⟨y, ⟨w0, hw0, hy⟩, same.symm⟩
    · have bound := (ownedPart_applied decls ok0 (layoutReach_owned hy)).2.1 j (by simp [Ty.paramsIn])
      exact .inr ⟨j, bound, _, rest, w0.subst σ ρ, hw', back⟩
  | _ =>
    obtain ⟨w, hw, -⟩ := loop
    have h := layout_owned hw
    simp [Ty.subst, ownedStepTys] at h

/-! ## From a concrete root to an open instance -/

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

theorem formal_root {id : DeclId} {d : Decl} {ts : List Ty} {cs : List CArg}
    (found : inv.find? id = some d) (ht : ts.length = d.tparams.length) (hc : cs.length = d.cparams) :
    (Applied inv (ownInstance id d) ∧ Scoped ts.length cs.length (ownInstance id d)) ∧
      (ownInstance id d).subst ts cs = .named id ts cs := by
  unfold ownInstance
  rw [← ht, ← hc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [applied_named]
    refine ⟨⟨d, found, by simpa using ht, .inl (by simpa using hc)⟩, ?_⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs]
  · rw [scoped_named]
    constructor
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      simpa [Scoped, Ty.paramsIn, Ty.withArgs] using List.mem_range.mp hj
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mp hj
  · rw [Ty.subst, (vars_subst ts cs).1, (vars_subst ts cs).2]

/-- A program declaration of the inventory is one of the program's
nominals. -/
theorem nominal_of_find {m : Modules.ModId} {name : String} {d : Decl}
    (found : (Inventory.ofProgram pr l3 p).find? (.program m name) = some d) :
    ∃ file dv, (m, file, dv) ∈ p.nominals ∧ dv.name = name := by
  have mem := find_mem found
  rw [Inventory.ofProgram] at mem
  rcases List.mem_append.mp mem with fixed | own
  · have table : (Prelude.decls ++ Host.decls).all
        (fun x => match x.1 with | .program .. => false | _ => true) = true := by rfl
    have bad : false = true := List.all_eq_true.mp table _ fixed
    contradiction
  · obtain ⟨⟨n, file, decl⟩, hd, eq⟩ := List.mem_filterMap.mp own
    have ref : DeclId.ofRef (.decl n decl.name) = .program n decl.name ∨
        ∃ s, DeclId.ofRef (.decl n decl.name) = .host s := by
      simp only [DeclId.ofRef]
      split
      · right
        exact ⟨_, rfl⟩
      · left
        rfl
    dsimp only at eq
    rcases ref with h | ⟨_, h⟩ <;> rw [h] at eq <;> cases eq
    exact ⟨file, decl, hd, rfl⟩

/-- A cycle below a program nominal's instance either lies inside one of
its actual arguments or repeats a type below its open instance. -/
theorem program_case (decls : Declarations (Inventory.ofProgram pr l3 p))
    (finite : ∀ t, Applied (Inventory.ofProgram pr l3 p) t → Cover (OwnedPart (Inventory.ofProgram pr l3 p) t))
    {m : Modules.ModId} {name : String} {ts : List Ty} {cs : List CArg}
    (arity : Arity (Inventory.ofProgram pr l3 p) (.program m name) ts cs)
    (below : ∀ x ∈ ts, Recurs (Inventory.ofProgram pr l3 p) x → OpenLayoutCycle pr l3 p)
    (cyc : Recurs (Inventory.ofProgram pr l3 p) (.named (.program m name) ts cs)) :
    OpenLayoutCycle pr l3 p := by
  obtain ⟨d, found, ht, hc⟩ := arity
  have consts : cs.length = d.cparams := by
    rcases hc with eq | ⟨_, r, _, e, _⟩
    · exact eq
    · cases e
  obtain ⟨okO, back⟩ := formal_root found ht consts
  obtain ⟨u, path, loop⟩ := cyc
  rw [← back] at path
  obtain ⟨v, hv, same | ⟨j, rfl, rest⟩⟩ := layoutReach_subst decls okO ts cs path
  · by_cases escape : ∃ j < ts.length, Recurs (Inventory.ofProgram pr l3 p) (ts.getD j (.param j))
    · obtain ⟨j, hj, c⟩ := escape
      exact below _ (getD_mem hj _) c
    · have cover : Cover (fun x => Reach (layoutStepTys (Inventory.ofProgram pr l3 p))
          (ownInstance (.program m name) d) x ∧ x.subst ts cs = u) :=
        (finite _ okO.1).mono fun x hx => layoutReach_owned hx.1
      have next : ∀ x, (Reach (layoutStepTys (Inventory.ofProgram pr l3 p))
          (ownInstance (.program m name) d) x ∧ x.subst ts cs = u) →
          ∃ y, (Reach (layoutStepTys (Inventory.ofProgram pr l3 p))
            (ownInstance (.program m name) d) y ∧ y.subst ts cs = u) ∧
            Descends (Inventory.ofProgram pr l3 p) x y := by
        rintro x ⟨hx, ex⟩
        have okX := ownedPart_applied decls okO (layoutReach_owned hx)
        rw [← ex] at loop
        rcases descends_lift decls okX loop with ⟨y, xy, ey⟩ | bad
        · exact ⟨y, ⟨reach_trans hx xy.reach, ey.trans ex⟩, xy⟩
        · exact absurd bad escape
      obtain ⟨F, hF⟩ := cover
      obtain ⟨w, ⟨hw, -⟩, cycle⟩ := cycle_of_cover hF ⟨hv, same.symm⟩ next
      obtain ⟨file, dv, hn, hname⟩ := nominal_of_find found
      subst hname
      exact ⟨m, file, dv, d, hn, found, w, hw, layoutCycle_of_descends cycle⟩
  · have bound := (ownedPart_applied decls okO (layoutReach_owned hv)).2.1 j (by simp [Ty.paramsIn])
    exact below _ (getD_mem bound _) ⟨u, rest, loop⟩

/-- Induction on the root: a fixed declaration's layout steps lead into its
arguments, the Option around a map's entries, or leaves. -/
theorem open_of_recurs (decls : Declarations (Inventory.ofProgram pr l3 p))
    (finite : ∀ t, Applied (Inventory.ofProgram pr l3 p) t → Cover (OwnedPart (Inventory.ofProgram pr l3 p) t))
    (t : Ty) : Applied (Inventory.ofProgram pr l3 p) t → Recurs (Inventory.ofProgram pr l3 p) t →
      OpenLayoutCycle pr l3 p := by
  induction t using tyInduction with
  | named i ts cs ih =>
    intro ok cyc
    obtain ⟨arity, args⟩ := applied_named.mp ok
    by_cases own : ∃ m name, i = .program m name
    · obtain ⟨m, name, rfl⟩ := own
      exact program_case decls finite arity (fun x hx => ih x hx (args x hx)) cyc
    · obtain ⟨t1, h1, c1⟩ := cyc.first
      rcases child decls.1 (layout_owned h1) with mem | ⟨v, hv, rfl⟩ | leaf | ⟨m, name, _, e, _⟩
      · exact ih t1 mem (args t1 mem) c1
      · obtain ⟨t2, h2, c2⟩ := c1.first
        have h2' := layout_owned h2
        rw [option_step decls.1] at h2'
        rw [List.mem_singleton.mp h2'] at c2
        exact ih v hv (args v hv) c2
      · obtain ⟨t2, h2, -⟩ := c1.first
        have h2' := layout_owned h2
        rw [leaf] at h2'
        cases h2'
      · exact (own ⟨m, name, e⟩).elim
  | _ =>
    intro _ cyc
    obtain ⟨t1, h1, -⟩ := cyc.first
    have h := layout_owned h1
    simp [ownedStepTys] at h

/-- The checks of TYPE-2's walk report each cycle as a semantic rejection
of the module. -/
theorem cycle_staged {m : Modules.ModId} {r : Modules.Rejection}
    (h : r ∈ layoutCycleFaults (Inventory.ofProgram pr l3 p) m ((moduleDecls p m).map Prod.snd)) :
    (Modules.Stage.semantic, r) ∈ moduleStaged pr l3 p m := by
  unfold moduleStaged
  dsimp only
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨r, h, rfl⟩)))

end RootCycles
end Kernel.L3

namespace Kernel
open L3

/-- Part 7's seventh item. A layout cycle below a concrete root of a
successful entry lies below the open instance of a program nominal, and
accepted modules have none. -/
theorem rootCycleTransfer_of (below : LayoutCyclesBelow) (verdicts : ModuleVerdictSources)
    (generated : GeneratedFinite) (ea : ExpandedArguments) (lr : LookupByRoleOnly) :
    RootCycleTransfer := by
  refine ⟨?_, ?_⟩
  · intro e _ i _ t _ concrete cyclic
    obtain ⟨sel, u, pass⟩ := e.modules
    obtain ⟨formed, fn6, -⟩ := verdicts _ _ _ _ _ pass
    have fields := (generated _ _ _ formed fn6).1
    exact RootCycles.open_of_recurs formed.declarations
      (fun x hx => (partTypesFromFields_of ea lr _ _ _ formed fields x hx).cover)
      t concrete.1 (RootCycles.recurs_of_cyclicBelow cyclic)
  · intro pr l3 sel p u pass cycle
    obtain ⟨m, file, d, decl, hn, hfind, cyc⟩ := cycle
    obtain ⟨formed, fn6, -⟩ := verdicts pr l3 sel p u pass
    obtain ⟨unit, hunit⟩ := typedUnitOk pass.raw.bound
    have reports := moduleReportSources pr l3 sel p u pass
    have kinds : ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [] :=
      fun m hm => (reports m hm).2.inventory
    obtain ⟨found, -⟩ := below pr l3 p unit hunit fn6 formed.declarations kinds
    obtain ⟨owner, howner, r, hr, -⟩ := found m file d hn decl hfind cyc
    have staged := RootCycles.cycle_staged (pr := pr) (l3 := l3) (p := p) (m := owner) hr
    rw [(reports owner howner).2.staged] at staged
    cases staged

end Kernel
