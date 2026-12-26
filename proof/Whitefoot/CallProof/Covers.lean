import Whitefoot.CallProof.Walks
import Whitefoot.CallProof.Removals
import Whitefoot.CallProof.Graph
import Whitefoot.StateProof.ComparedCalls
import Whitefoot.ViewsProof.Pairs
import Whitefoot.ViewsProof.Targets

/-!
# From a call's verdict to the covers of the activation it begins [EFF-5]

`rowApartOn`: where the covers of an activation's function are apart in a
store (`CoversApart`), what a node's answer for two places of different roots
says is true there. `rowFacts` gives part L4's comparison those answers.

`rowsRemoved` is the same of a window's last elements.
`Linked.coversApart` is the step from a caller to its callee. Each cover of
the callee stands for a path the call compared (`compared_effect`), so the
call's judgment (`compared_disjoint`), read in the store in question
(`ViewsProof.locationsApart`, `ViewsProof.cutClears`), keeps what the covers
select apart. `covers_transfer` carries the same from one node of a function
to another.
-/

namespace Kernel
namespace CallProof

open Joins RowComparison StateProof.ComparedCalls

variable {T K : Type}

/-- A node that makes a call is one of the body's. -/
theorem call_node_mem {b : BodyView T} {k : Nat} {site : CallSite} (node : (b.node k).callSite? = some site) :
    b.node k ∈ b.nodes := by
  unfold BodyView.node at node ⊢
  rw [List.getD_eq_getElem?_getD] at node ⊢
  cases e : b.nodes[k]? with
  | none =>
    rw [e] at node
    cases node
  | some n => exact List.mem_of_getElem? e

/-! ## The path a call compares for a cover -/

section
variable {callee : Boundary T K} {args : List CallArg} {ch : String → CodePath}

theorem chosen_choice (mem : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths) :
    ∀ xs, callee.chosenPaths args ch xs ∈ pathChoices callee args xs
  | [] => List.mem_singleton.mpr rfl
  | x :: xs => by
    have rest := chosen_choice mem xs
    unfold Boundary.chosenPaths at rest ⊢
    unfold pathChoices
    cases e : callee.argument args x with
    | none =>
      simp only [List.filterMap_cons, e]
      exact rest
    | some a =>
      cases a with
      | ref paths =>
        simp only [List.filterMap_cons, e]
        exact List.mem_flatMap.mpr ⟨ch x, mem x paths e, List.mem_map.mpr ⟨_, rest, rfl⟩⟩
      | byValue =>
        simp only [List.filterMap_cons, e]
        exact rest

theorem self_path {x : String} {i : Nat} {paths : List CodePath} {p : CodePath}
    (found : callee.params.findIdx? (·.name == x) = some i) (arg : (selfArgs callee)[i]? = some (.ref paths))
    (hp : p ∈ paths) : p = ⟨.refParam x, []⟩ := by
  unfold selfArgs at arg
  rw [List.getElem?_map] at arg
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp arg
  split at e
  · cases e
  · cases e
    cases List.mem_singleton.mp hp
    obtain ⟨_, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    rw [(List.getElem?_eq_some_iff.mp hq).2] at named
    rw [eq_of_beq named]

theorem index_name {x y : String} {i : Nat} (hx : callee.params.findIdx? (·.name == x) = some i)
    (hy : callee.params.findIdx? (·.name == y) = some i) : x = y := by
  obtain ⟨_, nx, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hx
  obtain ⟨_, ny, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hy
  exact (eq_of_beq nx).symm.trans (eq_of_beq ny)

variable [ContractReads K]

theorem row_cover {e : Entry} (he : e ∈ callee.row) :
    (e.cat == .writes, ({ root := .refParam e.root, steps := e.steps } : CodePath)) ∈ comparedCovers callee :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Every cover is at a reference parameter, and a call compares a path for
it. -/
theorem cover_compared {w : Bool} {c : CodePath} (h : (w, c) ∈ comparedCovers callee) :
    (∃ x, c.root = .refParam x) ∧
      ∀ (args : List CallArg) (ch : String → CodePath), ∃ q, ComparedAs callee args ch w c q := by
  unfold comparedCovers at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨e.root, rfl⟩, fun _ _ => ⟨_, .row e he⟩⟩
  · obtain ⟨f, hf, eq⟩ := List.mem_map.mp h
    unfold selfFootprint footprintAt at hf
    obtain ⟨k, hk, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨rd, hr, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨reads, captured⟩ := List.mem_filter.mp hr
    split at hf
    · cases hf
    · rename_i i found
      split at hf
      · rename_i paths arg
        obtain ⟨p, hp, hf⟩ := List.mem_flatMap.mp hf
        obtain ⟨own, hown, rfl⟩ := List.mem_map.mp hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        have root : p = ⟨.refParam rd.param, []⟩ := self_path found arg hp
        subst root
        exact ⟨⟨rd.param, rfl⟩, fun _ _ => ⟨_, .read k rd own hk reads (by simpa using captured) hown⟩⟩
      · cases hf

/-- Only an entry of the row is a write a caller compares. -/
theorem cover_write {c : CodePath} (h : (true, c) ∈ comparedCovers callee) :
    ∃ e ∈ callee.row, e.cat = .writes ∧ c.root = .refParam e.root := by
  unfold comparedCovers at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    obtain ⟨cat, rfl⟩ := Prod.mk.inj eq
    exact ⟨e, he, eq_of_beq cat, rfl⟩
  · obtain ⟨f, _, eq⟩ := List.mem_map.mp h
    cases (Prod.mk.inj eq).1

/-- The path a call compares for a cover is the path of one effect of the
argument at the cover's parameter: an access of the call, or a read of the
callee's contract. -/
theorem compared_effect {w : Bool} {c q : CodePath} {x : String} {paths : List CodePath}
    (h : ComparedAs callee args ch w c q) (root : c.root = .refParam x)
    (arg : callee.argument args x = some (.ref paths))
    (mem : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths) :
    ∃ e : CallEffect, e.access.path = q ∧ e.access.write = w ∧
      callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callAccesses callee args ∨ (w = false ∧ e ∈ footprint callee args)) := by
  have here := mem x paths arg
  unfold Boundary.argument at arg
  obtain ⟨i, found, supplied⟩ := Option.bind_eq_some_iff.mp arg
  cases h with
  | row e he =>
    have name : e.root = x := SRoot.refParam.inj root
    subst name
    refine ⟨{ arg := i, declared := some e.steps,
              access := { write := e.cat == .writes,
                          path := { ch e.root with
                            steps := (ch e.root).steps ++ e.steps.map (substStep callee args) } } },
      rfl, rfl, found, .inl ?_⟩
    unfold callAccesses Boundary.substRow
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
    simp only [found, supplied]
    exact List.mem_map.mpr ⟨ch e.root, here, rfl⟩
  | read k rd own hk hr hc _ =>
    have name : rd.param = x := SRoot.refParam.inj root
    subst name
    refine ⟨{ arg := i, declared := none, access := { write := false, path := _ } }, rfl, rfl, found,
      .inr ⟨rfl, ?_⟩⟩
    unfold footprint footprintAt
    refine List.mem_flatMap.mpr ⟨k, hk, List.mem_flatMap.mpr ⟨rd, List.mem_filter.mpr ⟨hr, by simp [hc]⟩, ?_⟩⟩
    simp only [found, supplied]
    exact List.mem_flatMap.mpr ⟨ch rd.param, here, List.mem_map.mpr ⟨_, chosen_choice mem rd.others, rfl⟩⟩

/-- Two effects of a call that different arguments supply, one a write, are
judged disjoint, in one order or the other. -/
theorem compared_disjoint [DecidableEq T] {st : OverlapAt T} {site : CallSite} {a b : CallEffect}
    (ok : eff5Check st callee site = none)
    (ha : a ∈ callAccesses callee site.args ∨ (a.access.write = false ∧ a ∈ footprint callee site.args))
    (hb : b ∈ callAccesses callee site.args ∨ (b.access.write = false ∧ b ∈ footprint callee site.args))
    (ne : a.arg ≠ b.arg) (write : (a.access.write || b.access.write) = true) :
    st.disjoint a.access.path b.access.path = true ∨ st.disjoint b.access.path a.access.path = true := by
  have pair : (a, b) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (b, a) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) := by
    rcases ha with ha | ⟨wa, ha⟩ <;> rcases hb with hb | ⟨wb, hb⟩
    · exact own_compared ha hb (.inl ne)
    · exact .inr (feet_compared hb ha ne)
    · exact .inl (feet_compared ha hb ne.symm)
    · rw [wa, wb] at write
      cases write
  rcases pair with h | h
  · exact .inl (ViewsProof.compared_apart (by rw [ok]; rfl) h write)
  · exact .inr (ViewsProof.compared_apart (by rw [ok]; rfl) h (by rw [Bool.or_comm]; exact write))

end

variable [DecidableEq T] [ContractReads K]

theorem disjoint_locations {st : OverlapAt T} {p q : CodePath} (h : st.disjoint p q = true) :
    ∃ l r, st.resolve p = some l ∧ st.resolve q = some r ∧ judgeLoc st.tc st.pr l r = .disjoint := by
  unfold OverlapAt.disjoint at h
  split at h
  · rename_i l r hl hr
    exact ⟨l, r, hl, hr, eq_of_beq h⟩
  · cases h

/-! ## Roots -/

theorem cell_root {z : Sel} {ok : Root → Prop} (hz : z.RootsIn ok) {a : Place} (ha : ovCell (some z) a) :
    ok a.root := by
  cases z with
  | one p =>
    rw [ov_cell_one.mp ha]
    exact hz.1 p List.mem_cons_self
  | elems b es =>
    rcases ov_cell_elems.mp ha with ha | ⟨_, n, rfl⟩
    · exact hz.1 a ha
    · exact hz.2 b rfl

theorem roots_under {x z : Sel} {ok : Root → Prop} (h : Encloses (some z) x.places x.base?) (hz : z.RootsIn ok) :
    x.RootsIn ok := by
  have under : ∀ q, Under (some z) q → ok q.root := by
    rintro q ⟨a, ha, cov⟩
    rw [(ov_covers_iff.mp cov).1]
    exact cell_root hz ha
  refine ⟨fun p hp => under p (h.1 p hp), fun b hb => ?_⟩
  rcases h.2 b hb with low | ⟨es, eq⟩
  · exact under b low
  · cases eq
    exact hz.2 b rfl

/-- Selections under roots of two kinds are apart. -/
theorem roots_apart {A B : Root → Prop} {x y : Sel} (no : ∀ R, A R → ¬ B R) (hx : x.RootsIn A) (hy : y.RootsIn B) :
    x.Apart y ∧ y.clears x := by
  have root {z : Sel} {ok : Root → Prop} (hz : z.RootsIn ok) (a : Place)
      (h : a ∈ z.places ∨ z.base?.map RunBase.toPlace = some a) : ok a.root := by
    rcases h with h | h
    · exact hz.1 a h
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hz.2 b hb
  have apart : x.Apart y := apart_of_roots fun a ha b hb e => no a.root (root hx a ha) (e ▸ root hy b hb)
  exact ⟨apart, clears_of_apart apart.swap⟩

theorem state_root {st : Store} {act : ActId} {a : String} {v : Sel} (h : rootSel st act (.state a) = some v) :
    ∃ o, v = .one ⟨.state o, []⟩ := by
  simp only [rootSel] at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

theorem one_root {ok : Root → Prop} {R : Root} (h : ok R) : (Sel.one ⟨R, []⟩).RootsIn ok := by
  refine ⟨fun p hp => ?_, fun b hb => by cases hb⟩
  cases List.mem_singleton.mp hp
  exact h

/-! ## What a node's answer says -/

section
variable {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {now entry : Store} {act : ActId}

/-- What the first place selects is apart from what the second does, and the
second clears the storage of each part of the first. -/
def Separate (tc : TypeCells T) (val : Valuation) (now : Store) (act : ActId) (p q : RPlace T) : Prop :=
  ∀ y, q.Stands tc val now act y →
    (∀ x, p.Stands tc val now act x → x.Apart y) ∧ ∀ k z, (p.take k).Stands tc val now act z → y.clears z

theorem separate_covers (H : CoversApart self o val now act) {v w : Bool} {x y : String} {ps qs : List (StepR T)}
    {n m : Nat} (cx : o.CoverAt self v x (ps.take n)) (cy : o.CoverAt self w y (qs.take m)) (ne : x ≠ y)
    (write : (v || w) = true) : Separate o.tc val now act ⟨.refParam x, ps⟩ ⟨.refParam y, qs⟩ := by
  intro Y hY
  obtain ⟨Y₀, sY, eY⟩ := take_stands (n := m) hY
  have apart : ∀ (as : List (StepR T)) (X : Sel), as.take n = ps.take n →
      (⟨.refParam x, as⟩ : RPlace T).Stands o.tc val now act X → X.Apart Y := by
    intro as X same hX
    obtain ⟨X₀, sX, eX⟩ := take_stands (n := n) hX
    rw [same] at sX
    exact apart_under (H.apart v w x y _ _ cx cy ne write X₀ Y₀ sX sY) eX eY
  refine ⟨fun X hX => apart ps X rfl hX, fun k Z hZ => ?_⟩
  rcases Nat.lt_or_ge k n with lt | ge
  · have short : (⟨.refParam x, (ps.take n).take k⟩ : RPlace T).Stands o.tc val now act Z := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)]
      exact hZ
    exact clears_under (H.around v w x y _ _ cx cy ne write k Z Y₀ short sY) eY
  · refine clears_of_apart (apart (ps.take k) Z ?_ hZ).swap
    rw [List.take_take, Nat.min_eq_left ge]

theorem separate_roots {tc : TypeCells T} {A B : Root → Prop} {p q : RPlace T}
    (ra : ∀ u, rootSel now act p.root = some u → u.RootsIn A) (rb : ∀ u, rootSel now act q.root = some u → u.RootsIn B)
    (no : ∀ R, A R → ¬ B R) : Separate tc val now act p q := by
  have roots {ok : Root → Prop} (a : RPlace T) {x : Sel} (ha : a.Stands tc val now act x)
      (r : ∀ u, rootSel now act a.root = some u → u.RootsIn ok) : x.RootsIn ok := by
    obtain ⟨nd, z, hz, st⟩ := steps_of_stands (r := a.root) (ts := a.steps) ha
    exact steps_roots (r z hz) nd st
  intro y hy
  have yb := roots q hy rb
  exact ⟨fun x hx => (roots_apart no (roots p hx ra) yb).1,
    fun k z hz => (roots_apart no (roots (p.take k) hz ra) yb).2⟩

/-- A place under a cover is a cover's path with steps after it. -/
theorem cover_at (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x) {write : Bool} {x : String} {ps : List (StepR T)}
    (h : ((comparedCovers self).any fun (w, c) => (!write || w) && o.covers c ⟨.refParam x, ps⟩) = true) :
    ∃ w n, (write = true → w = true) ∧ o.CoverAt self w x (ps.take n) := by
  obtain ⟨⟨w, c⟩, hc, says⟩ := List.any_eq_true.mp h
  obtain ⟨kind, covers⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨z, hz⟩ := (cover_compared hc).1
  unfold OverlapAt.covers at covers
  split at covers
  · rename_i w' res
    obtain ⟨_, same⟩ := Bool.and_eq_true_iff.mp covers
    have eq := ov_judge_same (eq_of_beq same)
    have root : w'.root = .refParam z := rooted w c z _ hc hz res
    have xz : z = x := SRoot.refParam.inj (root.symm.trans (congrArg RPlace.root eq))
    subst xz
    refine ⟨w, w'.steps.length, fun t => ?_, c, hc, hz, ?_⟩
    · rw [t, Bool.not_true, Bool.false_or] at kind
      exact kind
    · rw [res]
      exact congrArg (fun a => some (Loc.path a)) eq
  · cases covers

/-- The grounds of a node's answer that two places of different roots are
apart: their roots alone, whatever steps follow, or two covers of the
function's paths, one a write, at two of its parameters. -/
theorem rowApart_grounds (H : CoversApart self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') {p q : RPlace T} (h : rowApart self o p q = true) :
    (∀ ps qs, Separate o.tc val now act ⟨p.root, ps⟩ ⟨q.root, qs⟩ ∧
      Separate o.tc val now act ⟨q.root, qs⟩ ⟨p.root, ps⟩) ∨
    ∃ (x y : String) (v w : Bool) (n m : Nat), p.root = .refParam x ∧ q.root = .refParam y ∧ x ≠ y ∧
      (v || w) = true ∧ o.CoverAt self v x (p.steps.take n) ∧ o.CoverAt self w y (q.steps.take m) := by
  have constant : ∀ {x k : String} {ps : List (StepR T)},
      ((comparedCovers self).any fun (w, c) => (!true || w) && o.covers c ⟨.refParam x, ps⟩) = true → ∀ ps' qs',
      Separate o.tc val now act ⟨.refParam x, ps'⟩ ⟨.constant k, qs'⟩ ∧
        Separate o.tc val now act ⟨.constant k, qs'⟩ ⟨.refParam x, ps'⟩ := by
    intro x k ps h ps' qs'
    obtain ⟨w, n, kind, c, hc, root, _⟩ := cover_at (write := true) rooted h
    have w' := kind rfl
    subst w'
    obtain ⟨e, he, cat, eroot⟩ := cover_write hc
    have name : x = e.root := SRoot.refParam.inj (root.symm.trans eroot)
    subst name
    have ra : ∀ u, rootSel now act (.refParam e.root) = some u → u.RootsIn fun R => ∀ k, R ≠ .constant k :=
      H.constant e he cat
    have rb : ∀ u, rootSel now act (.constant k) = some u → u.RootsIn fun R => R = .constant k := by
      intro u hu
      cases hu
      exact one_root rfl
    exact ⟨separate_roots ra rb fun R a b => a k b, separate_roots rb ra fun R b a => a k b⟩
  have state : ∀ {x a : String} {ps qs : List (StepR T)},
      besideOpened self o ⟨.refParam x, ps⟩ ⟨.state a, qs⟩ = true → ∀ ps' qs',
      Separate o.tc val now act ⟨.refParam x, ps'⟩ ⟨.state a, qs'⟩ ∧
        Separate o.tc val now act ⟨.state a, qs'⟩ ⟨.refParam x, ps'⟩ := by
    intro x a ps qs h ps' qs'
    unfold besideOpened at h
    obtain ⟨param, isOpened⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have ra : ∀ u, rootSel now act (.refParam x) = some u →
        u.RootsIn fun R => ∀ s, rootSel now act (.state a) = some (.one ⟨.state s, []⟩) → R ≠ .state s :=
      fun u hu => ⟨fun p hp s hs => ((opened x a u _ param isOpened hu hs).1 p hp).1 _ List.mem_cons_self,
        fun b hb s hs => ((opened x a u _ param isOpened hu hs).2 b hb).1 _ List.mem_cons_self⟩
    have rb : ∀ u, rootSel now act (.state a) = some u →
        u.RootsIn fun R => ∃ s, rootSel now act (.state a) = some (.one ⟨.state s, []⟩) ∧ R = .state s := by
      intro u hu
      obtain ⟨s, rfl⟩ := state_root hu
      exact one_root ⟨s, hu, rfl⟩
    exact ⟨separate_roots ra rb fun R a ⟨s, hs, e⟩ => a s hs e, separate_roots rb ra fun R ⟨s, hs, e⟩ a => a s hs e⟩
  have states : ∀ {a a' : String} {ps qs : List (StepR T)},
      statesApart o ⟨.state a, ps⟩ ⟨.state a', qs⟩ = true → ∀ ps' qs',
      Separate o.tc val now act ⟨.state a, ps'⟩ ⟨.state a', qs'⟩ ∧
        Separate o.tc val now act ⟨.state a', qs'⟩ ⟨.state a, ps'⟩ := by
    intro a a' ps qs h ps' qs'
    unfold statesApart at h
    obtain ⟨⟨b, t⟩, mem, h⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨named, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨b', t'⟩, mem', h⟩ := List.any_eq_true.mp h
    obtain ⟨named', ne⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl : b = a := eq_of_beq named
    obtain rfl : b' = a' := eq_of_beq named'
    have ne : t ≠ t' := bne_iff_ne.mp ne
    have root : ∀ x u, rootSel now act (.state x) = some u →
        u.RootsIn fun R => ∃ s, rootSel now act (.state x) = some (.one ⟨.state s, []⟩) ∧ R = .state s := by
      intro x u hu
      obtain ⟨s, rfl⟩ := state_root hu
      exact one_root ⟨s, hu, rfl⟩
    have apart : ∀ R : Root, (∃ s, rootSel now act (.state b) = some (.one ⟨.state s, []⟩) ∧ R = .state s) →
        ¬ ∃ s, rootSel now act (.state b') = some (.one ⟨.state s, []⟩) ∧ R = .state s := by
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', same⟩
      exact ((distinct b t b' t' _ _ mem mem' ne hs hs').1 _ List.mem_cons_self).1 _ List.mem_cons_self same
    exact ⟨separate_roots (root b) (root b') apart, separate_roots (root b') (root b) fun R two one => apart R one two⟩
  obtain ⟨rp, ps⟩ := p
  obtain ⟨rq, qs⟩ := q
  unfold rowApart at h
  dsimp only at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  cases rp with
  | binding x => cases h
  | refParam x =>
    cases rq with
    | binding y => cases h
    | refParam y =>
      obtain ⟨ne, h⟩ := Bool.and_eq_true_iff.mp h
      have ne : x ≠ y := bne_iff_ne.mp ne
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨v, n, kv, cx⟩ := cover_at (write := true) rooted a
        obtain ⟨w, m, _, cy⟩ := cover_at (write := false) rooted b
        rw [kv rfl] at cx
        exact .inr ⟨x, y, true, w, n, m, rfl, rfl, ne, Bool.true_or _, cx, cy⟩
      · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨v, n, _, cx⟩ := cover_at (write := false) rooted a
        obtain ⟨w, m, kw, cy⟩ := cover_at (write := true) rooted b
        rw [kw rfl] at cy
        exact .inr ⟨x, y, v, true, n, m, rfl, rfl, ne, Bool.or_true _, cx, cy⟩
    | constant k => exact .inl (constant h)
    | state a => exact .inl (state h)
  | constant k =>
    cases rq with
    | refParam y => exact .inl fun ps' qs' => (constant h qs' ps').symm
    | binding _ => cases h
    | constant _ => cases h
    | state _ => cases h
  | state a =>
    cases rq with
    | refParam y => exact .inl fun ps' qs' => (state h qs' ps').symm
    | binding _ => cases h
    | constant _ => cases h
    | state b => exact .inl (states h)

/-- What a node's answer for two places of different roots says of a store in
which its function's covers are apart and its reference parameters miss the
states it opens. -/
theorem rowApartOn (H : CoversApart self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') :
    RowApartOn self o val now act := by
  have both : ∀ p q, rowApart self o p q = true →
      Separate o.tc val now act p q ∧ Separate o.tc val now act q p := by
    rintro ⟨rp, ps⟩ ⟨rq, qs⟩ h
    rcases rowApart_grounds H rooted opened distinct h with all | ⟨x, y, v, w, n, m, ep, eq, ne, write, cx, cy⟩
    · exact all ps qs
    · cases ep
      cases eq
      exact ⟨separate_covers H cx cy ne write,
        separate_covers H cy cx ne.symm (by rw [Bool.or_comm]; exact write)⟩
  intro p q y says hy
  rcases says with h | h
  · exact (both p q h).1 y hy
  · exact (both q p h).2 y hy

/-- The same of a place apart from one that ends in a window's last elements. -/
theorem rowsRemoved (H : CoversApart self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') :
    RowsRemoved o.tc (o.withRow self).pr val now act := by
  rintro ⟨rp, ps⟩ ⟨rq, qs⟩ t a W last says hq cq
  have says : rowApart self o ⟨rp, ps⟩ ⟨rq, qs ++ [.part t a]⟩ = true ∨
      rowApart self o ⟨rq, qs ++ [.part t a]⟩ ⟨rp, ps⟩ = true := says
  have standsW : (⟨rq, qs⟩ : RPlace T).Stands o.tc val now act (.one W) := by
    obtain ⟨u, su, _⟩ := cut_stands cq
    have same : u = .one W := Option.some.inj (su.2.symm.trans hq)
    rw [same] at su
    exact su
  -- What two separate places give.
  have finish : Separate o.tc val now act ⟨rp, ps⟩ ⟨rq, qs⟩ →
      (∀ k z, PlainSteps (ps.take k) → concretize o.tc val now act ((⟨rp, ps⟩ : RPlace T).take k) = some z →
        Cut o.tc val now act ((⟨rp, ps⟩ : RPlace T).take k) z → z.Outside W) ∧
      ∀ x, PlainSteps ps → Cut o.tc val now act ⟨rp, ps⟩ x → x.Apart (.one W) := by
    intro sep
    obtain ⟨one, two⟩ := sep _ standsW
    refine ⟨fun k z _ hz cz => ?_, fun x _ cx => ?_⟩
    · obtain ⟨u, su, _⟩ := cut_stands cz
      have same : u = z := Option.some.inj (su.2.symm.trans hz)
      subst same
      exact outside_of_clears (two k u su)
    · obtain ⟨u, su, eu⟩ := cut_stands cx
      exact apart_under (one u su) eu (encloses_self _)
  have grounds : (∀ ps' qs', Separate o.tc val now act ⟨rp, ps'⟩ ⟨rq, qs'⟩) ∨
      ∃ (x y : String) (v w : Bool) (n m : Nat), rp = .refParam x ∧ rq = .refParam y ∧ x ≠ y ∧
        (v || w) = true ∧ o.CoverAt self v x (ps.take n) ∧ o.CoverAt self w y ((qs ++ [StepR.part t a]).take m) := by
    rcases says with h | h
    · rcases rowApart_grounds H rooted opened distinct h with all | ⟨x, y, v, w, n, m, ep, eq, rest⟩
      · exact .inl fun ps' qs' => (all ps' qs').1
      · exact .inr ⟨x, y, v, w, n, m, ep, eq, rest⟩
    · rcases rowApart_grounds H rooted opened distinct h with all | ⟨y, x, w, v, m, n, eq, ep, ne, write, cy, cx⟩
      · exact .inl fun ps' qs' => (all qs' ps').2
      · exact .inr ⟨x, y, v, w, n, m, ep, eq, ne.symm, by rw [Bool.or_comm]; exact write, cx, cy⟩
  rcases grounds with all | ⟨x, y, v, w, n, m, rfl, rfl, ne, write, cx, cy⟩
  · exact finish (all ps qs)
  rcases Nat.lt_or_ge qs.length m with lt | le
  · -- The cover names the part itself.
    rw [List.take_of_length_le (by rw [List.length_append]; exact lt)] at cy
    obtain ⟨first, whole⟩ := H.removed v w x y _ qs t a cx cy ne write last W standsW
    have over : ∀ {ss : List (StepR T)} {z : Sel}, ss.take n = ps.take n → PlainSteps (ps.take n) →
        (⟨.refParam x, ss⟩ : RPlace T).Stands o.tc val now act z → z.Apart (.one W) := by
      intro ss z same plain hz
      obtain ⟨X₀, sX, eX⟩ := take_stands (n := n) hz
      rw [same] at sX
      exact apart_under (whole X₀ plain sX) eX (encloses_self _)
    refine ⟨fun k z plain hz cz => ?_, fun X plain cX => ?_⟩
    · obtain ⟨u, su, _⟩ := cut_stands cz
      have same : u = z := Option.some.inj (su.2.symm.trans hz)
      subst same
      rcases Nat.lt_or_ge k n with short | long
      · have cut : (ps.take n).take k = ps.take k := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt short)]
        refine first k u (by rw [cut]; exact plain) ?_
        rw [cut]
        exact su
      · have cut : (ps.take k).take n = ps.take n := by
          rw [List.take_take, Nat.min_eq_left long]
        exact outside_of_apart (over cut (by
          rw [← cut]
          exact fun b hb => plain b (List.mem_of_mem_take hb)) su)
    · obtain ⟨u, su, eu⟩ := cut_stands cX
      exact apart_under (over rfl (fun b hb => plain b (List.mem_of_mem_take hb)) su) eu (encloses_self _)
  · -- It names the window or what the window lies in.
    rw [List.take_append_of_le_length le] at cy
    exact finish (separate_covers H cx cy ne write)

/-- A node's whole answer, as part L4's comparison reads it: the state's own
answers in the store they were given in, and the row's in the store in
question. -/
theorem rowFacts (cells : LawfulCells o.tc) (held : heldWellFormed now act = true)
    (answers : ∀ q, o.pr q = true → q.holds o.tc val entry act = true) (h : RowApartOn self o val now act) :
    RowFacts o.tc (o.withRow self).pr val entry now act ∧ RowsClear o.tc (o.withRow self).pr val now act := by
  have rows : ∀ {p q : RPlace T} {y : Sel}, (rowApart self o p q = true ∨ rowApart self o q p = true) →
      Cut o.tc val now act q y → (∀ x, Cut o.tc val now act p x → x.Apart y) ∧
        ∀ k z, concretize o.tc val now act (p.take k) = some z → Cut o.tc val now act (p.take k) z → y.clears z := by
    intro p q y says hy
    obtain ⟨v, sv, ev⟩ := cut_stands hy
    obtain ⟨one, two⟩ := h p q v says sv
    refine ⟨fun x hx => ?_, fun k z hz cz => ?_⟩
    · obtain ⟨u, su, eu⟩ := cut_stands hx
      exact apart_under (one u su) eu ev
    · obtain ⟨u, su, _⟩ := cut_stands cz
      have same : u = z := Option.some.inj (su.2.symm.trans hz)
      subst same
      exact clears_under (two k u su) ev
  refine ⟨⟨cells, held, fun q no yes => answers q ?_, fun p q x y hp hx hy => (rows (.inl hp) hy).1 x hx⟩,
    fun p q k z y hp hz cz hy => (rows hp hy).2 k z hz cz⟩
  cases q <;> first
    | exact yes
    | cases no

end

/-! ## From one node of a function to another -/

theorem stands_alike {tc : TypeCells T} {v w : Valuation} {s u : Store} {a b : ActId} {r r' : SRoot}
    {ts us : List (StepR T)} {x : Sel} (h : (⟨r, ts⟩ : RPlace T).Stands tc v s a x) (shapes : SameShapes ts us)
    (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    (⟨r', us⟩ : RPlace T).Stands tc w u b x := by
  obtain ⟨nd, z, hz, st⟩ := steps_of_stands h
  obtain ⟨hz', ok⟩ := root z hz
  have alike := from_shapes shapes false
  exact stands_of_steps (from_deref alike nd) hz' (steps_alike alike vals (fun no => by cases no) nd ok st)

omit [DecidableEq T] in
theorem plain_shapes {ts us : List (StepR T)} (h : SameShapes ts us) (plain : PlainSteps ts) : PlainSteps us := by
  have kind : ∀ b : StepR T, b.shape.isNamed = b.isNamed := fun b => by cases b <;> rfl
  intro b hb
  have mem : b.shape ∈ ts.map StepR.shape := by
    rw [show ts.map StepR.shape = us.map StepR.shape from h]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨a, ha, e⟩ := List.mem_map.mp mem
  rw [← kind b, ← e, kind a]
  exact plain a ha

omit [DecidableEq T] in
/-- Steps of the shapes of a path to a window's part end in that part. -/
theorem shapes_part {ys us : List (StepR T)} {t : T} {p : WinPart} (h : SameShapes (ys ++ [.part t p]) us) :
    ∃ us', us = us' ++ [.part t p] ∧ SameShapes ys us' := by
  unfold SameShapes at h
  rcases List.eq_nil_or_concat us with rfl | ⟨us', b, rfl⟩
  · simp at h
  · rw [List.concat_eq_append] at h ⊢
    rw [List.map_append, List.map_append] at h
    obtain ⟨front, last⟩ := List.append_inj' h rfl
    have last : StepR.shape (.part t p) = b.shape := (List.cons.inj last).1
    refine ⟨us', ?_, front⟩
    cases b <;> simp only [StepR.shape, reduceCtorEq, StepR.part.injEq] at last
    obtain ⟨rfl, rfl⟩ := last
    rfl

theorem covers_transfer {self : Boundary T K} {o o₀ : OverlapAt T} {v v₀ : Valuation} {s s₀ : Store} {a a₀ : ActId}
    (H : CoversApart self o₀ v₀ s₀ a₀) (cells : o.tc = o₀.tc)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions v v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel s a (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => s.root? R = s₀.root? R) :
    CoversApart self o v s a := by
  have go : ∀ {w : Bool} {x : String} {ts : List (StepR T)}, o.CoverAt self w x ts →
      ∃ us, o₀.CoverAt self w x us ∧ SameShapes ts us ∧
        (∀ X, (⟨.refParam x, ts⟩ : RPlace T).Stands o.tc v s a X →
          (⟨.refParam x, us⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ X) ∧
        ∀ k X, (⟨.refParam x, ts.take k⟩ : RPlace T).Stands o.tc v s a X →
          (⟨.refParam x, us.take k⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ X := by
    rintro w x ts ⟨c, hc, root, res⟩
    obtain ⟨us, res', shapes, vals⟩ := alike w c x ts hc root res
    have same := fun z hz => refs w c x z hc root hz
    rw [cells]
    exact ⟨us, ⟨c, hc, root, res'⟩, shapes, fun X hX => stands_alike hX shapes vals same,
      fun k X hX => stands_alike hX (shapes_take shapes k) (positions_take vals k) same⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v' w x y xs ys cx cy ne write X Y hX hY
    obtain ⟨xs', cx', _, goX, _⟩ := go cx
    obtain ⟨ys', cy', _, goY, _⟩ := go cy
    exact H.apart v' w x y xs' ys' cx' cy' ne write X Y (goX X hX) (goY Y hY)
  · intro v' w x y xs ys cx cy ne write k Z Y hZ hY
    obtain ⟨xs', cx', _, _, goZ⟩ := go cx
    obtain ⟨ys', cy', _, goY, _⟩ := go cy
    exact H.around v' w x y xs' ys' cx' cy' ne write k Z Y (goZ k Z hZ) (goY Y hY)
  · intro v' w x y xs ys t p cx cy ne write last W hW
    obtain ⟨xs', cx', shapes, goX, goZ⟩ := go cx
    obtain ⟨zs, cy', shapes', _, goY⟩ := go cy
    obtain ⟨ys', rfl, same⟩ := shapes_part shapes'
    have len : ys.length = ys'.length := by
      have := congrArg List.length same
      simpa using this
    have hW' := goY ys.length (.one W) (by rw [List.take_left]; exact hW)
    rw [len, List.take_left] at hW'
    obtain ⟨first, whole⟩ := H.removed v' w x y xs' ys' t p cx' cy' ne write last W hW'
    exact ⟨fun k Z plain hZ => first k Z (plain_shapes (shapes_take shapes k) plain) (goZ k Z hZ),
      fun X plain hX => whole X (plain_shapes shapes plain) (goX X hX)⟩
  · intro e he cat u hu
    exact H.constant e he cat u (refs _ _ e.root u (row_cover he) rfl hu).1

/-! ## From a caller to its callee -/

omit [DecidableEq T] in
theorem cut_extend (l : Loc T) (us : List (StepR T)) (n : Nat) : (l.extend (us.take n)).CutOf (l.extend us) := by
  cases l with
  | path p => exact ⟨rfl, (List.prefix_append_right_inj _).mpr (List.take_prefix n us)⟩
  | cover a t s measured => exact ⟨rfl, rfl, (List.prefix_append_right_inj _).mpr (List.take_prefix n us)⟩

theorem extend_known {tc : TypeCells T} {val : Valuation} {st : Store} {act : ActId}
    {targets : Nat × String → Option Sel} {l : Loc T} {us : List (StepR T)}
    (held : l.heldAt tc val st act targets = true) (nd : .deref ∉ us) : (l.extend us).known.hasDeref = false := by
  cases l with
  | path p =>
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    refine deref_of.mpr fun mem => ?_
    have mem : StepR.deref ∈ p.steps ++ us := mem
    exact (List.mem_append.mp mem).elim (deref_of.mp held.1.1) nd
  | cover a t s measured =>
    simp only [Loc.heldAt, RPlace.heldAt, Bool.and_eq_true, Bool.not_eq_true'] at held
    exact held.1.1.1.1

/-- An activation a call began, at a later point: its store `s` and values `v`
at a point of the callee (`o`), and the caller's (`S`, `vg`, `tg`) at the call
(`og`). Each parameter's referent begins what the argument's path still
selects, and each cover's steps go on from it as the steps the call put for
them. -/
structure Linked (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (callee : Boundary T K) (args : List CallArg) (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId)
    (ch : String → CodePath) : Prop where
  cells : o.tc = og.tc
  chosen : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths
  passed : ∀ w c x u, (w, c) ∈ comparedCovers callee → c.root = .refParam x → rootSel s a (.refParam x) = some u →
    (∃ paths, callee.argument args x = some (.ref paths)) ∧ (u.RootsIn fun R => s.root? R = S.root? R) ∧
      ∃ l u', og.resolve (ch x) = some l ∧ l.heldAt og.tc vg S ga tg = true ∧
        l.targetHeld og.tc vg S ga tg = true ∧ l.select og.tc vg S ga tg = some u' ∧ u.IsPrefix u'
  steps : ∀ w c q x ts l', ComparedAs callee args ch w c q → (w, c) ∈ comparedCovers callee → c.root = .refParam x →
    o.resolve c = some (.path ⟨.refParam x, ts⟩) → og.resolve q = some l' →
    .deref ∉ ts ∧ ∃ l us, og.resolve (ch x) = some l ∧ l' = l.extend us ∧ SameFrom l.endsMany ts us ∧
      SamePositions v vg ts us

section
variable {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath}

/-- What the callee's path selects is selected, or begun, in the caller's view
by a cut of location `l'`, the whole of it for the whole path. -/
def Reached (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (l' : Loc T) (len n : Nat) (X : Sel) : Prop :=
  l'.known.hasDeref = false ∧ l'.targetHeld og.tc vg S ga tg = true ∧
    ∃ (l : Loc T) (X' : Sel), l.CutOf l' ∧ (len ≤ n → l = l') ∧ l.heldAt og.tc vg S ga tg = true ∧
      l.targetHeld og.tc vg S ga tg = true ∧ l.select og.tc vg S ga tg = some X' ∧ X.IsPrefix X'

/-- The effect of the call compared for a cover whose parameter has a
referent: where the path compared resolves, it goes on from the argument's
location by steps read alike, and what a beginning of the cover's path selects
is selected, or begun, by the same beginning of it. -/
theorem Linked.lands {args : List CallArg} (L : Linked og vg S ga tg callee args o v s a ch) {w : Bool} {x : String}
    {ts : List (StepR T)} {u : Sel} (hc : o.CoverAt callee w x ts) (hu : rootSel s a (.refParam x) = some u) :
    ∃ (e : CallEffect) (l : Loc T) (u' : Sel), e.access.write = w ∧
      callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callAccesses callee args ∨ (e.access.write = false ∧ e ∈ footprint callee args)) ∧
      e.access.path.root = (ch x).root ∧ (∃ paths, callee.argument args x = some (.ref paths)) ∧
      (w = true → ∃ en ∈ callee.row, en.root = x ∧
        o.resolve ⟨.refParam en.root, en.steps⟩ = some (.path ⟨.refParam x, ts⟩) ∧
        e.access.path = { ch en.root with
          steps := (ch en.root).steps ++ en.steps.map (substStep callee args) }) ∧
      og.resolve (ch x) = some l ∧ l.heldAt og.tc vg S ga tg = true ∧ l.targetHeld og.tc vg S ga tg = true ∧
      l.select og.tc vg S ga tg = some u' ∧ u.IsPrefix u' ∧
      ∀ l', og.resolve e.access.path = some l' → ∃ us, l' = l.extend us ∧ SameFrom l.endsMany ts us ∧ .deref ∉ us ∧
        ∀ n X, (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X →
          ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
            (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
            (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X' := by
  obtain ⟨c, mem, root, res⟩ := hc
  obtain ⟨⟨paths, arg⟩, roots, l, u', hl, held, target, sel, pre⟩ := L.passed w c x u mem root hu
  obtain ⟨q, as_⟩ := (cover_compared mem).2 args ch
  obtain ⟨e, path, write, found, in_⟩ := compared_effect as_ root arg L.chosen
  have start : q.root = (ch x).root := by
    cases as_ with
    | row e _ => exact congrArg (fun y => (ch y).root) (SRoot.refParam.inj root)
    | read k rd own _ _ _ _ => exact congrArg (fun y => (ch y).root) (SRoot.refParam.inj root)
  have entry : w = true → ∃ en ∈ callee.row, en.root = x ∧
      o.resolve ⟨.refParam en.root, en.steps⟩ = some (.path ⟨.refParam x, ts⟩) ∧
      q = { ch en.root with steps := (ch en.root).steps ++ en.steps.map (substStep callee args) } := by
    intro hw
    cases as_ with
    | row en he => exact ⟨en, he, SRoot.refParam.inj root, res, rfl⟩
    | read => cases hw
  refine ⟨e, l, u', write, found, by rw [write]; exact in_, by rw [path]; exact start, ⟨paths, arg⟩,
    by rw [path]; exact entry, hl, held, target, sel, pre, fun l' hl' => ?_⟩
  rw [path] at hl'
  obtain ⟨nd, l₀, us, hl₀, rfl, shapes, vals⟩ := L.steps w c q x ts l' as_ mem root res hl'
  have same : l = l₀ := Option.some.inj (hl.symm.trans hl₀)
  subst same
  have nd' : .deref ∉ us := from_deref shapes nd
  refine ⟨us, rfl, shapes, nd', fun n X hX => ?_⟩
  obtain ⟨_, z, hz, st⟩ := steps_of_stands hX
  have same : u = z := Option.some.inj (hu.symm.trans hz)
  subst same
  have cut : .deref ∉ us.take n := fun m => nd' (List.mem_of_mem_take m)
  -- An argument that ends in a range is a range, and so is the parameter's referent.
  have elems : l.endsMany = true → ∃ b es, u = .elems b es := fun many => by
    obtain ⟨b, es, rfl⟩ := location_many many sel
    cases u with
    | one => cases pre
    | elems b' es' => exact ⟨b', es', rfl⟩
  have st' := steps_alike (from_take shapes n) (positions_take vals n) elems
    (fun m => nd (List.mem_of_mem_take m)) roots st
  rw [L.cells] at st'
  obtain ⟨X', sX, pX⟩ := steps_prefix pre cut st'
  obtain ⟨held', sel'⟩ := location_extend held sel cut sX
  exact ⟨X', held', (ViewsProof.targetHeld_extend l _).trans target, sel', pX⟩

/-- The effect of the call compared for a cover whose parameter has a
referent. -/
theorem Linked.effect {args : List CallArg} (L : Linked og vg S ga tg callee args o v s a ch) {w : Bool} {x : String}
    {ts : List (StepR T)} {u : Sel} (hc : o.CoverAt callee w x ts) (hu : rootSel s a (.refParam x) = some u) :
    ∃ e : CallEffect, e.access.write = w ∧ callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callAccesses callee args ∨ (e.access.write = false ∧ e ∈ footprint callee args)) ∧
      ∀ l', og.resolve e.access.path = some l' → ∀ n X,
        (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X → Reached og vg S ga tg l' ts.length n X := by
  obtain ⟨e, l, _, write, found, in_, _, _, _, _, held, target, _, _, go⟩ := L.lands hc hu
  refine ⟨e, write, found, in_, fun l' hl' n X hX => ?_⟩
  obtain ⟨us, rfl, shapes, nd, go⟩ := go l' hl'
  obtain ⟨X', held', target', sel', pX⟩ := go n X hX
  refine ⟨extend_known held nd, (ViewsProof.targetHeld_extend l us).trans target, l.extend (us.take n), X',
    cut_extend l us n, fun le => ?_, held', target', sel', pX⟩
  have len : ts.length = us.length := from_length shapes
  rw [List.take_of_length_le (by rw [← len]; exact le)]

omit [DecidableEq T] in
theorem extend_append (l : Loc T) (as bs : List (StepR T)) : (l.extend as).extend bs = l.extend (as ++ bs) := by
  cases l <;> simp [Loc.extend, RPlace.extend]

omit [DecidableEq T] in
theorem extend_steps (l : Loc T) (as : List (StepR T)) : (l.extend as).allSteps = l.allSteps ++ as := by
  cases l <;> simp [Loc.extend, RPlace.extend, Loc.allSteps]

omit [DecidableEq T] in
theorem from_plain {many : Bool} {ts us : List (StepR T)} (h : SameFrom many ts us) (plain : PlainSteps ts) :
    PlainSteps us := by
  have kind : ∀ b : StepR T, b.shape.isNamed = b.isNamed := fun b => by cases b <;> rfl
  induction ts generalizing many us with
  | nil =>
    cases us with
    | nil => exact plain
    | cons => cases h
  | cons a ts ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨here, after⟩ := h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · have pa := plain a List.mem_cons_self
        rcases here with shape | ⟨_, both⟩
        · rw [← kind d, ← shape, kind a]
          exact pa
        · cases a <;> cases d <;> first
            | rfl
            | cases both
      · exact ih after (plain_tail plain) d hd

omit [DecidableEq T] in
/-- Steps read alike as those of a path to a window's part end in that part. -/
theorem from_part {many : Bool} {ys us : List (StepR T)} {t : T} {p : WinPart}
    (h : SameFrom many (ys ++ [.part t p]) us) : ∃ us', us = us' ++ [.part t p] ∧ ys.length = us'.length := by
  induction ys generalizing many us with
  | nil =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨here, after⟩ := h
      cases us with
      | cons => cases after
      | nil =>
        rcases here with shape | ⟨_, both⟩
        · cases b <;> simp only [StepR.shape, reduceCtorEq, StepR.part.injEq] at shape
          obtain ⟨rfl, rfl⟩ := shape
          exact ⟨[], rfl, rfl⟩
        · cases both
  | cons a ys ih =>
    cases us with
    | nil => cases h
    | cons b us =>
      obtain ⟨us', rfl, len⟩ := ih h.2
      exact ⟨b :: us', rfl, congrArg Nat.succ len⟩

omit [DecidableEq T] in
theorem prefix_one {w : Place} {x : Sel} (h : (Sel.one w).IsPrefix x) : x = .one w := by
  cases x with
  | one q => exact congrArg Sel.one (Eq.symm h)
  | elems => cases h

omit [DecidableEq T] in
theorem outside_prefix {x x' : Sel} {w : Place} (h : x.IsPrefix x') (out : x'.Outside w) : x.Outside w := by
  unfold Sel.Outside at out ⊢
  rw [(prefix_base h).1, (prefix_base h).2]
  exact out

/-- The judgment of the call keeps the covers of the activation it began
apart in the store in question. -/
theorem Linked.coversApart {self : Boundary T K} {E : Store} {site : CallSite}
    (L : Linked og vg S ga tg callee site.args o v s a ch)
    (facts : RowFacts og.tc (og.withRow self).pr vg E S ga) (rows : RowsClear og.tc (og.withRow self).pr vg S ga)
    (gone : RowsRemoved og.tc (og.withRow self).pr vg S ga)
    (plain : ∀ x paths l, callee.argument site.args x = some (.ref paths) → og.resolve (ch x) = some l →
      PlainSteps l.allSteps)
    (ok : eff5Check (og.withRow self) callee site = none)
    (rooted : ∀ a l, og.resolve a = some l → l.known.root = a.root)
    (constant : ∀ e ∈ callee.row, e.cat = .writes → ∀ paths,
      callee.argument site.args e.root = some (.ref paths) → ∀ z, rootSel S ga (ch e.root).root = some z →
        z.RootsIn fun R => ∀ k, R ≠ .constant k) : CoversApart callee o v s a := by
  have pair : ∀ {w w' : Bool} {x y : String} {xs ys : List (StepR T)}, o.CoverAt callee w x xs →
      o.CoverAt callee w' y ys → x ≠ y → (w || w') = true → ∀ {n m : Nat} {X Y : Sel},
      (⟨.refParam x, xs.take n⟩ : RPlace T).Stands o.tc v s a X →
      (⟨.refParam y, ys.take m⟩ : RPlace T).Stands o.tc v s a Y →
      ∃ l r, (judgeLoc og.tc (og.withRow self).pr l r = .disjoint ∨
          judgeLoc og.tc (og.withRow self).pr r l = .disjoint) ∧
        Reached og vg S ga tg l xs.length n X ∧ Reached og vg S ga tg r ys.length m Y := by
    intro w w' x y xs ys cx cy ne write n m X Y hX hY
    obtain ⟨_, u, hu, _⟩ := steps_of_stands hX
    obtain ⟨_, u', hu', _⟩ := steps_of_stands hY
    obtain ⟨e, we, fe, ie, re⟩ := L.effect cx hu
    obtain ⟨e', we', fe', ie', re'⟩ := L.effect cy hu'
    have args : e.arg ≠ e'.arg := fun eq => ne (index_name fe (eq ▸ fe'))
    rcases compared_disjoint ok ie ie' args (by rw [we, we']; exact write) with d | d
    · obtain ⟨l, r, hl, hr, judged⟩ := disjoint_locations d
      exact ⟨l, r, .inl judged, re l hl n X hX, re' r hr m Y hY⟩
    · obtain ⟨r, l, hr, hl, judged⟩ := disjoint_locations d
      exact ⟨l, r, .inr judged, re l hl n X hX, re' r hr m Y hY⟩
  have whole : ∀ {x : String} {ts : List (StepR T)} {X : Sel},
      (⟨.refParam x, ts⟩ : RPlace T).Stands o.tc v s a X →
      (⟨.refParam x, ts.take ts.length⟩ : RPlace T).Stands o.tc v s a X := by
    intro x ts X h
    rw [List.take_length]
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w w' x y xs ys cx cy ne write X Y hX hY
    obtain ⟨l, r, judged, ⟨_, _, l', X', _, el, hl, tl, sX, pX⟩, ⟨_, _, r', Y', _, er, hr, tr, sY, pY⟩⟩ :=
      pair cx cy ne write (whole hX) (whole hY)
    have el := el (Nat.le_refl _)
    have er := er (Nat.le_refl _)
    subst el
    subst er
    refine prefix_apart pX pY ?_
    rcases judged with h | h
    · exact ViewsProof.locationsApart facts h hl hr tl tr sX sY
    · exact (ViewsProof.locationsApart facts h hr hl tr tl sY sX).swap
  · intro w w' x y xs ys cx cy ne write k Z Y hZ hY
    obtain ⟨l, r, judged, ⟨known, target, l', Z', cut, _, hl, tl, sZ, pZ⟩, ⟨_, _, r', Y', _, er, hr, tr, sY, pY⟩⟩ :=
      pair cx cy ne write hZ (whole hY)
    have er := er (Nat.le_refl _)
    subst er
    exact prefix_clears pY pZ (ViewsProof.cutClears facts rows judged cut known target hl tl hr tr sZ sY)
  · intro w w' x y xs ys t p cx cy ne write last W hW
    obtain ⟨_, uy, huy, _⟩ := steps_of_stands hW
    obtain ⟨e', r, _, we', fe', ie', _, _, _, _, _, _, _, _, goY⟩ := L.lands cy huy
    have short : (⟨.refParam y, (ys ++ [StepR.part t p]).take ys.length⟩ : RPlace T).Stands o.tc v s a (.one W) := by
      rw [List.take_left]
      exact hW
    -- A beginning of the first path, and the two locations the call compared.
    have go : ∀ k Z, PlainSteps (xs.take k) → (⟨.refParam x, xs.take k⟩ : RPlace T).Stands o.tc v s a Z →
        ∃ (l : Loc T) (us ys' : List (StepR T)) (Z' : Sel), xs.length = us.length ∧
          PlainSteps (l.extend (us.take k)).allSteps ∧ (l.extend us).known.hasDeref = false ∧
          (judgeLoc og.tc (og.withRow self).pr (l.extend us) ((r.extend ys').extend [.part t p]) = .disjoint ∨
            judgeLoc og.tc (og.withRow self).pr ((r.extend ys').extend [.part t p]) (l.extend us) = .disjoint) ∧
          (l.extend (us.take k)).heldAt og.tc vg S ga tg = true ∧
          (l.extend (us.take k)).targetHeld og.tc vg S ga tg = true ∧
          (l.extend (us.take k)).select og.tc vg S ga tg = some Z' ∧ Z.IsPrefix Z' ∧
          (r.extend ys').heldAt og.tc vg S ga tg = true ∧ (r.extend ys').targetHeld og.tc vg S ga tg = true ∧
          (r.extend ys').select og.tc vg S ga tg = some (.one W) := by
      intro k Z plainZ hZ
      obtain ⟨_, ux, hux, _⟩ := steps_of_stands hZ
      obtain ⟨e, l, _, we, fe, ie, _, ⟨paths, arg⟩, _, hl, held, _, _, _, goX⟩ := L.lands cx hux
      have args : e.arg ≠ e'.arg := fun eq => ne (index_name fe (eq ▸ fe'))
      obtain ⟨l', r', hl', hr', judged⟩ : ∃ l' r', og.resolve e.access.path = some l' ∧
          og.resolve e'.access.path = some r' ∧ (judgeLoc og.tc (og.withRow self).pr l' r' = .disjoint ∨
            judgeLoc og.tc (og.withRow self).pr r' l' = .disjoint) := by
        rcases compared_disjoint ok ie ie' args (by rw [we, we']; exact write) with d | d
        · obtain ⟨l', r', hl', hr', judged⟩ := disjoint_locations d
          exact ⟨l', r', hl', hr', .inl judged⟩
        · obtain ⟨r', l', hr', hl', judged⟩ := disjoint_locations d
          exact ⟨l', r', hl', hr', .inr judged⟩
      obtain ⟨us, rfl, shapes, nd, goX⟩ := goX l' hl'
      obtain ⟨vs, rfl, shapes', _, goY⟩ := goY r' hr'
      obtain ⟨ys', rfl, len⟩ := from_part shapes'
      obtain ⟨Z', heldZ, targetZ, selZ, pZ⟩ := goX k Z hZ
      obtain ⟨W', heldW, targetW, selW, pW⟩ := goY ys.length (.one W) short
      obtain rfl := prefix_one pW
      rw [len, List.take_left] at heldW targetW selW
      rw [← extend_append] at judged
      refine ⟨l, us, ys', Z', from_length shapes, ?_, extend_known held nd, judged, heldZ, targetZ, selZ, pZ, heldW,
        targetW, selW⟩
      rw [extend_steps]
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact plain x paths l arg hl b hb
      · exact from_plain (from_take shapes k) plainZ b hb
    refine ⟨fun k Z plainZ hZ => ?_, fun X plainX hX => ?_⟩
    · obtain ⟨l, us, ys', Z', _, plain', known, judged, heldZ, targetZ, selZ, pZ, heldW, targetW, selW⟩ :=
        go k Z plainZ hZ
      have split : (l.extend (us.take k)).extend (us.drop k) = l.extend us := by
        rw [extend_append, List.take_append_drop]
      rw [← split] at judged known
      exact outside_prefix pZ (removed_outside facts rows gone last judged plain' known heldZ targetZ heldW targetW
        selZ selW)
    · obtain ⟨l, us, ys', Z', len, plain', _, judged, heldZ, targetZ, selZ, pZ, heldW, targetW, selW⟩ :=
        go xs.length X (by rw [List.take_length]; exact plainX) (whole hX)
      rw [len, List.take_length] at plain' heldZ targetZ selZ
      exact prefix_apart pZ (Sel.IsPrefix.refl _)
        (removed_apart facts gone last judged plain' heldZ targetZ heldW targetW selZ selW)
  · intro e he cat u hu
    obtain ⟨⟨paths, arg⟩, _, l, u', hl, held, target, sel, pre⟩ :=
      L.passed _ _ e.root u (row_cover he) rfl hu
    obtain ⟨z, sz, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel 0)
    have hz : rootSel S ga l.known.root = some z := sz.2
    rw [rooted _ _ hl] at hz
    have roots := roots_under enc (constant e he cat paths arg z hz)
    exact ⟨fun p hp => roots.1 p (pre.places_subset hp), fun b hb => roots.2 b (by rw [← pre.base_eq]; exact hb)⟩

/-! ## The call that starts an execution -/

/-- The entry's caller has no reference parameter and opens no state, so no answer of its row. -/
theorem outside_apart {o : OverlapAt T} (none_ : o.opened = []) (p q : RPlace T) :
    rowApart (Boundary.outside : Boundary T K) o p q = false := by
  have opened (a b : RPlace T) : besideOpened (Boundary.outside : Boundary T K) o a b = false := by
    obtain ⟨ra, as⟩ := a
    obtain ⟨rb, bs⟩ := b
    cases ra <;> cases rb <;> exact Bool.and_false _
  have states (a b : RPlace T) : statesApart o a b = false := by
    unfold statesApart
    rw [none_]
    obtain ⟨ra, as⟩ := a
    obtain ⟨rb, bs⟩ := b
    cases ra <;> cases rb <;> exact Bool.and_false _
  have uncovered : comparedCovers (Boundary.outside : Boundary T K) = [] := rfl
  obtain ⟨rp, ps⟩ := p
  obtain ⟨rq, qs⟩ := q
  unfold rowApart
  rw [uncovered]
  cases rp <;> cases rq <;>
    first
      | exact Bool.and_false _
      | exact (congrArg (_ && ·) (opened _ _)).trans (Bool.and_false _)
      | exact (congrArg (_ && ·) (states _ _)).trans (Bool.and_false _)
      | exact (congrArg (_ && ·) (Bool.and_false _)).trans (Bool.and_false _)

/-- The covers of the entry are apart in every store in which the paths of the
call that started it still select what it passed. -/
theorem entry_apart {e : EntryCall T} {start now : Store} (made : e.Made callee o v start a)
    (lawful : LawfulCells o.tc) (kept : e.Selects callee start a now) :
    CoversApart callee o v (start.recall now a) a := by
  have rows : RowApartOn (Boundary.outside : Boundary T K) e.state e.val (start.recall now e.act) e.act := by
    intro p q y says _
    rw [outside_apart made.unopened, outside_apart made.unopened] at says
    exact says.elim (fun h => by cases h) fun h => by cases h
  have facts := rowFacts (entry := start) (by rw [← made.cells]; exact lawful) kept.1 made.answers rows
  have gone : RowsRemoved e.state.tc (e.state.withRow (Boundary.outside : Boundary T K)).pr e.val
      (start.recall now e.act) e.act := by
    intro p q t w W _ says _ _
    have says : rowApart (Boundary.outside : Boundary T K) e.state p (q.extend [.part t w]) = true ∨
        rowApart (Boundary.outside : Boundary T K) e.state (q.extend [.part t w]) p = true := says
    rw [outside_apart made.unopened, outside_apart made.unopened] at says
    exact says.elim (fun h => by cases h) fun h => by cases h
  have linked : Linked e.state e.val (start.recall now e.act) e.act (fun _ => none) callee e.site.args o v
      (start.recall now a) a e.passed := by
    refine ⟨made.cells, made.chosen, ?_, made.steps⟩
    intro w cv x u mem root hu
    rw [rootSel_recall] at hu
    obtain ⟨arg, roots, rest⟩ := kept.2 w cv x u mem root hu
    exact ⟨arg, ⟨fun p hp => (recall_other (roots.1 p hp).1).trans (recall_other (roots.1 p hp).2).symm,
      fun b hb => (recall_other (roots.2 b hb).1).trans (recall_other (roots.2 b hb).2).symm⟩, rest⟩
  refine linked.coversApart facts.1 facts.2 gone (fun x _ l _ res => made.plain x l res) made.judged made.rooted ?_
  intro w hw cat paths _ z hz
  rcases made.owned w.root with ⟨x, root⟩ | ⟨_, unwritten⟩
  · rw [root] at hz
    cases hz
    exact one_root fun _ h => by cases h
  · exact absurd cat (unwritten w hw rfl)

end

/-! ## What acceptance gives of the constants a call passes -/

section
variable {prog : Prog T K}

omit [DecidableEq T] in
/-- The path passed for a parameter the callee writes is rooted at no
constant: the call passes none there [CONST-2], and a path of the caller's own
parameter is written by the caller's row [EFF-2]. -/
theorem passed_roots {self callee : Boundary T K} {b : BodyView T} {k : Nat} {site : CallSite}
    {ch : String → CodePath} {S : Store} {ga : ActId} (consts : constArgsOk prog site = true)
    (resolved : boundaryOf prog site.callee = some callee) (exact_ : eff2Check prog self b = none)
    (node : (b.node k).callSite? = some site)
    (chosen : ∀ y paths, callee.argument site.args y = some (.ref paths) → ch y ∈ paths)
    (constant : ∀ e ∈ self.row, e.cat = .writes → ∀ u, rootSel S ga (.refParam e.root) = some u →
      u.RootsIn fun R => ∀ k, R ≠ .constant k) :
    ∀ e ∈ callee.row, e.cat = .writes → ∀ paths, callee.argument site.args e.root = some (.ref paths) →
      ∀ z, rootSel S ga (ch e.root).root = some z → z.RootsIn fun R => ∀ k, R ≠ .constant k := by
  intro e he cat paths arg z hz
  have here := chosen e.root paths arg
  cases root : (ch e.root).root with
  | binding x =>
    rw [root] at hz
    cases hz
    exact one_root fun _ h => by cases h
  | state x =>
    rw [root] at hz
    obtain ⟨s, rfl⟩ := state_root hz
    exact one_root fun _ h => by cases h
  | constant c =>
    exfalso
    unfold Boundary.argument at arg
    obtain ⟨i, found, supplied⟩ := Option.bind_eq_some_iff.mp arg
    obtain ⟨li, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have param : callee.params[i]? = some callee.params[i] := List.getElem?_eq_getElem li
    unfold constArgsOk at consts
    rw [resolved] at consts
    have at_ := List.all_eq_true.mp consts i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp supplied).1)
    simp only [supplied, param] at at_
    have passes : (paths.any fun x => match x.root with
        | .constant _ => true
        | _ => false) = true := List.any_eq_true.mpr ⟨ch e.root, here, by rw [root]⟩
    have writes : (callee.row.any fun e => e.root == callee.params[i].name && e.cat == .writes) = true := by
      refine List.any_eq_true.mpr ⟨e, he, ?_⟩
      show (e.root == callee.params[i].name && e.cat == .writes) = true
      rw [eq_of_beq named, cat]
      simp
    rcases Bool.or_eq_true_iff.mp at_ with no | no
    · cases ((Bool.not_eq_true' _).mp no).symm.trans passes
    · cases ((Bool.not_eq_true' _).mp no).symm.trans writes
  | refParam y =>
    rw [root] at hz
    obtain ⟨x, path, write, _, in_⟩ := compared_effect (ComparedAs.row (ch := ch) e he) rfl arg chosen
    have wr : x.access.write = true := by simp [write, cat]
    have access : x ∈ callAccesses callee site.args := in_.resolve_right fun h => by
      rw [cat] at h
      cases h.1
    have xroot : x.access.path.root = .refParam y := by
      rw [path]
      exact root
    have inside : k < b.nodes.length := by
      refine Nat.lt_of_not_le fun le => ?_
      have other : b.node k = .other := by
        unfold BodyView.node
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none le]
        rfl
      rw [other] at node
      cases node
    obtain ⟨A, hA⟩ : ∃ A : PathAccess, A = { x.access with
        path := { root := .refParam y, steps := staticPrefix self.valueParams x.access.path.steps } } := ⟨_, rfl⟩
    have Awrite : A.write = true := by
      subst hA
      exact wr
    have Aroot : A.path.root = .refParam y := by
      subst hA
      rfl
    have shown : A ∈ exhibited prog self b := by
      unfold exhibited
      refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr inside, List.mem_filterMap.mpr ⟨x.access, ?_, ?_⟩⟩
      · refine List.mem_append_right _ ?_
        cases nk : b.node k with
        | call site' _ =>
          rw [nk] at node
          cases node
          simp only [resolved]
          exact List.mem_map.mpr ⟨x, access, rfl⟩
        | tail site' _ =>
          rw [nk] at node
          cases node
          simp only [resolved]
          exact List.mem_map.mpr ⟨x, access, rfl⟩
        | _ =>
          rw [nk] at node
          cases node
      · rw [hA]
        simp only [project, xroot]
    unfold eff2Check at exact_
    dsimp only at exact_
    split at exact_
    · cases exact_
    · rename_i none_
      have states := List.find?_eq_none.mp none_ A shown
      cases any : self.row.any (·.states A) with
      | false =>
        have fails : (!self.row.any (·.states A)) = true := by
          rw [any]
          rfl
        exact absurd fails states
      | true =>
        obtain ⟨e', he', says⟩ := List.any_eq_true.mp any
        unfold Entry.states at says
        obtain ⟨says, kind⟩ := Bool.and_eq_true_iff.mp says
        have name : y = e'.root :=
          SRoot.refParam.inj (Aroot.symm.trans (eq_of_beq (Bool.and_eq_true_iff.mp says).1))
        subst name
        refine constant e' he' ?_ z hz
        rw [Awrite] at kind
        simpa using kind

variable [TypeSys T] {states : String → Nat → OverlapAt T}

/-- The row of an accepted function states what its body exhibits. -/
theorem accepted_row (h : Accepted prog states) {fn : String} {f : Fn T K} {b : BodyView T}
    (hf : prog.fn? fn = some f) (hb : f.body = some b) : eff2Check prog f.boundary b = none := by
  have ok := accepted_fn h hf
  unfold fnCheck at ok
  rw [hb] at ok
  dsimp only at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · exact Option.map_eq_none_iff.mp ok

/-- EFF-5 of an accepted call. -/
theorem accepted_call {self : Boundary T K} {st : OverlapAt T} {i : Nat} {node : NodeView T} {site : CallSite}
    (ok : nodeCheck prog self st i node = none) (call : node.callSite? = some site) :
    ∃ callee, boundaryOf prog site.callee = some callee ∧ eff5Check (st.withRow self) callee site = none := by
  have here : callCheck prog self st i site = none := by
    cases node with
    | call site' _ =>
      cases call
      exact ok
    | tail site' facts =>
      cases call
      have ok : (match fn10Check self site facts with
        | some f => some (L6Fail.fn10 i f)
        | none => callCheck prog self st i site) = none := ok
      split at ok
      · cases ok
      · exact ok
    | _ => cases call
  unfold callCheck at here
  split at here
  · cases here
  · rename_i callee resolved
    split at here
    · cases here
    · exact ⟨callee, resolved, Option.map_eq_none_iff.mp here⟩

end

end CallProof
end Kernel
