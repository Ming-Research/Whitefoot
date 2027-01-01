module

public import Whitefoot.CallProof.RangeElements
public import Whitefoot.CallProof.PresentLocations
public import Whitefoot.CallProof.Answers
public import Whitefoot.CallProof.Walks
public import Whitefoot.CallProof.Removals
public import Whitefoot.CallProof.Widened
public import Whitefoot.CallProof.Graph
public import Whitefoot.StateProof.ComparedCalls
public import Whitefoot.ViewsAgree
public import Whitefoot.ViewsProof.Pairs
public import Whitefoot.ViewsProof.Targets

/-!
# From a call's verdict to the covers of the activation it begins [EFF-5]

`rowApartOn`: where the covers of an activation's function are apart in a
store (`CoversApart`), what a node's answer for two places of different roots
says is true there, for two parameters `ok` holds of. `rowFacts` gives part
L4's comparison those answers, and `rowsRemoved` is the same of a window's last
elements. `grounded` gives both for the answers that separate one pair of
locations, those whether two places are apart kept only at the pair's roots.
Each is said of the places as a call reaches them too (`separated_rows`).

`Linked.coversApart` is the step from a caller to its callee. Each cover of
the callee stands for a path the call compared (`compared_effect`), so the
call's judgment (`compared_disjoint`), read in the store in question
(`ViewsProof.locationsApart`, `ViewsProof.cutClears`), keeps what the covers
select apart. `caller_names` says which parameters of the caller the pairs
start at. `covers_transfer` carries the same from one node of a function
to another.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open Joins RowComparison RowOperands StateProof.ComparedCalls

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

variable [TypeSys T] [ContractReads K]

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
        have root : p = ⟨.refParam rd.read.param, []⟩ := self_path found arg hp
        subst root
        exact ⟨⟨rd.read.param, rfl⟩, fun _ _ => ⟨_, .read rd own reads (by simpa using captured) hown⟩⟩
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
theorem declared_effect {w : Bool} {c q : CodePath} {x : String} {paths : List CodePath}
    (h : ComparedAs callee args ch w c q) (root : c.root = .refParam x)
    (arg : callee.argument args x = some (.ref paths))
    (mem : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths) :
    ∃ e : CallEffect, e.access.path = q ∧ e.access.write = w ∧
      callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callee.substRow args ∨ (w = false ∧ e ∈ footprint callee args)) := by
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
    unfold Boundary.substRow
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    simp only [found, supplied]
    exact List.mem_map.mpr ⟨ch e.root, here, rfl⟩
  | read rd own hr hc _ =>
    have name : rd.read.param = x := SRoot.refParam.inj root
    subst name
    refine ⟨{ arg := i, declared := none, access := { write := false, path := _ } }, rfl, rfl, found,
      .inr ⟨rfl, ?_⟩⟩
    unfold footprint footprintAt
    refine List.mem_flatMap.mpr ⟨rd, List.mem_filter.mpr ⟨hr, by simp [hc]⟩, ?_⟩
    simp only [found, supplied]
    exact List.mem_flatMap.mpr ⟨ch rd.read.param, here, List.mem_map.mpr ⟨_, chosen_choice mem rd.others, rfl⟩⟩

theorem compared_effect {w : Bool} {c q : CodePath} {x : String} {paths : List CodePath}
    (h : ComparedAs callee args ch w c q) (root : c.root = .refParam x)
    (arg : callee.argument args x = some (.ref paths))
    (mem : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths) :
    ∃ e : CallEffect, e.access.path = q ∧ e.access.write = w ∧
      callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callAccesses callee args ∨ (w = false ∧ e ∈ footprint callee args)) := by
  obtain ⟨e, path, write, idx, member⟩ := declared_effect h root arg mem
  exact ⟨e, path, write, idx, member.imp_left (List.mem_append_left _)⟩

omit [TypeSys T] [ContractReads K] in
/-- What a call shows for an entry of the callee's row, at a path the call
passes for the entry's parameter. -/
theorem row_access {e : Entry} {paths : List CodePath} {a : CodePath} (he : e ∈ callee.row)
    (arg : callee.argument args e.root = some (.ref paths)) (mem : a ∈ paths) :
    ∃ x ∈ callAccesses callee args, x.access =
      ⟨e.cat == .writes, { a with steps := a.steps ++ e.steps.map (substStep callee args) }⟩ := by
  unfold Boundary.argument at arg
  obtain ⟨i, found, supplied⟩ := Option.bind_eq_some_iff.mp arg
  refine ⟨CallEffect.mk i ⟨e.cat == .writes, { a with
      steps := a.steps ++ e.steps.map (substStep callee args) }⟩ (some e.steps), ?_, rfl⟩
  unfold callAccesses Boundary.substRow
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  simp only [found, supplied]
  exact List.mem_map.mpr ⟨a, mem, rfl⟩

/-- Two effects of a call that different arguments supply, one a write, are
compared and judged disjoint, in one order or the other. -/
theorem compared_disjoint [DecidableEq T] {st : OverlapAt T} {site : CallSite} {a b : CallEffect}
    (ok : eff5Check st callee site = none)
    (ha : a ∈ callAccesses callee site.args ∨ (a.access.write = false ∧ a ∈ footprint callee site.args))
    (hb : b ∈ callAccesses callee site.args ∨ (b.access.write = false ∧ b ∈ footprint callee site.args))
    (ne : a.arg ≠ b.arg) (write : (a.access.write || b.access.write) = true) :
    ((a, b) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∧
        st.disjoint a.access.path b.access.path = true) ∨
      ((b, a) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∧
        st.disjoint b.access.path a.access.path = true) := by
  have pair : (a, b) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (b, a) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) := by
    rcases ha with ha | ⟨wa, ha⟩ <;> rcases hb with hb | ⟨wb, hb⟩
    · exact own_compared ha hb (.inl ne)
    · exact .inr (feet_compared hb ha ne)
    · exact .inl (feet_compared ha hb ne.symm)
    · rw [wa, wb] at write
      cases write
  have clear : (eff5Check st callee site).isNone = true := by rw [ok]; rfl
  rcases pair with h | h
  · exact .inl ⟨h, ViewsProof.compared_apart clear h write⟩
  · exact .inr ⟨h, ViewsProof.compared_apart clear h (by rw [Bool.or_comm]; exact write)⟩

end

variable [DecidableEq T] [TypeSys T] [ContractReads K]

omit [TypeSys T] in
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
variable {ok : String → Prop} {self : Boundary T K} {o : OverlapAt T} {val : Valuation} {now entry : Store}
  {act : ActId}

omit [TypeSys T] in
theorem take_present {tc : TypeCells T} {r : SRoot} {ts : List (StepR T)} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).Present tc val now act x) (n : Nat) :
    ∃ y, (⟨r, ts.take n⟩ : RPlace T).Present tc val now act y ∧ Encloses (some y) x.places x.base? := by
  rcases h with h | ⟨front, t, lo, hi, z, eq, hz, cut⟩
  · obtain ⟨y, hy, enc⟩ := take_stands (n := n) h
    exact ⟨y, .inl hy, enc⟩
  have eq : ts = front ++ [.range t lo hi] := eq
  subst eq
  have stands : LocStands tc val now act (fun _ => none) (.path ⟨r, front⟩) z := ⟨hz.1, rfl, hz.2⟩
  exact around_below (below_of stands cut) n

/-- Separation including a last range that no longer stands. -/
def SeparateNow (tc : TypeCells T) (val : Valuation) (now : Store) (act : ActId) (p q : RPlace T) : Prop :=
  ∀ Y, q.Present tc val now act Y →
    (∀ X, p.Present tc val now act X → X.Apart Y) ∧
    ∀ k Z, (p.take k).Stands tc val now act Z → Y.clears Z

omit [TypeSys T] in
theorem SeparateNow.standing {tc : TypeCells T} {p q : RPlace T} (h : SeparateNow tc val now act p q) :
    Separate tc val now act p q := by
  intro y hy
  obtain ⟨one, two⟩ := h y (.inl hy)
  exact ⟨fun x hx => one x (.inl hx), two⟩

omit [TypeSys T] in
theorem separate_every_path {tc : TypeCells T} {r s : SRoot}
    (all : ∀ ps qs, Separate tc val now act ⟨r, ps⟩ ⟨s, qs⟩) (ps qs : List (StepR T)) :
    SeparateNow tc val now act ⟨r, ps⟩ ⟨s, qs⟩ := by
  have root : ∀ {a : SRoot} {ss : List (StepR T)} {x : Sel},
      (⟨a, ss⟩ : RPlace T).Present tc val now act x →
      ∃ z, (⟨a, []⟩ : RPlace T).Stands tc val now act z ∧ Encloses (some z) x.places x.base? := by
    intro a ss x hx
    obtain ⟨z, hz, enc⟩ := take_present hx 0
    refine ⟨z, ?_, enc⟩
    rcases hz with hz | ⟨front, t, lo, hi, _, eq, _⟩
    · exact hz
    · have bad : [] = front ++ [StepR.range t lo hi] := eq
      simp at bad
  intro Y hY
  obtain ⟨v, hv, ev⟩ := root hY
  obtain ⟨_, two⟩ := all ps [] v hv
  refine ⟨fun X hX => ?_, fun k z hz => clears_under (two k z hz) ev⟩
  obtain ⟨u, hu, eu⟩ := root hX
  exact apart_under ((all [] [] v hv).1 u hu) eu ev

omit [TypeSys T] in
/-- Places that go on from two places whose walks are apart are apart too. -/
theorem walks_apart_take {tc : TypeCells T} {r s : SRoot} {ps qs : List (StepR T)} {n m : Nat}
    (h : WalksApart tc val now act ⟨r, ps.take n⟩ ⟨s, qs.take m⟩) : WalksApart tc val now act ⟨r, ps⟩ ⟨s, qs⟩ := by
  intro mY Y hY
  obtain ⟨mB, B, hB, eB⟩ := walks_take hY m
  obtain ⟨one, two⟩ := h mB B hB
  have apart : ∀ (as : List (StepR T)) (mX : Bool) (X : Sel), as.take n = ps.take n →
      (⟨r, as⟩ : RPlace T).WalksTo tc val now act mX X → X.Apart Y := by
    intro as mX X same hX
    obtain ⟨mA, A, hA, eA⟩ := walks_take hX n
    have hA : (⟨r, as.take n⟩ : RPlace T).WalksTo tc val now act mA A := hA
    rw [same] at hA
    exact apart_under (one mA A hA) eA eB
  refine ⟨fun mX X hX => apart ps mX X rfl hX, fun k Z short hZ => ?_⟩
  have short : k < ps.length := short
  rcases Nat.lt_or_ge k n with lt | ge
  · refine clears_under (two k Z ?_ ?_) eB
    · show k < (ps.take n).length
      rw [List.length_take]
      omega
    · show (⟨r, (ps.take n).take k⟩ : RPlace T).WalksTo tc val now act true Z
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)]
      exact hZ
  · refine clears_of_apart (apart (ps.take k) true Z ?_ hZ).swap
    rw [List.take_take, Nat.min_eq_left ge]

omit [TypeSys T] in
theorem walks_every_path {tc : TypeCells T} {r s : SRoot}
    (all : ∀ ps qs, Separate tc val now act ⟨r, ps⟩ ⟨s, qs⟩) (ps qs : List (StepR T)) :
    WalksApart tc val now act ⟨r, ps⟩ ⟨s, qs⟩ :=
  walks_under fun a b ha hb => (all [] [] b (stands_of_steps List.not_mem_nil hb rfl)).1 a
    (stands_of_steps List.not_mem_nil ha rfl)

/-- Two places that go on from two covers are separate, each read as a call
reaches it or not. -/
theorem separate_covers (H : CoversApart ok self o val now act) {v w : Bool} {x y : String}
    {ps qs ps' qs' : List (StepR T)} {n m : Nat} (cx : o.CoverAt self v x (ps.take n))
    (cy : o.CoverAt self w y (qs.take m)) (hp : StepsReached ps ps') (hq : StepsReached qs qs') (ne : x ≠ y)
    (kept : ok x ∧ ok y) (write : (v || w) = true) :
    SeparateNow o.tc val now act ⟨.refParam x, ps'⟩ ⟨.refParam y, qs'⟩ := by
  intro Y hY
  obtain ⟨Y₀, sY, eY⟩ := take_present hY m
  obtain ⟨one, two⟩ := H.reached v w x y _ _ _ _ cx cy (hp.take n) (hq.take m) ne kept.1 kept.2 write Y₀ sY
  have apart : ∀ (as : List (StepR T)) (X : Sel), as.take n = ps'.take n →
      (⟨.refParam x, as⟩ : RPlace T).Present o.tc val now act X → X.Apart Y := by
    intro as X same hX
    obtain ⟨X₀, sX, eX⟩ := take_present hX n
    rw [same] at sX
    exact apart_under (one X₀ sX) eX eY
  refine ⟨fun X hX => apart ps' X rfl hX, fun k Z hZ => ?_⟩
  rcases Nat.lt_or_ge k n with lt | ge
  · have short : (⟨.refParam x, (ps'.take n).take k⟩ : RPlace T).Stands o.tc val now act Z := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)]
      exact hZ
    exact clears_under (two k Z short) eY
  · refine clears_of_apart (apart (ps'.take k) Z ?_ (.inl hZ)).swap
    rw [List.take_take, Nat.min_eq_left ge]

omit [TypeSys T] in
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
theorem rowApart_grounds (H : CoversApart ok self o val now act)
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
    obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨⟨b, t⟩, mem, h⟩ := List.any_eq_true.mp h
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
  unfold rowApart coversApart at h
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

/-- Two places a node's answer holds apart are separate in a store in which its
function's covers are apart, its reference parameters miss its opened states
and states of different types have different roots. This includes the places
as a call reaches them. -/
theorem separated_rows (H : CoversApart ok self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') {p q : RPlace T} {ps qs : List (StepR T)}
    (kept : RootsKept ok p.root q.root) (h : rowApart self o p q = true) (hp : StepsReached p.steps ps)
    (hq : StepsReached q.steps qs) : SeparateNow o.tc val now act ⟨p.root, ps⟩ ⟨q.root, qs⟩ ∧
      SeparateNow o.tc val now act ⟨q.root, qs⟩ ⟨p.root, ps⟩ := by
  obtain ⟨rp, as⟩ := p
  obtain ⟨rq, bs⟩ := q
  rcases rowApart_grounds H rooted opened distinct h with all | ⟨x, y, v, w, n, m, ep, eq, ne, write, cx, cy⟩
  · exact ⟨separate_every_path (fun a b => (all a b).1) ps qs,
      separate_every_path (fun b a => (all a b).2) qs ps⟩
  · cases ep
    cases eq
    have kept := kept x y rfl rfl
    exact ⟨separate_covers H cx cy hp hq ne kept write,
      separate_covers H cy cx hq hp ne.symm kept.symm (by rw [Bool.or_comm]; exact write)⟩

/-- The same of what the two places select during a whole call. -/
theorem walked_rows (H : CoversApart ok self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') {p q : RPlace T} {ps qs : List (StepR T)}
    (kept : RootsKept ok p.root q.root) (h : rowApart self o p q = true) (hp : StepsReached p.steps ps)
    (hq : StepsReached q.steps qs) : WalksApart o.tc val now act ⟨p.root, ps⟩ ⟨q.root, qs⟩ ∧
      WalksApart o.tc val now act ⟨q.root, qs⟩ ⟨p.root, ps⟩ := by
  obtain ⟨rp, as⟩ := p
  obtain ⟨rq, bs⟩ := q
  rcases rowApart_grounds H rooted opened distinct h with all | ⟨x, y, v, w, n, m, ep, eq, ne, write, cx, cy⟩
  · exact ⟨walks_every_path (fun a b => (all a b).1) ps qs, walks_every_path (fun b a => (all a b).2) qs ps⟩
  · cases ep
    cases eq
    have kept := kept x y rfl rfl
    exact ⟨walks_apart_take (H.during v w x y _ _ _ _ cx cy (hp.take n) (hq.take m) ne kept.1 kept.2 write),
      walks_apart_take (H.during w v y x _ _ _ _ cy cx (hq.take m) (hp.take n) ne.symm kept.2 kept.1
        (by rw [Bool.or_comm]; exact write))⟩

/-- What a node's answer for two places of different roots says of a store in
which its function's covers are apart, its reference parameters miss its
opened states and states of different types have different roots. -/
theorem rowApartOn (H : CoversApart ok self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') :
    RowApartOn ok self o val now act := by
  intro p q ps qs y kept says hp hq hy
  rcases says with h | h
  · exact (separated_rows H rooted opened distinct kept h hp hq).1.standing y hy
  · exact (separated_rows H rooted opened distinct (fun a b ea eb => (kept b a eb ea).symm) h hq hp).2.standing y hy

/-- The same of a place apart from one that ends in a window's last elements. -/
theorem rowsRemoved {ans : Query T → Bool} (H : CoversApart ok self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (stated : ∀ p q, ans (.apart p q) = true → rowApart self o p q = true ∧ RootsKept ok p.root q.root) :
    RowsRemoved o.tc ans val now act := by
  rintro ⟨rp, ps⟩ ⟨rq, qs⟩ t a W last says hq cq
  have kept : RootsKept ok rp rq := by
    rcases says with h | h
    · exact (stated _ _ h).2
    · exact fun a b ea eb => ((stated _ _ h).2 b a eb ea).symm
  have says : rowApart self o ⟨rp, ps⟩ ⟨rq, qs ++ [.part t a]⟩ = true ∨
      rowApart self o ⟨rq, qs ++ [.part t a]⟩ ⟨rp, ps⟩ = true := says.imp (fun h => (stated _ _ h).1) fun h =>
        (stated _ _ h).1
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
  have kept := kept x y rfl rfl
  rcases Nat.lt_or_ge qs.length m with lt | le
  · -- The cover names the part itself.
    rw [List.take_of_length_le (by rw [List.length_append]; exact lt)] at cy
    obtain ⟨first, whole⟩ := H.removed v w x y _ qs t a cx cy ne kept.1 kept.2 write last W standsW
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
    exact finish (separate_covers H cx cy (.inl rfl) (.inl rfl) ne kept write).standing

/-- Answers of a node, as part L4's comparison reads them: the state's own in
the store they were given in, and the row's in the store in question. -/
theorem rowFacts {ans : Query T → Bool} (cells : LawfulCells o.tc) (held : heldWellFormed now act = true)
    (answers : ∀ q, q.isApart = false → ans q = true → q.holds o.tc val entry act = true)
    (stated : ∀ p q, ans (.apart p q) = true → rowApart self o p q = true ∧ RootsKept ok p.root q.root)
    (h : RowApartOn ok self o val now act) :
    RowFacts o.tc ans val entry now act ∧ RowsClear o.tc ans val now act := by
  refine facts_of cells held answers fun p q yes => ?_
  obtain ⟨says, kept⟩ := stated p q yes
  exact ⟨fun y hy => h p q _ _ y kept (.inl says) (.inl rfl) (.inl rfl) hy,
    fun x hx => h q p _ _ x (fun a b ea eb => (kept b a eb ea).symm) (.inr says) (.inl rfl) (.inl rfl) hx⟩

/-- Answers, true where they were given, that separate two locations in one
order or the other, with what the rows' answers among them say of a store, of
two places as a call reaches them too (`RowSays` for widened answers) and of what
they select during a whole call (`RowWalks`). -/
def Grounded (o : OverlapAt T) (val : Valuation) (entry now : Store) (act : ActId) (l l' : Loc T) : Prop :=
  ∃ ans : Query T → Bool, RowFacts o.tc ans val entry now act ∧ RowsClear o.tc ans val now act ∧
    RowsRemoved o.tc ans val now act ∧ RowSays o.tc (widened ans) val now act ∧
      RowWalks o.tc (widened ans) val now act ∧
      (judgeLoc o.tc ans l l' = .disjoint ∨ judgeLoc o.tc ans l' l = .disjoint)

omit [TypeSys T] in
theorem Grounded.swap {l l' : Loc T} (h : Grounded o val entry now act l l') : Grounded o val entry now act l' l :=
  let ⟨ans, facts, rows, gone, reach, walks, judged⟩ := h
  ⟨ans, facts, rows, gone, reach, walks, judged.symm⟩

omit [TypeSys T] in
/-- The two locations as a call reaches them are separated by answers that are
as true. -/
theorem Grounded.widen {l r l' r' : Loc T} (h : Grounded o val entry now act l r) (hl : LocReached l l')
    (hr : LocReached r r') : ∃ ans, RowFacts o.tc ans val entry now act ∧ RowsClear o.tc ans val now act ∧
      RowSays o.tc ans val now act ∧ RowWalks o.tc ans val now act ∧
      (judgeLoc o.tc ans l' r' = .disjoint ∨ judgeLoc o.tc ans r' l' = .disjoint) :=
  let ⟨_, facts, _, _, reach, walks, judged⟩ := h
  let ⟨facts', rows'⟩ := facts_widened facts reach
  ⟨_, facts', rows', reach, walks, judged.imp (judgeLoc_widen hl hr) (judgeLoc_widen hr hl)⟩

/-- A pair separated by true answers (`SeparatedByTrue`) is so in a store in
which the function's covers are apart, where the reference parameters the two
start at are ones the covers speak of. -/
theorem grounded (H : CoversApart ok self o val now act)
    (rooted : ∀ w c x l, (w, c) ∈ comparedCovers self → c.root = .refParam x → o.resolve c = some l →
      l.known.root = .refParam x)
    (opened : ∀ x a u v, self.refParams.contains x = true → o.openedNames.contains a = true →
      rootSel now act (.refParam x) = some u → rootSel now act (.state a) = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R')
    (distinct : ∀ a t a' t' u v, (a, t) ∈ o.opened → (a', t') ∈ o.opened → t ≠ t' →
      rootSel now act (.state a) = some u → rootSel now act (.state a') = some v →
      u.RootsIn fun R => v.RootsIn fun R' => R ≠ R') (cells : LawfulCells o.tc)
    (held : heldWellFormed now act = true) {l l' : Loc T}
    (sep : SeparatedByTrue o.tc (o.withRow self).pr val entry act l l')
    (kept : RootsKept ok l.known.root l'.known.root) : Grounded o val entry now act l l' := by
  obtain ⟨ans, true_, sep⟩ := sep
  have stated : ∀ p q, atRoots ans l.known.root l'.known.root (.apart p q) = true →
      rowApart self o p q = true ∧ RootsKept ok p.root q.root := by
    intro p q h
    refine ⟨(true_ _ (atRoots_given h)).1, ?_⟩
    rcases atRoots_roots h with ⟨ep, eq⟩ | ⟨ep, eq⟩
    · rw [ep, eq]
      exact kept
    · rw [ep, eq]
      exact fun a b ea eb => (kept b a eb ea).symm
  obtain ⟨facts, clear⟩ := rowFacts (entry := entry) cells held
    (fun q no yes => (true_ q (atRoots_given yes)).2 no) stated (rowApartOn H rooted opened distinct)
  have reach : ∀ P Q, widened (atRoots ans l.known.root l'.known.root) (.apart P Q) = true →
      SeparateNow o.tc val now act P Q ∧ SeparateNow o.tc val now act Q P := by
    intro P Q yes
    obtain ⟨p, q, says, rp, rq, hp, hq⟩ := widened_apart.mp yes
    obtain ⟨says, kept⟩ := stated p q says
    have pair := separated_rows H rooted opened distinct kept says hp hq
    rw [← rp, ← rq] at pair
    exact pair
  have walks : ∀ P Q, widened (atRoots ans l.known.root l'.known.root) (.apart P Q) = true →
      WalksApart o.tc val now act P Q ∧ WalksApart o.tc val now act Q P := by
    intro P Q yes
    obtain ⟨p, q, says, rp, rq, hp, hq⟩ := widened_apart.mp yes
    obtain ⟨says, kept⟩ := stated p q says
    have pair := walked_rows H rooted opened distinct kept says hp hq
    rw [← rp, ← rq] at pair
    exact pair
  refine ⟨_, facts, clear, rowsRemoved H rooted opened distinct stated, ⟨?_, ?_⟩,
    fun p q yes => yes.elim (fun h => (walks p q h).1) (fun h => (walks q p h).2),
    .inl ((judgeLoc_atRoots l l').trans sep)⟩
  · intro p q y yes
    exact (yes.elim (fun h => (reach p q h).1) (fun h => (reach q p h).2)).standing y
  · intro p q x yes hx
    obtain ⟨one, two⟩ := (yes.elim (fun h => (reach p q h).2) (fun h => (reach q p h).1)) x (.inr hx)
    exact ⟨fun y hy => (one y hy).swap, two⟩

end

/-! ## From one node of a function to another -/

omit [TypeSys T] in
theorem stands_alike {tc : TypeCells T} {v w : Valuation} {s u : Store} {a b : ActId} {r r' : SRoot}
    {ts us : List (StepR T)} {x : Sel} (h : (⟨r, ts⟩ : RPlace T).Stands tc v s a x) (shapes : SameShapes ts us)
    (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    (⟨r', us⟩ : RPlace T).Stands tc w u b x := by
  obtain ⟨nd, z, hz, st⟩ := steps_of_stands h
  obtain ⟨hz', ok⟩ := root z hz
  have alike := from_shapes shapes false
  exact stands_of_steps (from_deref alike nd) hz' (steps_alike alike vals (fun no => by cases no) nd ok st)

section
variable {tc : TypeCells T} {v w : Valuation} {s u : Store}

/-! ## A range below the length, read alike in two stores -/

omit [DecidableEq T] [TypeSys T] in
/-- Steps read alike from one selection, the first ending in a range: what
stands before the range is one selection, and the ends have the same values. -/
theorem below_alike {many : Bool} {ss us : List (StepR T)} {t : T} {lo hi : Sym} {z y : Sel}
    (shapes : SameFrom many (ss ++ [.range t lo hi]) us) (vals : SamePositions v w (ss ++ [.range t lo hi]) us)
    (elems : many = true → ∃ b es, z = .elems b es) (nd : .deref ∉ ss)
    (hz : z.RootsIn fun R => s.root? R = u.root? R) (h : stepsFrom tc v s z ss = some y) :
    ∃ us' t' lo' hi', us = us' ++ [.range t' lo' hi'] ∧ us'.length = ss.length ∧ v lo = w lo' ∧ v hi = w hi' ∧
      (t = t' ∨ ∃ b es, y = .elems b es) ∧ y.RootsIn fun R => s.root? R = u.root? R := by
  unfold SamePositions at vals
  induction ss generalizing us z many with
  | nil =>
    rw [List.nil_append] at shapes vals
    obtain rfl : z = y := Option.some.inj h
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      cases us with
      | cons => cases after
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
        cases b with
        | range t' lo' hi' =>
          simp only [StepR.syms, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vals
          refine ⟨[], t', lo', hi', rfl, rfl, vals.1, vals.2, ?_, hz⟩
          rcases here with shape | ⟨many, _⟩
          · simp only [StepR.shape, StepR.range.injEq, and_true] at shape
            exact .inl shape
          · exact .inr (elems many)
        | _ =>
          exfalso
          rcases here with shape | ⟨_, both⟩
          · simp only [StepR.shape, reduceCtorEq] at shape
          · cases both
  | cons a ss ih =>
    rw [List.cons_append] at shapes vals
    cases us with
    | nil => cases shapes
    | cons b us =>
      obtain ⟨here, after⟩ := shapes
      simp only [List.map_cons, List.cons.injEq] at vals
      obtain ⟨x, formed, rest⟩ := from_cons h
      have ne : a ≠ .deref := fun e => nd (e ▸ List.mem_cons_self)
      obtain ⟨us', t', lo', hi', eq, len, more⟩ := ih after vals.2
        (fun many => many_elems many (formation_sel formed)) (fun mem => nd (List.mem_cons_of_mem _ mem))
        (step_roots hz ne (formation_sel formed)) rest
      exact ⟨b :: us', t', lo', hi', congrArg (b :: ·) eq, congrArg Nat.succ len, more⟩

omit [TypeSys T] in
/-- A path that ends in a range past the length holds the same below it, read
by steps of the same shapes and values in a store that agrees at its root. -/
theorem standsBelow_alike {a b : ActId} {r r' : SRoot} {ts us : List (StepR T)} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).StandsBelow tc v s a x) (shapes : SameShapes ts us) (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    ∃ x', (⟨r', us⟩ : RPlace T).StandsBelow tc w u b x' ∧ x.IsPrefix x' := by
  obtain ⟨front, t, lo, hi, z, eq, hz, cut⟩ := h
  have eq : ts = front ++ [.range t lo hi] := eq
  subst eq
  obtain ⟨nd, y, hy, steps⟩ := steps_of_stands hz
  obtain ⟨_, agree⟩ := root y hy
  obtain ⟨us', t', lo', hi', rfl, len, eLo, eHi, same, roots⟩ :=
    below_alike (from_shapes shapes false) vals (fun no => by cases no) nd agree steps
  have front_ := shapes_take shapes front.length
  have vals_ := positions_take vals front.length
  rw [List.take_left, ← len, List.take_left] at front_ vals_
  have there := stands_alike hz front_ vals_ root
  obtain ⟨x', hx', sub⟩ := rangeBelow_alike same roots (Sel.IsPrefix.refl z) cut
  rw [eLo, eHi] at hx'
  exact ⟨x', ⟨us', t', lo', hi', z, rfl, there, hx'⟩, sub⟩

omit [TypeSys T] in
theorem present_alike {a b : ActId} {r r' : SRoot} {ts us : List (StepR T)} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).Present tc v s a x) (shapes : SameShapes ts us) (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    ∃ x', (⟨r', us⟩ : RPlace T).Present tc w u b x' ∧ x.IsPrefix x' := by
  rcases h with h | h
  · exact ⟨x, .inl (stands_alike h shapes vals root), .refl x⟩
  obtain ⟨x', h', pre⟩ := standsBelow_alike h shapes vals root
  exact ⟨x', .inr h', pre⟩

omit [TypeSys T] in
theorem walks_alike {a b : ActId} {r r' : SRoot} {ts us : List (StepR T)} {m : Bool} {x : Sel}
    (h : (⟨r, ts⟩ : RPlace T).WalksTo tc v s a m x) (shapes : SameShapes ts us) (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    (⟨r', us⟩ : RPlace T).WalksTo tc w u b m x := by
  obtain ⟨nd, z, hz, walk⟩ := h
  obtain ⟨hz', agree⟩ := root z hz
  have alike := from_shapes shapes false
  exact ⟨from_deref alike nd, z, hz', walk_alike alike vals (fun no => by cases no) nd agree walk⟩

omit [TypeSys T] in
/-- Places read alike in two stores are apart in one where they are in the other. -/
theorem walks_transfer {a b : ActId} {r r' q q' : SRoot} {ts us ts' us' : List (StepR T)}
    (H : WalksApart tc w u b ⟨r', us⟩ ⟨q', us'⟩) (shapes : SameShapes ts us) (vals : SamePositions v w ts us)
    (root : ∀ z, rootSel s a r = some z → rootSel u b r' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R)
    (shapes' : SameShapes ts' us') (vals' : SamePositions v w ts' us')
    (root' : ∀ z, rootSel s a q = some z → rootSel u b q' = some z ∧ z.RootsIn fun R => s.root? R = u.root? R) :
    WalksApart tc v s a ⟨r, ts⟩ ⟨q, ts'⟩ := by
  intro m y hy
  obtain ⟨one, two⟩ := H m y (walks_alike hy shapes' vals' root')
  refine ⟨fun m' x hx => one m' x (walks_alike hx shapes vals root), fun k z short hz =>
    two k z ?_ (walks_alike (r := r) (ts := ts.take k) hz (shapes_take shapes k) (positions_take vals k) root)⟩
  have len : ts.length = us.length := from_length (from_shapes shapes false)
  have short : k < ts.length := short
  show k < us.length
  omega

end

omit [DecidableEq T] [TypeSys T] in
theorem plain_shapes {ts us : List (StepR T)} (h : SameShapes ts us) (plain : PlainSteps ts) : PlainSteps us := by
  have kind : ∀ b : StepR T, b.shape.isNamed = b.isNamed := fun b => by cases b <;> rfl
  intro b hb
  have mem : b.shape ∈ ts.map StepR.shape := by
    rw [show ts.map StepR.shape = us.map StepR.shape from h]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨a, ha, e⟩ := List.mem_map.mp mem
  rw [← kind b, ← e, kind a]
  exact plain a ha

omit [DecidableEq T] [TypeSys T] in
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

theorem covers_transfer {ok : String → Prop} {self : Boundary T K} {o o₀ : OverlapAt T} {v v₀ : Valuation} {s s₀ : Store} {a a₀ : ActId}
    (H : CoversApart ok self o₀ v₀ s₀ a₀) (cells : o.tc = o₀.tc)
    (alike : ∀ w c x ts, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      o.resolve c = some (.path ⟨.refParam x, ts⟩) →
      ∃ us, o₀.resolve c = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us ∧ SamePositions v v₀ ts us)
    (refs : ∀ w c x u, (w, c) ∈ comparedCovers self → c.root = .refParam x →
      rootSel s a (.refParam x) = some u →
      rootSel s₀ a₀ (.refParam x) = some u ∧ u.RootsIn fun R => s.root? R = s₀.root? R) :
    CoversApart ok self o v s a := by
  have go : ∀ {w : Bool} {x : String} {ts : List (StepR T)}, o.CoverAt self w x ts →
      ∃ us, o₀.CoverAt self w x us ∧ SameShapes ts us ∧
        (∀ X, (⟨.refParam x, ts⟩ : RPlace T).Stands o.tc v s a X →
          (⟨.refParam x, us⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ X) ∧
        (∀ k X, (⟨.refParam x, ts.take k⟩ : RPlace T).Stands o.tc v s a X →
          (⟨.refParam x, us.take k⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ X) ∧
        ∀ ts', StepsReached ts ts' → ∃ us', StepsReached us us' ∧
          (∀ X, (⟨.refParam x, ts'⟩ : RPlace T).Present o.tc v s a X →
            ∃ X', (⟨.refParam x, us'⟩ : RPlace T).Present o₀.tc v₀ s₀ a₀ X' ∧ X.IsPrefix X') ∧
          ∀ k X, (⟨.refParam x, ts'.take k⟩ : RPlace T).Stands o.tc v s a X →
            (⟨.refParam x, us'.take k⟩ : RPlace T).Stands o₀.tc v₀ s₀ a₀ X := by
    rintro w x ts ⟨c, hc, root, res⟩
    obtain ⟨us, res', shapes, vals⟩ := alike w c x ts hc root res
    have same := fun z hz => refs w c x z hc root hz
    rw [cells]
    exact ⟨us, ⟨c, hc, root, res'⟩, shapes, fun X hX => stands_alike hX shapes vals same,
      fun k X hX => stands_alike hX (shapes_take shapes k) (positions_take vals k) same, fun ts' reached =>
        let ⟨us', reached', shapes', vals'⟩ := shapes_reached shapes vals reached
        ⟨us', reached', fun X hX => present_alike hX shapes' vals' same,
          fun k X hX => stands_alike hX (shapes_take shapes' k) (positions_take vals' k) same⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v' w x y xs ys xs' ys' cx cy rx ry ne kx ky write Y hY
    obtain ⟨us, cx', _, _, _, goX⟩ := go cx
    obtain ⟨vs, cy', _, _, _, goY⟩ := go cy
    obtain ⟨us', rx', goX, goZ⟩ := goX xs' rx
    obtain ⟨vs', ry', goY, _⟩ := goY ys' ry
    obtain ⟨Y', hY', py⟩ := goY Y hY
    obtain ⟨one, two⟩ := H.reached v' w x y us vs us' vs' cx' cy' rx' ry' ne kx ky write Y' hY'
    refine ⟨fun X hX => ?_, fun k Z hZ => prefix_clears py (.refl Z) (two k Z (goZ k Z hZ))⟩
    obtain ⟨X', hX', px⟩ := goX X hX
    exact prefix_apart px py (one X' hX')
  · rintro v' w x y xs ys xs' ys' ⟨c, hc, root, res⟩ ⟨d, hd, root', res'⟩ rx ry ne kx ky write
    obtain ⟨us, resU, shapes, vals⟩ := alike v' c x xs hc root res
    obtain ⟨vs, resV, shapes', vals'⟩ := alike w d y ys hd root' res'
    obtain ⟨us', ru, shapesU, valsU⟩ := shapes_reached shapes vals rx
    obtain ⟨vs', rv, shapesV, valsV⟩ := shapes_reached shapes' vals' ry
    rw [cells]
    exact walks_transfer (H.during v' w x y us vs us' vs' ⟨c, hc, root, resU⟩ ⟨d, hd, root', resV⟩ ru rv ne kx ky write)
      shapesU valsU (fun z hz => refs v' c x z hc root hz) shapesV valsV (fun z hz => refs w d y z hd root' hz)
  · intro v' w x y xs ys t p cx cy ne kx ky write last W hW
    obtain ⟨xs', cx', shapes, goX, goZ, _⟩ := go cx
    obtain ⟨zs, cy', shapes', _, goY, _⟩ := go cy
    obtain ⟨ys', rfl, same⟩ := shapes_part shapes'
    have len : ys.length = ys'.length := by
      have := congrArg List.length same
      simpa using this
    have hW' := goY ys.length (.one W) (by rw [List.take_left]; exact hW)
    rw [len, List.take_left] at hW'
    obtain ⟨first, whole⟩ := H.removed v' w x y xs' ys' t p cx' cy' ne kx ky write last W hW'
    exact ⟨fun k Z plain hZ => first k Z (plain_shapes (shapes_take shapes k) plain) (goZ k Z hZ),
      fun X plain hX => whole X (plain_shapes shapes plain) (goX X hX)⟩
  · intro e he cat u hu
    exact H.constant e he cat u (refs _ _ e.root u (row_cover he) rfl hu).1

/-! ## From a caller to its callee -/

omit [DecidableEq T] [TypeSys T] in
theorem cut_extend (l : Loc T) (us : List (StepR T)) (n : Nat) : (l.extend (us.take n)).CutOf (l.extend us) := by
  cases l with
  | path p => exact ⟨rfl, (List.prefix_append_right_inj _).mpr (List.take_prefix n us)⟩
  | cover a t s measured => exact ⟨rfl, rfl, (List.prefix_append_right_inj _).mpr (List.take_prefix n us)⟩

omit [TypeSys T] in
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
selects, where `ok` holds of the parameter, and each cover's steps go on from
it as the steps the call put for them. -/
structure Linked (ok : String → Prop) (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (callee : Boundary T K) (args : List CallArg) (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId)
    (ch : String → CodePath) : Prop where
  cells : o.tc = og.tc
  chosen : ∀ y paths, callee.argument args y = some (.ref paths) → ch y ∈ paths
  passed : ∀ w c x u, (w, c) ∈ comparedCovers callee → c.root = .refParam x → rootSel s a (.refParam x) = some u →
    (∃ paths, callee.argument args x = some (.ref paths)) ∧ (u.RootsIn fun R => s.root? R = S.root? R) ∧
      (ok x → ∃ l u', og.resolve (ch x) = some l ∧ l.heldAt og.tc vg S ga tg = true ∧
        l.targetHeld og.tc vg S ga tg = true ∧ l.select og.tc vg S ga tg = some u' ∧ u.IsPrefix u')
  steps : ∀ w c q x ts l', ComparedAs callee args ch w c q → (w, c) ∈ comparedCovers callee → c.root = .refParam x →
    o.resolve c = some (.path ⟨.refParam x, ts⟩) → og.resolve q = some l' →
    .deref ∉ ts ∧ ∃ l us, og.resolve (ch x) = some l ∧ l' = l.extend us ∧ SameFrom l.endsMany ts us ∧
      SamePositions v vg ts us

section
variable {ok : String → Prop} {og o : OverlapAt T} {vg v : Valuation} {S s : Store} {ga a : ActId} {tg : Nat × String → Option Sel}
  {callee : Boundary T K} {ch : String → CodePath}

/-- What the callee's path at parameter `x` selects lies among what the
caller's location `l` does: whole, a range past the length included, and at
each cut of it. -/
structure Shown (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId) (x : String) (ts : List (StepR T)) (l : Loc T) : Prop where
  known : l.known.hasDeref = false
  target : l.targetHeld og.tc vg S ga tg = true
  whole : ∀ X, ((⟨.refParam x, ts⟩ : RPlace T).Stands o.tc v s a X ∨
      (⟨.refParam x, ts⟩ : RPlace T).StandsBelow o.tc v s a X) →
    ∃ X', (LocStands og.tc vg S ga tg l X' ∨ l.belowLength og.tc vg S ga tg = some X') ∧ X.IsPrefix X'
  parts : ∀ k z, (⟨.refParam x, ts.take k⟩ : RPlace T).Stands o.tc v s a z →
    ∃ c z', c.CutOf l ∧ LocStands og.tc vg S ga tg c z' ∧ z.storage = z'.storage

omit [TypeSys T] in
/-- Read a prefix from the argument before a callee binding is available. -/
theorem argument_along {ts us : List (StepR T)} {u u' : Sel} {l : Loc T} (cells : o.tc = og.tc)
    (roots : u.RootsIn fun R => s.root? R = S.root? R) (nd : .deref ∉ ts) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v vg ts us)
    (held : l.heldAt og.tc vg S ga tg = true) (target : l.targetHeld og.tc vg S ga tg = true)
    (sel : l.select og.tc vg S ga tg = some u') (pre : u.IsPrefix u') (n : Nat) (X : Sel)
    (st : stepsFrom o.tc v s u (ts.take n) = some X) :
    ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
      (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
      (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X' := by
  have nd' : .deref ∉ us := from_deref shapes nd
  have cut : .deref ∉ us.take n := fun m => nd' (List.mem_of_mem_take m)
  -- An argument that ends in a range is a range, and so is the parameter's referent.
  have elems : l.endsMany = true → ∃ b es, u = .elems b es := fun many => by
    obtain ⟨b, es, rfl⟩ := location_many many sel
    cases u with
    | one => cases pre
    | elems b' es' => exact ⟨b', es', rfl⟩
  have st' := steps_alike (from_take shapes n) (positions_take vals n) elems
    (fun m => nd (List.mem_of_mem_take m)) roots st
  rw [cells] at st'
  obtain ⟨X', sX, pX⟩ := steps_prefix pre cut st'
  obtain ⟨held', sel'⟩ := location_extend held sel cut sX
  exact ⟨X', held', (ViewsProof.targetHeld_extend l _).trans target, sel', pX⟩

omit [TypeSys T] in
/-- What a beginning of steps from a parameter's referent selects is selected,
or begun, by the same beginning of steps read alike from the argument's
location. -/
theorem linked_along {x : String} {ts us : List (StepR T)} {u u' : Sel} {l : Loc T} (cells : o.tc = og.tc)
    (roots : u.RootsIn fun R => s.root? R = S.root? R) (nd : .deref ∉ ts) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v vg ts us) (hu : rootSel s a (.refParam x) = some u)
    (held : l.heldAt og.tc vg S ga tg = true) (target : l.targetHeld og.tc vg S ga tg = true)
    (sel : l.select og.tc vg S ga tg = some u') (pre : u.IsPrefix u') (n : Nat) (X : Sel)
    (hX : (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X) :
    ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
      (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
      (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X' := by
  obtain ⟨_, z, hz, st⟩ := steps_of_stands hX
  have same : u = z := Option.some.inj (hu.symm.trans hz)
  subst same
  exact argument_along cells roots nd shapes vals held target sel pre n X st

omit [DecidableEq T] [TypeSys T] in
theorem extend_append (l : Loc T) (as bs : List (StepR T)) : (l.extend as).extend bs = l.extend (as ++ bs) := by
  cases l <;> simp [Loc.extend, RPlace.extend]

omit [TypeSys T] in
theorem shown_along {x : String} {ts us : List (StepR T)} {u u' : Sel} {l : Loc T} (cells : o.tc = og.tc)
    (roots : u.RootsIn fun R => s.root? R = S.root? R) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v vg ts us) (nd : .deref ∉ us) (hu : rootSel s a (.refParam x) = some u)
    (held : l.heldAt og.tc vg S ga tg = true) (target : l.targetHeld og.tc vg S ga tg = true)
    (sel : l.select og.tc vg S ga tg = some u') (pre : u.IsPrefix u')
    (go : ∀ n X, (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X →
      ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
        (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
        (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X') :
    Shown og vg S ga tg o v s a x ts (l.extend us) := by
  refine ⟨extend_known held nd, (ViewsProof.targetHeld_extend l us).trans target, fun X hX => ?_, fun k z hz => ?_⟩
  · rcases hX with hX | ⟨front, t, lo, hi, z, eq, hz, cut⟩
    · obtain ⟨X', held', target', sel', pX⟩ := go ts.length X (by rw [List.take_length]; exact hX)
      rw [from_length shapes, List.take_length] at held' target' sel'
      exact ⟨X', .inl ⟨held', target', sel'⟩, pX⟩
    · have eq : ts = front ++ [.range t lo hi] := eq
      subst eq
      obtain ⟨z', held', target', sel', pz⟩ := go front.length z (by rw [List.take_left]; exact hz)
      obtain ⟨nd', y, hy, steps⟩ := steps_of_stands hz
      obtain rfl : u = y := Option.some.inj (hu.symm.trans hy)
      have elems : l.endsMany = true → ∃ b es, u = .elems b es := fun many => by
        obtain ⟨b, es, rfl⟩ := location_many many sel
        cases u with
        | one => cases pre
        | elems b' es' => exact ⟨b', es', rfl⟩
      obtain ⟨us', t', lo', hi', rfl, len, eLo, eHi, same, rootsz⟩ := below_alike shapes vals elems nd' roots steps
      obtain ⟨X', hX', sub⟩ := rangeBelow_alike same rootsz pz cut
      rw [eLo, eHi, cells] at hX'
      rw [← len, List.take_left] at held' target' sel'
      rw [← extend_append]
      exact ⟨X', .inr (below_of ⟨held', target', sel'⟩ hX'), sub⟩
  · obtain ⟨z', held', target', sel', pz⟩ := go k z hz
    exact ⟨_, z', cut_extend l us k, ⟨held', target', sel'⟩, (prefix_base pz).2⟩

/-- What the callee's path at parameter `x` selects during a whole call lies among
what the caller's location `l` does, and so does each beginning of it. -/
structure ShownDuring (og : OverlapAt T) (vg : Valuation) (S : Store) (ga : ActId) (tg : Nat × String → Option Sel)
    (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId) (x : String) (ts : List (StepR T)) (l : Loc T) : Prop where
  walks : ∀ m X, (⟨.refParam x, ts⟩ : RPlace T).WalksTo o.tc v s a m X →
    ∃ X', l.WalksTo og.tc vg S ga tg m X' ∧ X.IsPrefix X'
  starts : ∀ k Z, k < ts.length → (⟨.refParam x, ts.take k⟩ : RPlace T).WalksTo o.tc v s a true Z →
    ∃ (c : Loc T) (tail : List (StepR T)) (Z' : Sel), tail ≠ [] ∧ l = c.extend tail ∧
      c.WalksTo og.tc vg S ga tg true Z' ∧ Z.storage = Z'.storage

omit [TypeSys T] in
theorem during_along {x : String} {ts us : List (StepR T)} {u u' : Sel} {l : Loc T} (cells : o.tc = og.tc)
    (roots : u.RootsIn fun R => s.root? R = S.root? R) (nd : .deref ∉ ts) (shapes : SameFrom l.endsMany ts us)
    (vals : SamePositions v vg ts us) (hu : rootSel s a (.refParam x) = some u)
    (held : l.heldAt og.tc vg S ga tg = true) (target : l.targetHeld og.tc vg S ga tg = true)
    (sel : l.select og.tc vg S ga tg = some u') (pre : u.IsPrefix u') (plain : PlainSteps l.allSteps) :
    ShownDuring og vg S ga tg o v s a x ts (l.extend us) := by
  refine ⟨fun m X ⟨_, z, hz, walk⟩ => ?_, fun k Z short ⟨_, z, hz, walk⟩ => ?_⟩
  · obtain rfl : u = z := Option.some.inj (hu.symm.trans hz)
    rw [cells] at walk
    exact argument_walk plain roots nd shapes vals held target sel pre walk
  · obtain rfl : u = z := Option.some.inj (hu.symm.trans hz)
    rw [cells] at walk
    obtain ⟨Z', walk', pre'⟩ := argument_walk (ts := ts.take k) plain roots (fun m => nd (List.mem_of_mem_take m))
      (from_take shapes k) (positions_take vals k) held target sel pre walk
    refine ⟨_, us.drop k, Z', fun none_ => ?_, ?_, walk', (prefix_base pre').2⟩
    · have len := from_length shapes
      have := List.drop_eq_nil_iff.mp none_
      omega
    · rw [extend_append, List.take_append_drop]

omit [TypeSys T] in
/-- Where the caller's two locations are apart during the call, so are the callee's
two paths. -/
theorem shown_apart {x y : String} {ts us : List (StepR T)} {l r : Loc T}
    (W : Loc.WalksApart og.tc vg S ga tg l r) (A : ShownDuring og vg S ga tg o v s a x ts l)
    (B : ShownDuring og vg S ga tg o v s a y us r) :
    WalksApart o.tc v s a ⟨.refParam x, ts⟩ ⟨.refParam y, us⟩ := by
  intro m Y hY
  obtain ⟨Y', hy, py⟩ := B.walks m Y hY
  obtain ⟨one, two⟩ := W m Y' hy
  refine ⟨fun m' X hX => ?_, fun k Z short hZ => ?_⟩
  · obtain ⟨X', hx, px⟩ := A.walks m' X hX
    exact prefix_apart px py (one m' X' hx)
  · obtain ⟨c, tail, Z', some_, eq, hz, same⟩ := A.starts k Z short hZ
    unfold Sel.clears
    rw [same]
    exact prefix_clears py (Sel.IsPrefix.refl Z') (two c tail Z' some_ eq hz)

/-- The path compared for a cover goes on from the argument's location by steps
read alike, and what a beginning of the cover's path selects is selected, or
begun, by the same beginning of it, each read as a call reaches it too. -/
theorem Linked.goes {args : List CallArg} (L : Linked ok og vg S ga tg callee args o v s a ch) {w : Bool}
    {c q : CodePath} {x : String} {ts : List (StepR T)} {u u' : Sel} {l l' : Loc T}
    (as_ : ComparedAs callee args ch w c q) (mem : (w, c) ∈ comparedCovers callee) (root : c.root = .refParam x)
    (res : o.resolve c = some (.path ⟨.refParam x, ts⟩)) (hu : rootSel s a (.refParam x) = some u)
    (hl : og.resolve (ch x) = some l) (held : l.heldAt og.tc vg S ga tg = true)
    (target : l.targetHeld og.tc vg S ga tg = true) (sel : l.select og.tc vg S ga tg = some u') (pre : u.IsPrefix u')
    (hl' : og.resolve q = some l') :
    ∃ us, l' = l.extend us ∧ SameFrom l.endsMany ts us ∧ .deref ∉ us ∧
      (∀ n X, (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X →
        ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
          (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
          (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X') ∧
      ∀ ts', StepsReached ts ts' → ∃ us', StepsReached us us' ∧
        Shown og vg S ga tg o v s a x ts' (l.extend us') ∧
        (PlainSteps l.allSteps → ShownDuring og vg S ga tg o v s a x ts' (l.extend us')) := by
  obtain ⟨_, roots, _⟩ := L.passed w c x u mem root hu
  obtain ⟨nd, l₀, us, hl₀, rfl, shapes, vals⟩ := L.steps w c q x ts l' as_ mem root res hl'
  have same : l = l₀ := Option.some.inj (hl.symm.trans hl₀)
  subst same
  refine ⟨us, rfl, shapes, from_deref shapes nd, linked_along L.cells roots nd shapes vals hu held target sel pre,
    fun ts' reached => ?_⟩
  obtain ⟨us', reached', shapes', vals'⟩ := from_reached shapes vals reached
  exact ⟨us', reached', shown_along L.cells roots shapes' vals' (from_deref shapes' (reached_deref reached nd))
    hu held target sel pre (linked_along L.cells roots (reached_deref reached nd) shapes' vals' hu held target sel pre),
    during_along L.cells roots (reached_deref reached nd) shapes' vals' hu held target sel pre⟩

/-- The effect of the call compared for a cover whose parameter has a
referent: where the path compared resolves, it goes on from the argument's
location by steps read alike, and what a beginning of the cover's path selects
is selected, or begun, by the same beginning of it, each read as a call reaches
it too. -/
theorem Linked.lands {args : List CallArg} (L : Linked ok og vg S ga tg callee args o v s a ch) {w : Bool}
    {x : String} (kx : ok x) {ts : List (StepR T)} {u : Sel} (hc : o.CoverAt callee w x ts) (hu : rootSel s a (.refParam x) = some u) :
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
        (∀ n X, (⟨.refParam x, ts.take n⟩ : RPlace T).Stands o.tc v s a X →
          ∃ X', (l.extend (us.take n)).heldAt og.tc vg S ga tg = true ∧
            (l.extend (us.take n)).targetHeld og.tc vg S ga tg = true ∧
            (l.extend (us.take n)).select og.tc vg S ga tg = some X' ∧ X.IsPrefix X') ∧
        ∀ ts', StepsReached ts ts' → ∃ us', StepsReached us us' ∧
          Shown og vg S ga tg o v s a x ts' (l.extend us') ∧
          (PlainSteps l.allSteps → ShownDuring og vg S ga tg o v s a x ts' (l.extend us')) := by
  obtain ⟨c, mem, root, res⟩ := hc
  obtain ⟨⟨paths, arg⟩, _, selects⟩ := L.passed w c x u mem root hu
  obtain ⟨l, u', hl, held, target, sel, pre⟩ := selects kx
  obtain ⟨q, as_⟩ := (cover_compared mem).2 args ch
  obtain ⟨e, path, write, found, in_⟩ := compared_effect as_ root arg L.chosen
  have start : q.root = (ch x).root := by
    cases as_ with
    | row e _ => exact congrArg (fun y => (ch y).root) (SRoot.refParam.inj root)
    | read rd own _ _ _ => exact congrArg (fun y => (ch y).root) (SRoot.refParam.inj root)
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
  exact L.goes as_ mem root res hu hl held target sel pre hl'

/-- The effect of the call compared for a cover whose parameter has a
referent, the cover's path read as a call reaches it or not. -/
theorem Linked.effect {args : List CallArg} (L : Linked ok og vg S ga tg callee args o v s a ch)
    (plain : ∀ x paths l, callee.argument args x = some (.ref paths) → og.resolve (ch x) = some l →
      PlainSteps l.allSteps) {w : Bool}
    {x : String} (kx : ok x) {ts ts' : List (StepR T)} {u : Sel} (hc : o.CoverAt callee w x ts)
    (reached : StepsReached ts ts') (hu : rootSel s a (.refParam x) = some u) :
    ∃ e : CallEffect, e.access.write = w ∧ callee.params.findIdx? (·.name == x) = some e.arg ∧
      (e ∈ callAccesses callee args ∨ (e.access.write = false ∧ e ∈ footprint callee args)) ∧
      e.access.path.root = (ch x).root ∧ (∃ paths, callee.argument args x = some (.ref paths)) ∧
      ∀ l', og.resolve e.access.path = some l' → ∃ m, LocReached l' m ∧
        Shown og vg S ga tg o v s a x ts' m ∧ ShownDuring og vg S ga tg o v s a x ts' m := by
  obtain ⟨e, l, _, write, found, in_, start, ⟨paths, arg⟩, _, hl, _, _, _, _, go⟩ := L.lands kx hc hu
  refine ⟨e, write, found, in_, start, ⟨paths, arg⟩, fun l' hl' => ?_⟩
  obtain ⟨us, rfl, _, _, _, go⟩ := go l' hl'
  obtain ⟨us', reached', shown, during⟩ := go ts' reached
  exact ⟨_, extend_reached l reached', shown, during (plain x paths l arg hl)⟩

omit [DecidableEq T] [TypeSys T] in
theorem extend_steps (l : Loc T) (as : List (StepR T)) : (l.extend as).allSteps = l.allSteps ++ as := by
  cases l <;> simp [Loc.extend, RPlace.extend, Loc.allSteps]

omit [DecidableEq T] [TypeSys T] in
theorem extend_root (l : Loc T) (us : List (StepR T)) : (l.extend us).known.root = l.known.root := by
  cases l <;> rfl

omit [DecidableEq T] [TypeSys T] in
theorem extend_inj {l : Loc T} {us vs : List (StepR T)} (h : l.extend us = l.extend vs) : us = vs := by
  have h := congrArg Loc.allSteps h
  rw [extend_steps, extend_steps] at h
  exact List.append_cancel_left h

omit [DecidableEq T] [TypeSys T] in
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

omit [DecidableEq T] [TypeSys T] in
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
apart in the store in question, those at parameters `ok` holds of, among them
each the callee's row names. Each pair the call compared there is separated on
grounds that are true (`Grounded`). -/
theorem Linked.coversApart {self : Boundary T K} {E : Store} {site : CallSite}
    (L : Linked ok og vg S ga tg callee site.args o v s a ch)
    (grounds : ∀ {x y : String} {e e' : CallEffect} {l r : Loc T}, ok x → ok y →
      (∃ paths, callee.argument site.args x = some (.ref paths)) →
      (∃ paths, callee.argument site.args y = some (.ref paths)) →
      (e.access.path.root = (ch x).root ∧ e'.access.path.root = (ch y).root) →
      (e, e') ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) →
      (e.access.write || e'.access.write) = true → og.resolve e.access.path = some l →
      og.resolve e'.access.path = some r → judgeLoc og.tc (og.withRow self).pr l r = .disjoint →
      Grounded og vg E S ga l r)
    (named : ∀ e ∈ callee.row, ok e.root)
    (plain : ∀ x paths l, callee.argument site.args x = some (.ref paths) → og.resolve (ch x) = some l →
      PlainSteps l.allSteps)
    (accepted : eff5Check (og.withRow self) callee site = none)
    (rooted : ∀ a l, og.resolve a = some l → l.known.root = a.root)
    (constant : ∀ e ∈ callee.row, e.cat = .writes → ∀ paths,
      callee.argument site.args e.root = some (.ref paths) → ∀ z, rootSel S ga (ch e.root).root = some z →
        z.RootsIn fun R => ∀ k, R ≠ .constant k) : CoversApart ok callee o v s a := by
  have pair : ∀ {w w' : Bool} {x y : String} {xs ys xs' ys' : List (StepR T)}, o.CoverAt callee w x xs →
      o.CoverAt callee w' y ys → StepsReached xs xs' → StepsReached ys ys' → x ≠ y → ok x → ok y →
      (w || w') = true → ∀ {u u'}, rootSel s a (.refParam x) = some u → rootSel s a (.refParam y) = some u' →
      ∃ l r, (∃ ans, RowFacts og.tc ans vg E S ga ∧ RowsClear og.tc ans vg S ga ∧ RowSays og.tc ans vg S ga ∧
          RowWalks og.tc ans vg S ga ∧
          (judgeLoc og.tc ans l r = .disjoint ∨ judgeLoc og.tc ans r l = .disjoint)) ∧
        (Shown og vg S ga tg o v s a x xs' l ∧ ShownDuring og vg S ga tg o v s a x xs' l) ∧
          Shown og vg S ga tg o v s a y ys' r ∧ ShownDuring og vg S ga tg o v s a y ys' r := by
    intro w w' x y xs ys xs' ys' cx cy rx ry ne kx ky write u u' hu hu'
    obtain ⟨e, we, fe, ie, start, arg, re⟩ := L.effect plain kx cx rx hu
    obtain ⟨e', we', fe', ie', start', arg', re'⟩ := L.effect plain ky cy ry hu'
    have args : e.arg ≠ e'.arg := fun eq => ne (index_name fe (eq ▸ fe'))
    have write' : (e.access.write || e'.access.write) = true := by
      rw [we, we']
      exact write
    rcases compared_disjoint accepted ie ie' args write' with ⟨mem, d⟩ | ⟨mem, d⟩
    · obtain ⟨l, r, hl, hr, judged⟩ := disjoint_locations d
      obtain ⟨l', hl', re⟩ := re l hl
      obtain ⟨r', hr', re'⟩ := re' r hr
      exact ⟨l', r', (grounds kx ky arg arg' ⟨start, start'⟩ mem write' hl hr judged).widen hl' hr', re, re'⟩
    · obtain ⟨r, l, hr, hl, judged⟩ := disjoint_locations d
      obtain ⟨l', hl', re⟩ := re l hl
      obtain ⟨r', hr', re'⟩ := re' r hr
      exact ⟨l', r', (grounds ky kx arg' arg ⟨start', start⟩ mem (by rw [Bool.or_comm]; exact write') hr hl
        judged).swap.widen hl' hr', re, re'⟩
  have root : ∀ {x : String} {ts : List (StepR T)} {X : Sel},
      (⟨.refParam x, ts⟩ : RPlace T).Present o.tc v s a X → ∃ u, rootSel s a (.refParam x) = some u := by
    intro x ts X h
    rcases h with h | ⟨_, _, _, _, _, _, h, _⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands h
      exact ⟨u, hu⟩
    · obtain ⟨_, u, hu, _⟩ := steps_of_stands h
      exact ⟨u, hu⟩
  refine ⟨fun w w' x y xs ys xs' ys' cx cy rx ry ne kx ky write Y hY => ⟨fun X hX => ?_, fun k Z hZ => ?_⟩,
    fun w w' x y xs ys xs' ys' cx cy rx ry ne kx ky write => walks_rooted fun _ _ hu hv => ?_, ?_, ?_⟩
  · obtain ⟨_, hu⟩ := root hX
    obtain ⟨_, hv⟩ := root hY
    obtain ⟨l, r, ⟨_, facts, _, says, _, judged⟩, ⟨left, _⟩, right, _⟩ := pair cx cy rx ry ne kx ky write hu hv
    obtain ⟨X', hx, px⟩ := left.whole X hX
    obtain ⟨Y', hy, py⟩ := right.whole Y hY
    refine prefix_apart px py ?_
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · rcases judged with h | h
        · exact ViewsProof.locationsApart facts h hx.held hy.held hx.target hy.target hx.select hy.select
        · exact (ViewsProof.locationsApart facts h hy.held hx.held hy.target hx.target hy.select hx.select).swap
      · exact ((below_selection facts.cells facts.held facts.answers says judged.symm hy).1 X' (.inl hx)).swap
    · exact (below_selection facts.cells facts.held facts.answers says judged hx).1 Y' hy
  · obtain ⟨_, _, hu, _⟩ := steps_of_stands hZ
    obtain ⟨_, hv⟩ := root hY
    obtain ⟨l, r, ⟨_, facts, rows, says, _, judged⟩, ⟨left, _⟩, right, _⟩ := pair cx cy rx ry ne kx ky write hu hv
    obtain ⟨c, Z', cut, hz, same⟩ := left.parts k Z hZ
    obtain ⟨Y', hy, py⟩ := right.whole Y hY
    unfold Sel.clears
    rw [same]
    refine prefix_clears py (Sel.IsPrefix.refl Z') ?_
    rcases hy with hy | hy
    · exact ViewsProof.cutClears facts rows judged cut left.known left.target hz.held hz.target hy.held hy.target
        hz.select hy.select
    · exact (below_selection facts.cells facts.held facts.answers says judged.symm hy).2 c Z' cut left.known left.target hz
  · obtain ⟨l, r, ⟨_, facts, _, _, walks, judged⟩, ⟨_, left⟩, _, right⟩ := pair cx cy rx ry ne kx ky write hu hv
    exact shown_apart (locations_walk facts.cells facts.held facts.answers walks judged) left right
  · intro w w' x y xs ys t p cx cy ne kx ky write last W hW
    obtain ⟨_, uy, huy, _⟩ := steps_of_stands hW
    obtain ⟨e', r, _, we', fe', ie', start', arg', _, _, _, _, _, _, goY⟩ := L.lands ky cy huy
    have short : (⟨.refParam y, (ys ++ [StepR.part t p]).take ys.length⟩ : RPlace T).Stands o.tc v s a (.one W) := by
      rw [List.take_left]
      exact hW
    -- A beginning of the first path, and the two locations the call compared.
    have go : ∀ k Z, PlainSteps (xs.take k) → (⟨.refParam x, xs.take k⟩ : RPlace T).Stands o.tc v s a Z →
        ∃ (l : Loc T) (us ys' : List (StepR T)) (Z' : Sel), xs.length = us.length ∧
          PlainSteps (l.extend (us.take k)).allSteps ∧ (l.extend us).known.hasDeref = false ∧
          Grounded og vg E S ga (l.extend us) ((r.extend ys').extend [.part t p]) ∧
          (l.extend (us.take k)).heldAt og.tc vg S ga tg = true ∧
          (l.extend (us.take k)).targetHeld og.tc vg S ga tg = true ∧
          (l.extend (us.take k)).select og.tc vg S ga tg = some Z' ∧ Z.IsPrefix Z' ∧
          (r.extend ys').heldAt og.tc vg S ga tg = true ∧ (r.extend ys').targetHeld og.tc vg S ga tg = true ∧
          (r.extend ys').select og.tc vg S ga tg = some (.one W) := by
      intro k Z plainZ hZ
      obtain ⟨_, ux, hux, _⟩ := steps_of_stands hZ
      obtain ⟨e, l, _, we, fe, ie, start, ⟨paths, arg⟩, _, hl, held, _, _, _, goX⟩ := L.lands kx cx hux
      have args : e.arg ≠ e'.arg := fun eq => ne (index_name fe (eq ▸ fe'))
      obtain ⟨l', r', hl', hr', judged⟩ : ∃ l' r', og.resolve e.access.path = some l' ∧
          og.resolve e'.access.path = some r' ∧ Grounded og vg E S ga l' r' := by
        have write' : (e.access.write || e'.access.write) = true := by
          rw [we, we']
          exact write
        rcases compared_disjoint accepted ie ie' args write' with ⟨mem, d⟩ | ⟨mem, d⟩
        · obtain ⟨l', r', hl', hr', judged⟩ := disjoint_locations d
          exact ⟨l', r', hl', hr', grounds kx ky ⟨paths, arg⟩ arg' ⟨start, start'⟩ mem write' hl' hr' judged⟩
        · obtain ⟨r', l', hr', hl', judged⟩ := disjoint_locations d
          exact ⟨l', r', hl', hr', (grounds ky kx arg' ⟨paths, arg⟩ ⟨start', start⟩ mem
            (by rw [Bool.or_comm]; exact write') hr' hl' judged).swap⟩
      obtain ⟨us, rfl, shapes, nd, goX, _⟩ := goX l' hl'
      obtain ⟨vs, rfl, shapes', _, goY, _⟩ := goY r' hr'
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
    · obtain ⟨l, us, ys', Z', _, plain', known, ⟨_, facts, rows, gone, _, _, judged⟩, heldZ, targetZ, selZ, pZ, heldW, targetW, selW⟩ :=
        go k Z plainZ hZ
      have split : (l.extend (us.take k)).extend (us.drop k) = l.extend us := by
        rw [extend_append, List.take_append_drop]
      rw [← split] at judged known
      exact outside_prefix pZ (removed_outside facts rows gone last judged plain' known heldZ targetZ heldW targetW
        selZ selW)
    · obtain ⟨l, us, ys', Z', len, plain', _, ⟨_, facts, _, gone, _, _, judged⟩, heldZ, targetZ, selZ, pZ, heldW, targetW, selW⟩ :=
        go xs.length X (by rw [List.take_length]; exact plainX) (by rw [List.take_length]; exact hX)
      rw [len, List.take_length] at plain' heldZ targetZ selZ
      exact prefix_apart pZ (Sel.IsPrefix.refl _)
        (removed_apart facts gone last judged plain' heldZ targetZ heldW targetW selZ selW)
  · intro e he cat u hu
    obtain ⟨⟨paths, arg⟩, _, selects⟩ := L.passed _ _ e.root u (row_cover he) rfl hu
    obtain ⟨l, u', hl, held, target, sel, pre⟩ := selects (named e he)
    obtain ⟨z, sz, enc⟩ := cut_stands (ViewsProof.cut_of_held held target sel 0)
    have hz : rootSel S ga l.known.root = some z := sz.2
    rw [rooted _ _ hl] at hz
    have roots := roots_under enc (constant e he cat paths arg z hz)
    exact ⟨fun p hp => roots.1 p (pre.places_subset hp), fun b hb => roots.2 b (by rw [← pre.base_eq]; exact hb)⟩

/-! ## The call that starts an execution -/

/-- The entry's activation is linked to the call that started it, in every
store in which the paths of that call still select what it passed. -/
theorem entry_linked {ok : String → Prop} {e : EntryCall T} {start now : Store} (made : e.Made callee o v start a)
    (kept : e.Selects ok callee start a now) :
    Linked ok e.state e.val (start.recall now e.act) e.act (fun _ => none) callee e.site.args o v
      (start.recall now a) a e.passed := by
  refine ⟨made.cells, made.chosen, ?_, made.steps⟩
  intro w cv x u mem root hu
  rw [rootSel_recall] at hu
  obtain ⟨arg, roots, rest⟩ := kept.2 w cv x u mem root hu
  exact ⟨arg, ⟨fun p hp => (recall_other (roots.1 p hp).1).trans (recall_other (roots.1 p hp).2).symm,
    fun b hb => (recall_other (roots.2 b hb).1).trans (recall_other (roots.2 b hb).2).symm⟩, rest⟩

/-- The covers of the entry are apart in every store in which the paths of the
call that started it still select what it passed. The entry's caller has no
reference parameter and opens no state, so no row of its own. -/
theorem entry_apart {ok : String → Prop} {e : EntryCall T} {start now : Store} (made : e.Made callee o v start a)
    (lawful : LawfulCells o.tc) (kept : e.Selects ok callee start a now) (named : ∀ e ∈ callee.row, ok e.root) :
    CoversApart ok callee o v (start.recall now a) a := by
  have none_ : ∀ {w c}, (w, c) ∉ comparedCovers (Boundary.outside : Boundary T K) := fun h =>
    absurd (show _ ∈ ([] : List (Bool × CodePath)) from h) List.not_mem_nil
  have caller : CoversApart (fun _ => True) (Boundary.outside : Boundary T K) e.state e.val (start.recall now e.act)
      e.act := by
    refine ⟨?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
    · rintro _ _ _ _ _ _ _ _ ⟨_, h, _⟩
      exact (none_ h).elim
    · rintro _ _ _ _ _ _ _ _ ⟨_, h, _⟩
      exact (none_ h).elim
    · rintro _ _ _ _ _ _ _ _ ⟨_, h, _⟩
      exact (none_ h).elim
  refine (entry_linked made kept).coversApart (E := start) (fun _ _ _ _ _ _ _ _ _ sep => ?_) named
    (fun x _ l _ res => made.plain x l res) made.judged made.rooted ?_
  · refine grounded caller (fun _ _ _ _ h _ _ => (none_ h).elim) (fun _ _ _ _ h _ _ _ =>
      absurd (show false = true from h) Bool.false_ne_true)
      (fun _ _ _ _ _ _ one _ _ _ _ => by rw [made.unopened] at one; cases one)
      (by rw [← made.cells]; exact lawful) kept.1 ?_ fun _ _ _ _ => ⟨trivial, trivial⟩
    exact ⟨(e.state.withRow (Boundary.outside : Boundary T K)).pr, fun q yes => ⟨yes, fun no => made.answers q (own_answer no yes)⟩, sep⟩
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

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem boundary_of {callee : String} {f : Fn T K} (h : prog.fn? callee = some f) :
    boundaryOf prog callee = some f.boundary := by
  unfold boundaryOf
  rw [h]
  rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The accesses a call shows are among those its node contributes. -/
theorem call_contributes {gb : BodyView T} {k : Nat} {site : CallSite} {callee : Boundary T K} {e : CallEffect}
    (node : (gb.node k).callSite? = some site) (found : boundaryOf prog site.callee = some callee)
    (mem : e ∈ callAccesses callee site.args) : e.access ∈ nodeContributes prog gb k := by
  unfold nodeContributes
  refine List.mem_append_right _ ?_
  cases e' : gb.node k with
  | call site' _ =>
    rw [e'] at node
    cases node
    simp only [found]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩
  | tail site' _ =>
    rw [e'] at node
    cases node
    simp only [found]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩
  | _ =>
    rw [e'] at node
    cases node

omit [DecidableEq T] [TypeSys T] in
theorem call_bound {gb : BodyView T} {k : Nat} {site : CallSite} (node : (gb.node k).callSite? = some site) :
    k < gb.nodes.length := by
  refine Nat.lt_of_not_le fun over => ?_
  unfold BodyView.node at node
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none over] at node
  cases node

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An access of a node under a reference parameter lies under an entry of the
function's row at that parameter, a write under a write entry: the row states
what the body exhibits, up to where its path is static [EFF-2]. -/
theorem stated_by_row {self : Boundary T K} {b : BodyView T} {i : Nat} {x : PathAccess} {y : String}
    (exact_ : eff2Check prog self b = none) (lt : i < b.nodes.length) (mem : x ∈ nodeContributes prog b i)
    (root : x.path.root = .refParam y) :
    ∃ e ∈ self.row, e.root = y ∧ e.steps <+: staticPrefix self.valueParams (b.rowSteps i x) ∧
      (x.write = true → e.cat = .writes) := by
  obtain ⟨A, hA⟩ : ∃ A : PathAccess, A = { x with
      path := { root := .refParam y, steps := staticPrefix self.valueParams (b.rowSteps i x) } } := ⟨_, rfl⟩
  have shown : A ∈ exhibited prog self b := by
    unfold exhibited
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr lt, List.mem_filterMap.mpr ⟨x, mem, ?_⟩⟩
    rw [hA]
    simp only [project, BodyView.rowAccess, root]
  have row : ∃ e ∈ self.row, e.states A = true := by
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
      | true => exact List.any_eq_true.mp any
  obtain ⟨e, he, says⟩ := row
  unfold Entry.states at says
  obtain ⟨says, kind⟩ := Bool.and_eq_true_iff.mp says
  obtain ⟨name, steps⟩ := Bool.and_eq_true_iff.mp says
  subst hA
  refine ⟨e, he, (SRoot.refParam.inj (eq_of_beq name)).symm, List.isPrefixOf_iff_prefix.mp steps, fun write => ?_⟩
  simpa [write] using kind

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- What a caller's row names, from what its callee's does: where the callee's
row names parameter `x` and the call passes for it a path from the caller's
own parameter `y`, the caller's row names `y`. The call shows an access there,
which the caller's body exhibits [EFF-2, EFF-5]. -/
theorem caller_names {self callee : Boundary T K} {b : BodyView T} {k : Nat} {site : CallSite} {x y : String}
    {paths : List CodePath} {a : CodePath} (resolved : boundaryOf prog site.callee = some callee)
    (exact_ : eff2Check prog self b = none) (node : (b.node k).callSite? = some site)
    (arg : callee.argument site.args x = some (.ref paths)) (mem : a ∈ paths) (root : a.root = .refParam y)
    (named : callee.RowNames x) : self.RowNames y := by
  obtain ⟨e, he, rfl⟩ := named
  obtain ⟨_, shown, is⟩ := row_access he arg mem
  obtain ⟨e', he', name, _⟩ := stated_by_row exact_ (call_bound node) (call_contributes node resolved shown)
    (by rw [is]; exact root)
  exact ⟨e', he', name⟩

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
    obtain ⟨e', he', name, _, wrote⟩ :=
      stated_by_row exact_ (call_bound node) (call_contributes node resolved access) xroot
    subst name
    exact constant e' he' (wrote wr) z hz

variable {states : String → Nat → OverlapAt T}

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
