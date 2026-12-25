import Whitefoot.TypeProof.Cycles
import Whitefoot.TypeProof.CycleRoutes
import Whitefoot.TypeProof.ReadCongruence

/-! # TYPE-2 condition 4, part 16.3: the layout search

`LayoutSearchExact` for every inventory, including raw records. The
proof follows `walk` through `Explores`, an inductive relation with one
rule for each of its steps and the number of steps as an index, so the
proofs need no measure and the dependent pending argument is erased.

* Soundness: every pending frame carries a retained trace from the start,
  with distinct expanded owners. A hit replays it, and an exact return is
  a path of `layoutCycles` of its own length.
* Exact completeness: a run that ends without a hit expanded every
  expandable instance its retained steps reach, and each frame it pushed
  was inspected, so no retained step returns to the start.
* Cycles below the start: after the subtree of a frame, the instances
  outside its ancestors are closed under retained steps and lie on no
  retained cycle. A step into an ancestor is a hit, because the hit test
  precedes the visited test.
* A missed cycle has a first excluded step, whose owner was expanded;
  the obstruction it recorded makes the search end blocked.
* Agreement: two inventories with the same ordered edges at every
  reachable instance take the same steps.

A child that is not nominal has no successors, so it is never on a
cycle; the proofs set it aside. -/

namespace Kernel.L3.LayoutSearch.CycleSearch

variable {inv : Inventory} {q : Query} {start : Ty}

/-! ## Lists -/

theorem zipIdx_mem {α : Type} : ∀ {l : List α} {n i : Nat} {a : α},
    (a, i) ∈ l.zipIdx n → n ≤ i ∧ l[i - n]? = some a
  | [], _, _, _, h => by simp at h
  | _ :: _, n, i, a, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; simp
    · obtain ⟨le, he⟩ := zipIdx_mem h
      rw [show i - n = i - (n + 1) + 1 by omega, List.getElem?_cons_succ]
      exact ⟨by omega, he⟩

theorem mem_zipIdx {α : Type} :
    ∀ (l : List α) (n i : Nat) (a : α), l[i]? = some a → (a, n + i) ∈ l.zipIdx n
  | [], _, _, _, h => by simp at h
  | x :: l, n, 0, a, h => by
    have hx : x = a := by simpa using h
    subst hx
    show (x, n + 0) ∈ (x, n) :: l.zipIdx (n + 1)
    simp
  | _ :: l, n, i + 1, a, h => by
    have hl : l[i]? = some a := by simpa using h
    have hm := mem_zipIdx l (n + 1) i a hl
    rw [List.zipIdx_cons, show n + (i + 1) = n + 1 + i by omega]
    exact List.mem_cons_of_mem _ hm

theorem zipIdx_get {α : Type} {l : List α} {i : Nat} {a : α} (h : (a, i) ∈ l.zipIdx) :
    l[i]? = some a := by
  simpa using (zipIdx_mem h).2

theorem get_zipIdx {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (a, i) ∈ l.zipIdx := by
  have hm := mem_zipIdx l 0 i a h
  rwa [Nat.zero_add] at hm

theorem zipIdx_map {α β γ : Type} (g : α → β) (F : α × Nat → γ) (G : β × Nat → γ) :
    ∀ (l : List α) (n : Nat), (∀ a i, l[i]? = some a → F (a, n + i) = G (g a, n + i)) →
      (l.zipIdx n).map F = ((l.map g).zipIdx n).map G
  | [], _, _ => rfl
  | a :: l, n, h => by
    simp only [List.map_cons, List.zipIdx_cons]
    have head : F (a, n) = G (g a, n) := by simpa using h a 0 (by simp)
    rw [head, zipIdx_map g F G l (n + 1) (fun b i hb => by
      have e := h b (i + 1) (by simpa using hb)
      rwa [show n + (i + 1) = n + 1 + i by omega] at e)]

theorem split_last {α : Type} : ∀ {l : List α}, l ≠ [] → ∃ pre a, l = pre ++ [a]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: l, _ => by
    obtain ⟨pre, c, e⟩ := split_last (l := b :: l) (List.cons_ne_nil _ _)
    exact ⟨a :: pre, c, by simp [e]⟩

theorem nodup_rev {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (List.Pairwise.imp (fun ne e => ne e.symm) h)

theorem map_rev {α β : Type} (f : α → β) (l : List α) : l.reverse.map f = (l.map f).reverse := by
  induction l <;> simp_all

theorem findIdx_lt {α : Type} {p : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l → p a = true → l.findIdx p < l.length
  | [], _, h, _ => by cases h
  | x :: xs, a, h, pa => by
    rw [List.findIdx_cons, List.length_cons]
    cases hx : p x
    · have rest : xs.findIdx p < xs.length := by
        rcases List.mem_cons.mp h with rfl | h
        · rw [hx] at pa
          cases pa
        · exact findIdx_lt h pa
      show xs.findIdx p + 1 < xs.length + 1
      omega
    · show 0 < xs.length + 1
      omega

theorem findIdx_take {α : Type} {p : α → Bool} :
    ∀ (l : List α) (n : Nat), l.findIdx p = n → n < l.length →
      ∃ pre a, l.take (n + 1) = pre ++ [a] ∧ p a = true
  | [], _, _, h => by simp at h
  | x :: xs, n, e, h => by
    rw [List.findIdx_cons] at e
    cases hx : p x
    · rw [hx] at e
      have e' : xs.findIdx p + 1 = n := e
      subst e'
      obtain ⟨pre, a, cut, pa⟩ :=
        findIdx_take xs (xs.findIdx p) rfl (Nat.lt_of_succ_lt_succ h)
      exact ⟨x :: pre, a, by rw [List.take_succ_cons, cut, List.cons_append], pa⟩
    · rw [hx] at e
      have e' : 0 = n := e
      subst e'
      exact ⟨[], x, rfl, hx⟩

/-! ## Types, steps and edges -/

theorem equality (t u : Ty) : (t == u) = true ↔ t = u :=
  ⟨Capabilities.eq_ty t u, fun h => by subst h; exact RootCycles.ty_beq_refl t⟩

theorem steps_nil {t : Ty} (h : expandable t = false) : layoutStepTys inv t = [] := by
  rcases RootCycles.layout_cases inv t with e | e
  · rw [e]
    cases t with
    | named => simp [expandable] at h
    | _ => rfl
  · exact e

theorem fieldSteps_nil {t : Ty} (h : expandable t = false) : layoutFieldSteps inv t = [] := by
  have m := RootCycles.fieldSteps_fst inv t
  rw [steps_nil h] at m
  simpa using m

theorem expandable_of_step {t : Ty} {i : Nat} {p : Ty × Option String}
    (h : (layoutFieldSteps inv t)[i]? = some p) : expandable t = true := by
  cases e : expandable t
  · rw [fieldSteps_nil e] at h
    simp at h
  · rfl

theorem edges_nil {t : Ty} (h : expandable t = false) : edges inv t = [] := by
  cases t with
  | named => simp [expandable] at h
  | _ => rfl

theorem step_mem {t u : Ty} {i : Nat} {name : Option String}
    (get : (layoutFieldSteps inv t)[i]? = some (u, name)) : u ∈ layoutStepTys inv t := by
  rw [← RootCycles.fieldSteps_fst]
  exact List.mem_map.mpr ⟨(u, name), List.mem_of_getElem? get, rfl⟩

theorem index_of_step {t u : Ty} (h : u ∈ layoutStepTys inv t) :
    ∃ (i : Nat) (name : Option String), (layoutFieldSteps inv t)[i]? = some (u, name) := by
  rw [← RootCycles.fieldSteps_fst] at h
  obtain ⟨⟨u', name⟩, hm, e⟩ := List.mem_map.mp h
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp hm
  have e' : u' = u := e
  subst e'
  exact ⟨i, name, get⟩

theorem decision_fields {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {d : Decl} {f : Field}
    {i : Nat}
    (cell : (rowOf inv (.named id ts cs fs)).layout = .fieldsInSequence ∨
      (rowOf inv (.named id ts cs fs)).layout = .tagThenPayloads)
    (hd : inv.find? id = some d) (hf : d.allFields[i]? = some f) :
    decision inv (.named id ts cs fs) i = (fieldBlock inv id f).map fun why => ⟨.named id ts cs fs, i, why⟩ := by
  rcases cell with hL | hL <;> cases hb : fieldBlock inv id f <;> simp [decision, hL, hd, hf, hb]

theorem decision_off {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {j : Nat}
    (cell : ¬ ((rowOf inv (.named id ts cs fs)).layout = .fieldsInSequence ∨
      (rowOf inv (.named id ts cs fs)).layout = .tagThenPayloads)) :
    decision inv (.named id ts cs fs) j = none := by
  cases hL : (rowOf inv (.named id ts cs fs)).layout <;> simp_all [decision]

theorem decision_missing {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {j : Nat}
    (hd : inv.find? id = none) : decision inv (.named id ts cs fs) j = none := by
  cases hL : (rowOf inv (.named id ts cs fs)).layout <;> simp [decision, hL, hd]

theorem decision_short {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {d : Decl} {j : Nat}
    (hd : inv.find? id = some d) (hj : d.allFields[j]? = none) :
    decision inv (.named id ts cs fs) j = none := by
  cases hL : (rowOf inv (.named id ts cs fs)).layout <;> simp [decision, hL, hd, hj]

theorem decision_some {t : Ty} {i : Nat} {b : Obstruction} (h : decision inv t i = some b) :
    ∃ id ts cs fs d f, t = .named id ts cs fs ∧ inv.find? id = some d ∧ d.allFields[i]? = some f ∧
      fieldBlock inv id f = some b.reason ∧ b.owner = t ∧ b.index = i := by
  cases t with
  | named id ts cs fs =>
    cases hd : inv.find? id with
    | none => rw [decision_missing hd] at h; cases h
    | some d =>
      cases hf : d.allFields[i]? with
      | none => rw [decision_short hd hf] at h; cases h
      | some f =>
        by_cases cell : (rowOf inv (.named id ts cs fs)).layout = .fieldsInSequence ∨
            (rowOf inv (.named id ts cs fs)).layout = .tagThenPayloads
        · rw [decision_fields cell hd hf] at h
          obtain ⟨why, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨id, ts, cs, fs, d, f, rfl, hd, hf, hb, rfl, rfl⟩
        · rw [decision_off cell] at h
          cases h
  | _ => simp [decision] at h

theorem fields_successors {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (cell : (rowOf inv (.named id ts cs fs)).layout = .fieldsInSequence ∨
      (rowOf inv (.named id ts cs fs)).layout = .tagThenPayloads) :
    edges inv (.named id ts cs fs) = indexed inv (.named id ts cs fs) := by
  unfold indexed
  cases hd : inv.find? id with
  | none =>
    have hS : layoutFieldSteps inv (.named id ts cs fs) = [] := by
      rcases cell with hL | hL <;> simp [layoutFieldSteps, hL, Inventory.declOf, hd]
    rw [hS]
    rcases cell with hL | hL <;> simp [edges, hL, hd, List.zipIdx]
  | some d =>
    have hS : layoutFieldSteps inv (.named id ts cs fs) =
        d.allFields.map fun f => (f.ty.subst ts cs fs, some f.name) := by
      rcases cell with hL | hL <;> simp [layoutFieldSteps, hL, Inventory.declOf, hd]
    rw [hS]
    rcases cell with hL | hL <;>
    ( simp only [edges, hL, hd]
      apply zipIdx_map
      intro f i hf
      simp only [Nat.zero_add]
      rw [decision_fields (ts := ts) (cs := cs) (by first | exact .inl hL | exact .inr hL) hd hf]
      unfold fieldEdge
      cases fieldBlock inv id f <;> rfl )

theorem repeated_successors {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (cell : (rowOf inv (.named id ts cs fs)).layout = .elementsRepeated ∨
      (rowOf inv (.named id ts cs fs)).layout = .elementsRepeatedThenWord ∨
      (rowOf inv (.named id ts cs fs)).layout = .elementsRepeatedThenTwoWords) :
    edges inv (.named id ts cs fs) = indexed inv (.named id ts cs fs) := by
  rcases cell with hL | hL | hL <;>
  ( cases ts with
    | nil => simp [edges, indexed, layoutFieldSteps, layoutStepTys, hL]
    | cons u us => simp [edges, indexed, layoutFieldSteps, layoutStepTys, decision, hL, List.zipIdx] )

/-- `Laws.successors`: the search's edges are the indexed layout steps. -/
theorem successors (inv : Inventory) (t : Ty) : edges inv t = indexed inv t := by
  cases e : expandable t
  · rw [edges_nil e]
    unfold indexed
    rw [fieldSteps_nil e]
    try rfl
  · cases t with
    | named id ts cs fs =>
      cases hL : (rowOf inv (.named id ts cs fs)).layout with
      | fieldsInSequence => exact fields_successors (.inl hL)
      | tagThenPayloads => exact fields_successors (.inr hL)
      | elementsRepeated => exact repeated_successors (.inl hL)
      | elementsRepeatedThenWord => exact repeated_successors (.inr (.inl hL))
      | elementsRepeatedThenTwoWords => exact repeated_successors (.inr (.inr hL))
      | _ => simp [edges, indexed, layoutFieldSteps, layoutStepTys, hL]
    | _ => simp [expandable] at e

theorem ok_mem {t : Ty} {e : LayoutStep} :
    .ok e ∈ edges inv t ↔ e.owner = t ∧
      (∃ name, (layoutFieldSteps inv t)[e.index]? = some (e.child, name)) ∧
      decision inv t e.index = none := by
  rw [successors]
  unfold indexed
  constructor
  · intro h
    obtain ⟨⟨⟨u, name⟩, i⟩, hm, eq⟩ := List.mem_map.mp h
    dsimp only at eq
    cases hd : decision inv t i with
    | some b =>
      rw [hd] at eq
      simp at eq
    | none =>
      rw [hd] at eq
      simp only [Except.ok.injEq] at eq
      subst eq
      exact ⟨rfl, ⟨name, zipIdx_get hm⟩, hd⟩
  · rintro ⟨rfl, ⟨name, get⟩, hd⟩
    refine List.mem_map.mpr ⟨((e.child, name), e.index), get_zipIdx get, ?_⟩
    simp only [hd]
    try rfl

theorem error_mem {t : Ty} {b : Obstruction} (h : .error b ∈ edges inv t) :
    decision inv t b.index = some b := by
  rw [successors] at h
  unfold indexed at h
  obtain ⟨⟨⟨u, name⟩, i⟩, hm, eq⟩ := List.mem_map.mp h
  dsimp only at eq
  cases hd : decision inv t i with
  | none =>
    rw [hd] at eq
    simp at eq
  | some b' =>
    rw [hd] at eq
    have same : b' = b := Except.error.inj eq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, idx⟩ := decision_some hd
    rw [← same, idx]
    exact hd

theorem step_edge {a : Ty} {s : LayoutStep} {name : Option String} (own : s.owner = a)
    (get : (layoutFieldSteps inv a)[s.index]? = some (s.child, name))
    (keep : decision inv s.owner s.index = none) : .ok s ∈ edges inv a := by
  subst own
  exact ok_mem.mpr ⟨rfl, ⟨name, get⟩, keep⟩

theorem children_mem {es : Edges} {e : LayoutStep} {rev : List LayoutStep} (h : .ok e ∈ es) :
    (⟨e.child, e :: rev⟩ : Frame) ∈ children es rev :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem obstruction_mem {es : Edges} {b : Obstruction} (h : obstruction es = some b) :
    .error b ∈ es := by
  unfold obstruction at h
  obtain ⟨e, he, eq⟩ := List.exists_of_findSome?_eq_some h
  cases e with
  | ok _ => simp at eq
  | error b' =>
    have same : b' = b := by simpa using eq
    subst same
    exact he

theorem obstruction_some {es : Edges} {b : Obstruction} (h : .error b ∈ es) :
    obstruction es ≠ none := by
  intro none_
  unfold obstruction at none_
  have miss := List.findSome?_eq_none_iff.mp none_ _ h
  simp at miss

theorem or_ne {b o : Option Obstruction} (h : o ≠ none) : b.or o ≠ none := by
  cases b with
  | some x => simp
  | none => simpa using h

theorem or_left {b o : Option Obstruction} (h : b ≠ none) : b.or o ≠ none := by
  cases b with
  | some x => simp
  | none => exact absurd rfl h

theorem not_seen {seen : List Ty} {t : Ty} (h : (expandable t && unseen seen t) = true) :
    t ∉ seen := by
  intro hm
  have any : seen.any (t == ·) = true :=
    List.any_eq_true.mpr ⟨t, hm, RootCycles.ty_beq_refl t⟩
  have stale : unseen seen t = false := by
    simp only [unseen, any, Bool.not_true]
  rw [stale, Bool.and_false] at h
  cases h

theorem seen_of {seen : List Ty} {t : Ty} (h : (expandable t && unseen seen t) = false)
    (e : expandable t = true) : t ∈ seen := by
  rw [e, Bool.true_and] at h
  unfold unseen at h
  cases ha : seen.any (t == ·)
  · rw [ha] at h
    simp at h
  · obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp ha
    rw [Capabilities.eq_ty t x eq]
    exact hx

/-! ## Traces -/

theorem trace_append {a b : Ty} {xs ys : List LayoutStep} :
    LayoutTrace inv a (xs ++ ys) b ↔ ∃ m, LayoutTrace inv a xs m ∧ LayoutTrace inv m ys b := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, LayoutTrace]
    constructor
    · intro h
      exact ⟨a, rfl, h⟩
    · rintro ⟨m, rfl, h⟩
      exact h
  | cons s ss ih =>
    simp only [List.cons_append, LayoutTrace]
    constructor
    · rintro ⟨own, step, rest⟩
      obtain ⟨m, h1, h2⟩ := ih.mp rest
      exact ⟨m, ⟨own, step, h1⟩, h2⟩
    · rintro ⟨m, ⟨own, step, h1⟩, h2⟩
      exact ⟨own, step, ih.mpr ⟨m, h1, h2⟩⟩

theorem trace_reach {a b : Ty} {xs : List LayoutStep} (h : LayoutTrace inv a xs b) :
    Reach (layoutStepTys inv) a b := by
  induction xs generalizing a with
  | nil =>
    have e : a = b := h
    subst e
    exact .refl _
  | cons s ss ih =>
    obtain ⟨_, ⟨_, get⟩, rest⟩ := h
    exact .step _ _ _ (step_mem get) (ih rest)

theorem trace_descends {a b : Ty} {s : LayoutStep} {ss : List LayoutStep}
    (h : LayoutTrace inv a (s :: ss) b) : RootCycles.Descends inv a b := by
  obtain ⟨_, ⟨_, get⟩, rest⟩ := h
  exact ⟨s.child, step_mem get, trace_reach rest⟩

theorem reach_trace {a b : Ty} (h : Reach (layoutStepTys inv) a b) :
    ∃ xs, LayoutTrace inv a xs b := by
  induction h with
  | refl t => exact ⟨[], rfl⟩
  | step t u w edge _ ih =>
    obtain ⟨xs, tr⟩ := ih
    obtain ⟨i, name, get⟩ := index_of_step edge
    exact ⟨⟨t, i, u⟩ :: xs, rfl, ⟨name, get⟩, tr⟩

theorem expandable_of_trace {a b : Ty} {steps : List LayoutStep}
    (tr : LayoutTrace inv a steps b) (ne : steps ≠ []) : expandable a = true := by
  cases steps with
  | nil => exact absurd rfl ne
  | cons s ss =>
    obtain ⟨_, ⟨_, get⟩, _⟩ := tr
    exact expandable_of_step get

theorem expandable_back {a b : Ty} {steps : List LayoutStep} (tr : LayoutTrace inv a steps b)
    (hb : expandable b = true) : expandable a = true := by
  cases steps with
  | nil =>
    have e : a = b := tr
    rw [e]
    exact hb
  | cons s ss => exact expandable_of_trace tr (List.cons_ne_nil _ _)

/-- A set closed under retained steps into expandable instances holds the
end of every retained trace from one of its members. -/
theorem closure_trace {B : Ty → Prop}
    (closed : ∀ y, B y → ∀ e, .ok e ∈ edges inv y → expandable e.child = true → B e.child) :
    ∀ (steps : List LayoutStep) {a b : Ty}, B a → LayoutTrace inv a steps b →
      (∀ e ∈ steps, decision inv e.owner e.index = none) → expandable b = true → B b := by
  intro steps
  induction steps with
  | nil =>
    intro a b ha tr _ _
    have e : a = b := tr
    rw [← e]
    exact ha
  | cons s ss ih =>
    intro a b ha tr keep hb
    obtain ⟨own, ⟨name, get⟩, rest⟩ := tr
    have edge := step_edge own get (keep s List.mem_cons_self)
    exact ih (closed a ha s edge (expandable_back rest hb)) rest
      (fun e he => keep e (List.mem_cons_of_mem _ he)) hb

/-- A trace from an instance of a closed set is retained, or one of the
set's members has an excluded field. -/
theorem retained_or_obstructed {S : List Ty}
    (closed : ∀ y ∈ S, ∀ e, .ok e ∈ edges inv y → expandable e.child = true → e.child ∈ S) :
    ∀ (steps : List LayoutStep) {a b : Ty}, (expandable a = true → a ∈ S) →
      LayoutTrace inv a steps b →
      (∀ e ∈ steps, decision inv e.owner e.index = none) ∨
        ∃ y ∈ S, obstruction (edges inv y) ≠ none := by
  intro steps
  induction steps with
  | nil =>
    intro _ _ _ _
    exact .inl fun e he => by cases he
  | cons s ss ih =>
    intro a b ha tr
    obtain ⟨own, ⟨name, get⟩, rest⟩ := tr
    subst own
    have hS := ha (expandable_of_step get)
    cases hd : decision inv s.owner s.index with
    | some ob =>
      refine .inr ⟨s.owner, hS, obstruction_some (b := ob) ?_⟩
      rw [successors]
      unfold indexed
      refine List.mem_map.mpr ⟨((s.child, name), s.index), get_zipIdx get, ?_⟩
      simp only [hd]
      try rfl
    | none =>
      have edge := step_edge rfl get hd
      rcases ih (fun hc => closed _ hS s edge hc) rest with keep | found
      · left
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hd
        · exact keep e he
      · exact .inr found

/-! ## Runs of the walk -/

/-- Where a run of the walk ends: a return, or the visited instances and
the first obstruction once no frame is pending. -/
inductive RunEnd where
  | found (r : Return)
  | fin (seen : List Ty) (blocked : Option Obstruction)

def RunEnd.outcome : RunEnd → Outcome
  | .found r => .found r
  | .fin _ (some b) => .blocked b
  | .fin _ none => .done

/-- The steps of `walk`, counted by the last index. -/
inductive Explores (inv : Inventory) (q : Query) (start : Ty) :
    List Ty → Option Obstruction → List Frame → RunEnd → Nat → Prop where
  | nil (seen : List Ty) (blocked : Option Obstruction) :
      Explores inv q start seen blocked [] (.fin seen blocked) 0
  | ret {seen : List Ty} {blocked : Option Obstruction} {frame : Frame} {tail : List Frame}
      {r : Return} :
      hit q start frame = some r → Explores inv q start seen blocked (frame :: tail) (.found r) 0
  | grow {seen : List Ty} {blocked : Option Obstruction} {frame : Frame} {tail : List Frame}
      {res : RunEnd} {n : Nat} :
      hit q start frame = none →
      (expandable frame.current && unseen seen frame.current) = true →
      Explores inv q start (frame.current :: seen)
        (blocked.or (obstruction (edges inv frame.current)))
        (children (edges inv frame.current) frame.rev ++ tail) res n →
      Explores inv q start seen blocked (frame :: tail) res (n + 1)
  | pass {seen : List Ty} {blocked : Option Obstruction} {frame : Frame} {tail : List Frame}
      {res : RunEnd} {n : Nat} :
      hit q start frame = none →
      (expandable frame.current && unseen seen frame.current) = false →
      Explores inv q start seen blocked tail res n →
      Explores inv q start seen blocked (frame :: tail) res (n + 1)

theorem walk_of {seen : List Ty} {blocked : Option Obstruction} {todo : List Frame} {res : RunEnd}
    {n : Nat} (d : Explores inv q start seen blocked todo res n) :
    ∀ ok, walk inv q start seen blocked todo ok = res.outcome := by
  induction d with
  | nil seen blocked =>
    intro ok
    cases blocked <;> (rw [walk]; try rfl)
  | ret h =>
    intro ok
    rw [walk]
    simp only [h, RunEnd.outcome]
  | @grow seen blocked frame tail res n h fresh _ ih =>
    intro ok
    rw [walk]
    simp only [h]
    rw [dite_eq_left fresh]
    exact ih _
  | @pass seen blocked frame tail res n h fresh _ ih =>
    intro ok
    rw [walk]
    simp only [h]
    have stale : ¬ (expandable frame.current && unseen seen frame.current) = true := by
      rw [fresh]
      exact Bool.false_ne_true
    rw [dite_eq_right stale]
    exact ih _

theorem explores (q : Query) (seen : List Ty) (blocked : Option Obstruction) (todo : List Frame)
    (ok : Pending inv start todo) : ∃ res n, Explores inv q start seen blocked todo res n := by
  match todo, ok with
  | [], _ => exact ⟨_, _, .nil seen blocked⟩
  | frame :: tail, ok =>
    cases h : hit q start frame with
    | some r => exact ⟨_, _, .ret h⟩
    | none =>
      by_cases fresh : (expandable frame.current && unseen seen frame.current) = true
      · obtain ⟨res, n, d⟩ := explores q (frame.current :: seen)
          (blocked.or (obstruction (edges inv frame.current)))
          (children (edges inv frame.current) frame.rev ++ tail) (push ok)
        exact ⟨res, n + 1, .grow h fresh d⟩
      · obtain ⟨res, n, d⟩ := explores q seen blocked tail
          (fun _ m => ok _ (List.mem_cons_of_mem _ m))
        exact ⟨res, n + 1, .pass h (by simpa using fresh) d⟩
termination_by ((cover inv start).countP (unseen seen), todo.length)
decreasing_by
  · exact Prod.Lex.left _ _ (decreases (ok _ List.mem_cons_self) fresh)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

theorem search_run (inv : Inventory) (q : Query) (t : Ty) :
    ∃ res n, Explores inv q t [] none [⟨t, []⟩] res n ∧ search inv q t = res.outcome := by
  have ok : Pending inv t [⟨t, []⟩] := by
    intro frame h
    obtain rfl := List.mem_singleton.mp h
    exact initial inv t
  obtain ⟨res, n, d⟩ := explores q [] none [⟨t, []⟩] ok
  exact ⟨res, n, d, walk_of d _⟩

theorem outcome_found {res : RunEnd} {r : Return} (h : res.outcome = .found r) :
    res = .found r := by
  cases res with
  | found r' =>
    simp only [RunEnd.outcome, Outcome.found.injEq] at h
    rw [h]
  | fin S b => cases b <;> simp [RunEnd.outcome] at h

theorem outcome_blocked {res : RunEnd} {b : Obstruction} (h : res.outcome = .blocked b) :
    ∃ S, res = .fin S (some b) := by
  cases res with
  | found r => simp [RunEnd.outcome] at h
  | fin S B =>
    cases B with
    | none => simp [RunEnd.outcome] at h
    | some b' =>
      simp only [RunEnd.outcome, Outcome.blocked.injEq] at h
      exact ⟨S, by rw [h]⟩

/-- Processing `xs ++ rest` processes `xs` and then `rest`, unless `xs`
already returns. -/
theorem explores_append (xs : List Frame) {rest : List Frame} {seen : List Ty}
    {blocked : Option Obstruction} {res : RunEnd} {n : Nat}
    (d : Explores inv q start seen blocked (xs ++ rest) res n) :
    (∃ r m, res = .found r ∧ Explores inv q start seen blocked xs (.found r) m) ∨
    ∃ s b m k, Explores inv q start seen blocked xs (.fin s b) m ∧
      Explores inv q start s b rest res k ∧ m + k = n := by
  generalize e : xs ++ rest = todo at d
  induction d generalizing xs with
  | nil seen blocked =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    exact .inr ⟨_, _, 0, 0, .nil _ _, .nil _ _, rfl⟩
  | @ret seen blocked frame tail r h =>
    cases xs with
    | nil =>
      rw [List.nil_append] at e
      subst e
      exact .inr ⟨_, _, 0, 0, .nil _ _, .ret h, rfl⟩
    | cons x xs =>
      rw [List.cons_append] at e
      obtain ⟨hx, -⟩ := List.cons.inj e
      rw [hx]
      exact .inl ⟨r, 0, rfl, .ret h⟩
  | @grow seen blocked frame tail res n h fresh d ih =>
    cases xs with
    | nil =>
      rw [List.nil_append] at e
      subst e
      exact .inr ⟨_, _, 0, n + 1, .nil _ _, .grow h fresh d, by omega⟩
    | cons x xs =>
      rw [List.cons_append] at e
      obtain ⟨hx, ht⟩ := List.cons.inj e
      subst ht
      rw [hx]
      rcases ih (children (edges inv frame.current) frame.rev ++ xs) (by rw [List.append_assoc])
        with ⟨r, m, hr, d1⟩ | ⟨s, b, m, k, d1, d2, sum⟩
      · exact .inl ⟨r, m + 1, hr, .grow h fresh d1⟩
      · exact .inr ⟨s, b, m + 1, k, .grow h fresh d1, d2, by omega⟩
  | @pass seen blocked frame tail res n h fresh d ih =>
    cases xs with
    | nil =>
      rw [List.nil_append] at e
      subst e
      exact .inr ⟨_, _, 0, n + 1, .nil _ _, .pass h fresh d, by omega⟩
    | cons x xs =>
      rw [List.cons_append] at e
      obtain ⟨hx, ht⟩ := List.cons.inj e
      subst ht
      rw [hx]
      rcases ih xs rfl with ⟨r, m, hr, d1⟩ | ⟨s, b, m, k, d1, d2, sum⟩
      · exact .inl ⟨r, m + 1, hr, .pass h fresh d1⟩
      · exact .inr ⟨s, b, m + 1, k, .pass h fresh d1, d2, by omega⟩

/-! ## Soundness -/

/-- A pending frame: a retained trace from the start whose owners are
distinct and were expanded. -/
structure Placed (inv : Inventory) (start : Ty) (seen : List Ty) (frame : Frame) : Prop where
  trace : LayoutTrace inv start frame.rev.reverse frame.current
  kept : ∀ e ∈ frame.rev, decision inv e.owner e.index = none
  distinct : (frame.rev.map (·.owner)).Nodup
  visited : ∀ e ∈ frame.rev, e.owner ∈ seen

structure Sound (inv : Inventory) (start : Ty) (seen : List Ty) (blocked : Option Obstruction)
    (todo : List Frame) : Prop where
  frames : ∀ f ∈ todo, Placed inv start seen f
  obstructed : ∀ b, blocked = some b → LayoutObstruction inv start b

theorem block_parts {id : DeclId} {f : Field} {r : Block} (h : fieldBlock inv id f = some r) :
    ∃ x us ds gs, r.application = .named x us ds gs ∧ r.application ∈ f.ty.withArgs ∧
      r.arg ∈ badArgs us ds gs ∧ route inv x id = some r.back := by
  unfold fieldBlock at h
  obtain ⟨u, hu, hr⟩ := List.mem_flatMap.mp (List.mem_of_head? h)
  cases u with
  | named x us ds gs =>
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hr
    obtain ⟨path, hp, rfl⟩ := Option.map_eq_some_iff.mp he
    exact ⟨x, us, ds, gs, rfl, hu, ha, hp⟩
  | _ => cases hr

theorem obstruction_reached {t x : Ty} {b : Obstruction} (reach : Reach (layoutStepTys inv) t x)
    (mem : .error b ∈ edges inv x) : LayoutObstruction inv t b := by
  obtain ⟨id, ts, cs, fs, d, f, hx, hfind, hf, hb, own, _⟩ := decision_some (error_mem mem)
  obtain ⟨x', us, ds, gs, app, inside, bad, path⟩ := block_parts hb
  refine ⟨by rw [own]; exact reach, id, ts, cs, fs, d, f, x', us, ds, gs, own.trans hx, hfind, hf, hb,
    app, inside, bad, route_dependencyBack path⟩

theorem sound_start (inv : Inventory) (t : Ty) : Sound inv t [] none [⟨t, []⟩] := by
  constructor
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨rfl, (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h)⟩
  · intro b h
    cases h

theorem sound_grow {seen : List Ty} {blocked : Option Obstruction} {frame : Frame}
    {tail : List Frame} (s : Sound inv start seen blocked (frame :: tail))
    (fresh : (expandable frame.current && unseen seen frame.current) = true) :
    Sound inv start (frame.current :: seen) (blocked.or (obstruction (edges inv frame.current)))
      (children (edges inv frame.current) frame.rev ++ tail) := by
  have head := s.frames frame List.mem_cons_self
  have new : frame.current ∉ seen := not_seen fresh
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with hc | ht
    · obtain ⟨edge, he, eq⟩ := List.mem_filterMap.mp hc
      cases edge with
      | error _ => simp at eq
      | ok e =>
        have ef := Option.some.inj eq
        subst ef
        obtain ⟨own, ⟨name, get⟩, keep⟩ := ok_mem.mp he
        refine ⟨?_, ?_, ?_, ?_⟩
        · show LayoutTrace inv start (e :: frame.rev).reverse e.child
          rw [List.reverse_cons, trace_append]
          exact ⟨frame.current, head.trace, own, ⟨name, get⟩, rfl⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [own]
            exact keep
          · exact head.kept x hx
        · show ((e :: frame.rev).map (·.owner)).Nodup
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, head.distinct⟩
          rw [own]
          intro hm
          obtain ⟨x, hx, ex⟩ := List.mem_map.mp hm
          apply new
          rw [← ex]
          exact head.visited x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [own]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (head.visited x hx)
    · have p := s.frames f (List.mem_cons_of_mem _ ht)
      exact ⟨p.trace, p.kept, p.distinct, fun x hx => List.mem_cons_of_mem _ (p.visited x hx)⟩
  · intro b hb
    cases blocked with
    | some b' =>
      rw [Option.some_or] at hb
      exact s.obstructed b hb
    | none =>
      rw [Option.none_or] at hb
      exact obstruction_reached (trace_reach head.trace) (obstruction_mem hb)

theorem sound_run {seen : List Ty} {blocked : Option Obstruction} {todo : List Frame}
    {res : RunEnd} {n : Nat} (d : Explores inv q start seen blocked todo res n)
    (s : Sound inv start seen blocked todo) :
    (∀ r, res = .found r → ∃ frame seen', Placed inv start seen' frame ∧ hit q start frame = some r) ∧
    (∀ S b, res = .fin S (some b) → LayoutObstruction inv start b) := by
  induction d with
  | nil seen blocked =>
    refine ⟨(fun r h => by cases h), ?_⟩
    intro S b h
    cases h
    exact s.obstructed b rfl
  | ret h =>
    refine ⟨?_, fun S b e => by cases e⟩
    intro r' e
    cases e
    exact ⟨_, _, s.frames _ List.mem_cons_self, h⟩
  | grow _ fresh _ ih => exact ih (sound_grow s fresh)
  | pass _ _ _ ih => exact ih ⟨fun f hf => s.frames f (List.mem_cons_of_mem _ hf), s.obstructed⟩

/-! ## Hits -/

theorem exact_hit {frame : Frame} {r : Return} (h : hit .exactRoot start frame = some r) :
    frame.rev ≠ [] ∧ frame.current = start ∧ r = ⟨[], frame.rev.reverse⟩ := by
  have key : hit .exactRoot start frame =
      if (!frame.rev.isEmpty && frame.current == start) = true then
        some ⟨[], frame.rev.reverse⟩ else none := rfl
  rw [key] at h
  by_cases c : (!frame.rev.isEmpty && frame.current == start) = true
  · rw [ite_eq_left c] at h
    rw [Bool.and_eq_true] at c
    refine ⟨?_, Capabilities.eq_ty _ _ c.2, (Option.some.inj h).symm⟩
    intro e
    have c1 := c.1
    rw [e] at c1
    simp at c1
  · rw [ite_eq_right c] at h
    cases h

theorem exact_hits {t : Ty} {s : LayoutStep} {rev : List LayoutStep} :
    hit .exactRoot t ⟨t, s :: rev⟩ = some ⟨[], (s :: rev).reverse⟩ := by
  have key : hit .exactRoot t ⟨t, s :: rev⟩ =
      if (!(s :: rev).isEmpty && t == t) = true then some ⟨[], (s :: rev).reverse⟩ else none := rfl
  rw [key, ite_eq_left]
  simp [RootCycles.ty_beq_refl]

theorem below_hit {frame : Frame} {r : Return} (h : hit .belowRoot start frame = some r) :
    ∃ n, frame.rev.findIdx (fun s => s.owner == frame.current) = n ∧ n < frame.rev.length ∧
      r = ⟨(frame.rev.drop (n + 1)).reverse, (frame.rev.take (n + 1)).reverse⟩ := by
  have key : hit .belowRoot start frame =
      if frame.rev.findIdx (fun s => s.owner == frame.current) < frame.rev.length then
        some ⟨(frame.rev.drop (frame.rev.findIdx (fun s => s.owner == frame.current) + 1)).reverse,
          (frame.rev.take (frame.rev.findIdx (fun s => s.owner == frame.current) + 1)).reverse⟩
      else none := rfl
  rw [key] at h
  by_cases c : frame.rev.findIdx (fun s => s.owner == frame.current) < frame.rev.length
  · rw [ite_eq_left c] at h
    exact ⟨_, rfl, c, (Option.some.inj h).symm⟩
  · rw [ite_eq_right c] at h
    cases h

theorem below_misses {frame : Frame} (h : hit .belowRoot start frame = none) :
    frame.current ∉ frame.rev.map (·.owner) := by
  intro hm
  obtain ⟨s, hs, e⟩ := List.mem_map.mp hm
  have lt : frame.rev.findIdx (fun s => s.owner == frame.current) < frame.rev.length :=
    findIdx_lt hs (by rw [e]; exact RootCycles.ty_beq_refl _)
  have key : hit .belowRoot start frame =
      if frame.rev.findIdx (fun s => s.owner == frame.current) < frame.rev.length then
        some ⟨(frame.rev.drop (frame.rev.findIdx (fun s => s.owner == frame.current) + 1)).reverse,
          (frame.rev.take (frame.rev.findIdx (fun s => s.owner == frame.current) + 1)).reverse⟩
      else none := rfl
  rw [key, ite_eq_left lt] at h
  cases h

theorem replay_exact {seen : List Ty} {frame : Frame} {r : Return}
    (p : Placed inv start seen frame) (h : hit .exactRoot start frame = some r) :
    Replay inv start .exactRoot r ∧ Retained inv r := by
  obtain ⟨ne, cur, rfl⟩ := exact_hit h
  have tr := p.trace
  rw [cur] at tr
  refine ⟨⟨fun _ => rfl, start, rfl, ?_, tr⟩, ?_⟩
  · show frame.rev.reverse ≠ []
    intro e
    apply ne
    simpa using e
  · intro e he
    apply p.kept e
    simpa using he

theorem replay_below {seen : List Ty} {frame : Frame} {r : Return}
    (p : Placed inv start seen frame) (h : hit .belowRoot start frame = some r) :
    Replay inv start .belowRoot r ∧ Retained inv r := by
  obtain ⟨n, hn, lt, rfl⟩ := below_hit h
  obtain ⟨pre, a, cut, pa⟩ := findIdx_take frame.rev n hn lt
  have whole : frame.rev.reverse =
      (frame.rev.drop (n + 1)).reverse ++ (frame.rev.take (n + 1)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have tr := p.trace
  rw [whole, trace_append] at tr
  obtain ⟨u, stem, loop⟩ := tr
  have first := loop
  rw [cut, List.reverse_append] at first
  obtain ⟨own, -, -⟩ := first
  have hu : u = frame.current := own.symm.trans (Capabilities.eq_ty _ _ pa)
  subst hu
  refine ⟨⟨(fun e => by cases e), frame.current, stem, ?_, loop⟩, ?_⟩
  · show (frame.rev.take (n + 1)).reverse ≠ []
    rw [cut]
    simp
  · intro e he
    apply p.kept e
    have mem : e ∈ frame.rev.reverse := by
      rw [whole]
      exact he
    exact List.mem_reverse.mp mem

theorem answers_of {t : Ty} {q : Query} {r : Return} (h : Replay inv t q r) : Answers inv t q := by
  obtain ⟨stem_nil, u, stem, ne, cycle⟩ := h
  have loop : RootCycles.Descends inv u u := by
    cases hc : r.cycle with
    | nil => exact absurd hc ne
    | cons s ss =>
      rw [hc] at cycle
      exact trace_descends cycle
  cases q with
  | exactRoot =>
    have e := stem_nil rfl
    rw [e] at stem
    have tu : t = u := stem
    rw [tu]
    exact RootCycles.layoutCycle_of_descends loop
  | belowRoot => exact ⟨u, trace_reach stem, RootCycles.layoutCycle_of_descends loop⟩

/-- `Laws.replay`. -/
theorem replay_law (inv : Inventory) (q : Query) (t : Ty) (r : Return)
    (h : search inv q t = .found r) : Replay inv t q r ∧ Retained inv r ∧ Answers inv t q := by
  obtain ⟨res, n, d, eq⟩ := search_run inv q t
  have hr := outcome_found (eq.symm.trans h)
  subst hr
  obtain ⟨frame, seen', p, hh⟩ := (sound_run d (sound_start inv t)).1 r rfl
  have rr : Replay inv t q r ∧ Retained inv r := by
    cases q with
    | exactRoot => exact replay_exact p hh
    | belowRoot => exact replay_below p hh
  exact ⟨rr.1, rr.2, answers_of rr.1⟩

/-- `Laws.excluded`. -/
theorem excluded_law (inv : Inventory) (q : Query) (t : Ty) (b : Obstruction)
    (h : search inv q t = .blocked b) : LayoutObstruction inv t b := by
  obtain ⟨res, n, d, eq⟩ := search_run inv q t
  obtain ⟨S, hr⟩ := outcome_blocked (eq.symm.trans h)
  subst hr
  exact (sound_run d (sound_start inv t)).2 S b rfl

/-! ## The exact return is a path of `layoutCycles` -/

theorem cycles_mem {start : Ty} (steps : List LayoutStep) :
    ∀ (t : Ty) (path : List (Ty × Option String)), LayoutTrace inv t steps start → steps ≠ [] →
      (steps.map (·.owner)).Nodup → start ∉ (steps.map (·.owner)).tail →
      (∀ q ∈ path, q.1 ∉ (steps.map (·.owner)).tail) →
      path ++ project inv steps ∈ layoutCycles inv start steps.length path t := by
  induction steps with
  | nil =>
    intro _ _ _ ne
    exact absurd rfl ne
  | cons s rest ih =>
    intro t path tr _ nodup fresh clear
    obtain ⟨own, ⟨name, get⟩, tr'⟩ := tr
    have mem : (s.child, name) ∈ layoutFieldSteps inv t := List.mem_of_getElem? get
    have proj : project inv (s :: rest) = (s.child, name) :: project inv rest := by
      have fld : (layoutFieldSteps inv s.owner)[s.index]?.bind Prod.snd = name := by
        rw [own, get]
        try rfl
      show (s.child, (layoutFieldSteps inv s.owner)[s.index]?.bind Prod.snd) :: project inv rest = _
      rw [fld]
    rw [proj, List.length_cons]
    simp only [layoutCycles]
    refine List.mem_flatMap.mpr ⟨(s.child, name), mem, ?_⟩
    cases rest with
    | nil =>
      have e : s.child = start := tr'
      have b : (s.child == start) = true := by
        rw [e]
        exact RootCycles.ty_beq_refl _
      dsimp only
      rw [ite_eq_left b]
      exact List.mem_singleton.mpr rfl
    | cons s' rest' =>
      have own' : s'.owner = s.child := by
        obtain ⟨o, -, -⟩ := tr'
        exact o
      have fresh' : start ∉ s'.owner :: rest'.map (·.owner) := fresh
      have clear' : ∀ q ∈ path, q.1 ∉ s'.owner :: rest'.map (·.owner) := clear
      have nodup' : (s.owner :: s'.owner :: rest'.map (·.owner)).Nodup := nodup
      have c1 : ¬ (s.child == start) = true := by
        intro hb
        exact fresh' (List.mem_cons.mpr (.inl ((Capabilities.eq_ty _ _ hb).symm.trans own'.symm)))
      have c2 : ¬ (path.any fun q => q.1 == s.child) = true := by
        intro ha
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp ha
        exact clear' q hq (List.mem_cons.mpr (.inl ((Capabilities.eq_ty _ _ e).trans own'.symm)))
      dsimp only
      rw [ite_eq_right c1, ite_eq_right c2]
      have key := ih s.child (path ++ [(s.child, name)]) tr' (List.cons_ne_nil _ _)
        (List.nodup_cons.mp nodup').2
        (fun hm => fresh' (List.mem_cons_of_mem _ hm))
        (by
          intro q hq hm
          rcases List.mem_append.mp hq with hq | hq
          · exact clear' q hq (List.mem_cons_of_mem _ hm)
          · rcases List.mem_singleton.mp hq with rfl
            apply (List.nodup_cons.mp (List.nodup_cons.mp nodup').2).1
            rw [own']
            exact hm)
      rw [List.append_assoc, List.singleton_append] at key
      exact key

/-- `Laws.projection`. -/
theorem projection_law (inv : Inventory) (t : Ty) (r : Return)
    (h : search inv .exactRoot t = .found r) :
    ∃ n, project inv r.cycle ∈ layoutCycles inv t n [] t := by
  obtain ⟨res, n, d, eq⟩ := search_run inv .exactRoot t
  have hr := outcome_found (eq.symm.trans h)
  subst hr
  obtain ⟨frame, seen', p, hh⟩ := (sound_run d (sound_start inv t)).1 r rfl
  obtain ⟨ne, cur, rfl⟩ := exact_hit hh
  have tr := p.trace
  rw [cur] at tr
  have nd : (frame.rev.reverse.map (·.owner)).Nodup := by
    rw [map_rev]
    exact nodup_rev p.distinct
  cases hc : frame.rev.reverse with
  | nil =>
    apply absurd _ ne
    simpa using hc
  | cons c cs =>
    rw [hc] at tr nd
    have own : c.owner = t := by
      obtain ⟨o, -, -⟩ := tr
      exact o
    have m := cycles_mem (c :: cs) t [] tr (List.cons_ne_nil _ _) nd
      (by
        intro hm
        rw [← own] at hm
        exact (List.nodup_cons.mp nd).1 hm)
      (fun _ hq => by cases hq)
    rw [List.nil_append] at m
    exact ⟨_, m⟩

/-! ## Runs that end without a return -/

theorem fin_facts {seen : List Ty} {blocked : Option Obstruction} {todo : List Frame}
    {S : List Ty} {B : Option Obstruction} {n : Nat}
    (d : Explores inv q start seen blocked todo (.fin S B) n) :
    (∀ f ∈ todo, hit q start f = none ∧ (expandable f.current = true → f.current ∈ S)) ∧
    (∀ x ∈ seen, x ∈ S) ∧
    (∀ y ∈ S, y ∉ seen →
      (∃ rev, ∀ f ∈ children (edges inv y) rev,
        hit q start f = none ∧ (expandable f.current = true → f.current ∈ S)) ∧
      (obstruction (edges inv y) ≠ none → B ≠ none)) ∧
    (blocked ≠ none → B ≠ none) := by
  generalize e : RunEnd.fin S B = res at d
  induction d with
  | nil seen blocked =>
    cases e
    exact ⟨(fun f hf => by cases hf), fun x hx => hx, fun y hy hn => absurd hy hn, fun h => h⟩
  | ret _ => cases e
  | @grow seen blocked frame tail res n h fresh _ ih =>
    obtain ⟨f1, f2, f3, f4⟩ := ih e
    refine ⟨?_, fun x hx => f2 x (List.mem_cons_of_mem _ hx), ?_, fun hb => f4 (or_left hb)⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨h, fun _ => f2 _ List.mem_cons_self⟩
      · exact f1 f (List.mem_append_right _ hf)
    · intro y hy hn
      by_cases yx : y = frame.current
      · subst yx
        exact ⟨⟨frame.rev, fun f hf => f1 f (List.mem_append_left _ hf)⟩, fun ob => f4 (or_ne ob)⟩
      · exact f3 y hy fun m => (List.mem_cons.mp m).elim yx hn
  | pass h fresh _ ih =>
    obtain ⟨f1, f2, f3, f4⟩ := ih e
    refine ⟨?_, f2, f3, f4⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨h, fun hexp => f2 _ (seen_of fresh hexp)⟩
    · exact f1 f hf

theorem closed_of_fin {S : List Ty} {B : Option Obstruction} {n : Nat}
    (d : Explores inv q start [] none [⟨start, []⟩] (.fin S B) n) :
    (expandable start = true → start ∈ S) ∧
    (∀ y ∈ S, ∀ e, .ok e ∈ edges inv y → expandable e.child = true → e.child ∈ S) ∧
    (∀ y ∈ S, ∃ rev, ∀ f ∈ children (edges inv y) rev, hit q start f = none) ∧
    (∀ y ∈ S, obstruction (edges inv y) ≠ none → B ≠ none) := by
  obtain ⟨f1, -, f3, -⟩ := fin_facts d
  refine ⟨(f1 _ List.mem_cons_self).2, ?_, ?_, ?_⟩
  · intro y hy e he hx
    obtain ⟨⟨rev, frames⟩, -⟩ := f3 y hy List.not_mem_nil
    exact (frames _ (children_mem he)).2 hx
  · intro y hy
    obtain ⟨⟨rev, frames⟩, -⟩ := f3 y hy List.not_mem_nil
    exact ⟨rev, fun f hf => (frames f hf).1⟩
  · intro y hy
    exact (f3 y hy List.not_mem_nil).2

theorem exact_complete {t : Ty} {S : List Ty} {B : Option Obstruction} {n : Nat} {r : Return}
    (d : Explores inv .exactRoot t [] none [⟨t, []⟩] (.fin S B) n)
    (rep : Replay inv t .exactRoot r) (keep : Retained inv r) : False := by
  obtain ⟨start_in, closed, quiet, -⟩ := closed_of_fin d
  obtain ⟨stem_nil, u, stem, ne, cycle⟩ := rep
  rw [stem_nil rfl] at stem
  have tu : t = u := stem
  rw [← tu] at cycle
  have keepc : ∀ e ∈ r.cycle, decision inv e.owner e.index = none :=
    fun e he => keep e (List.mem_append_right _ he)
  obtain ⟨pre, last, hc⟩ := split_last ne
  have cyc := cycle
  rw [hc, trace_append] at cyc
  obtain ⟨y, tpre, tlast⟩ := cyc
  obtain ⟨own, ⟨name, get⟩, hend⟩ := tlast
  have hend' : last.child = t := hend
  have ht : t ∈ S := start_in (expandable_of_trace cycle ne)
  have hlast : last ∈ r.cycle := by
    rw [hc]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hy : y ∈ S := closure_trace (B := (· ∈ S)) closed pre ht tpre
    (fun e he => keepc e (by rw [hc]; exact List.mem_append_left _ he)) (expandable_of_step get)
  have edge := step_edge own get (keepc last hlast)
  obtain ⟨rev, frames⟩ := quiet y hy
  have miss := frames _ (children_mem (rev := rev) edge)
  rw [hend', exact_hits] at miss
  cases miss

/-! ## Cycles below the start -/

/-- A retained return from an instance to itself. -/
def Loop (inv : Inventory) (y : Ty) : Prop :=
  ∃ steps : List LayoutStep, steps ≠ [] ∧ LayoutTrace inv y steps y ∧
    ∀ e ∈ steps, decision inv e.owner e.index = none

/-- The visited instances outside the ancestors `P` are closed under
retained steps, stay outside `P`, and lie on no retained return. -/
structure Settled (inv : Inventory) (S P : List Ty) : Prop where
  closed : ∀ y ∈ S, y ∉ P → ∀ e, .ok e ∈ edges inv y → expandable e.child = true →
    e.child ∈ S ∧ e.child ∉ P
  acyclic : ∀ y ∈ S, y ∉ P → ¬ Loop inv y

/-- The subtree of one frame whose owners are `P`, within `n` steps. -/
def SingleOK (inv : Inventory) (t : Ty) (n : Nat) : Prop :=
  ∀ (seen : List Ty) (blocked : Option Obstruction) (frame : Frame) (S : List Ty)
    (B : Option Obstruction) (P : List Ty),
    Explores inv .belowRoot t seen blocked [frame] (.fin S B) n → frame.rev.map (·.owner) = P →
    (∀ x ∈ P, x ∈ seen) → Settled inv seen P →
    Settled inv S P ∧ (∀ x ∈ seen, x ∈ S) ∧
      (expandable frame.current = true → frame.current ∈ S ∧ frame.current ∉ P)

/-- Frames with the same owners `Q`, one subtree after another. -/
theorem list_ok {t : Ty} {N : Nat} (single : ∀ m < N, SingleOK inv t m) (Q : List Ty) :
    ∀ (ys : List Frame) {seen : List Ty} {blocked : Option Obstruction} {S : List Ty}
      {B : Option Obstruction} {m : Nat},
      Explores inv .belowRoot t seen blocked ys (.fin S B) m → m < N →
      (∀ f ∈ ys, f.rev.map (·.owner) = Q) → (∀ x ∈ Q, x ∈ seen) → Settled inv seen Q →
      Settled inv S Q ∧ (∀ x ∈ seen, x ∈ S) ∧
        ∀ f ∈ ys, expandable f.current = true → f.current ∈ S ∧ f.current ∉ Q := by
  intro ys
  induction ys with
  | nil =>
    intro seen blocked S B m d _ _ _ st
    cases d
    exact ⟨st, fun x hx => hx, fun f hf => by cases hf⟩
  | cons y ys ih =>
    intro seen blocked S B m d lt same sub st
    rcases explores_append (rest := ys) [y] d with ⟨r, m', hr, _⟩ | ⟨S1, B1, m1, m2, d1, d2, sum⟩
    · cases hr
    · have hy := same y List.mem_cons_self
      obtain ⟨st1, mono1, cur1⟩ := single m1 (by omega) seen blocked y S1 B1 Q d1 hy sub st
      obtain ⟨st2, mono2, cur2⟩ := ih d2 (by omega) (fun f hf => same f (List.mem_cons_of_mem _ hf))
        (fun x hx => mono1 x (sub x hx)) st1
      refine ⟨st2, fun x hx => mono2 x (mono1 x hx), ?_⟩
      intro f hf hexp
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨h1, h2⟩ := cur1 hexp
        exact ⟨mono2 _ h1, h2⟩
      · exact cur2 f hf hexp

theorem single_ok (t : Ty) (n : Nat) : SingleOK inv t n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro seen blocked frame S B P d hP sub st
    cases d with
    | grow h fresh d' =>
      rw [List.append_nil] at d'
      have new : frame.current ∉ seen := not_seen fresh
      have outside : frame.current ∉ P := fun hm => new (sub _ hm)
      have xe : expandable frame.current = true := (Bool.and_eq_true_iff.mp fresh).1
      have kids : ∀ f ∈ children (edges inv frame.current) frame.rev,
          f.rev.map (·.owner) = frame.current :: P := by
        intro f hf
        obtain ⟨edge, he, eq⟩ := List.mem_filterMap.mp hf
        cases edge with
        | error _ => simp at eq
        | ok e =>
          have ef := Option.some.inj eq
          subst ef
          show (e :: frame.rev).map (·.owner) = frame.current :: P
          rw [List.map_cons, hP, (ok_mem.mp he).1]
      have st0 : Settled inv (frame.current :: seen) (frame.current :: P) := by
        constructor
        · intro y hy hyP e he hexp
          have yP : y ∉ P := fun m => hyP (List.mem_cons_of_mem _ m)
          have hys : y ∈ seen := (List.mem_cons.mp hy).resolve_left fun ey => by
            apply hyP
            rw [ey]
            exact List.mem_cons_self
          obtain ⟨c1, c2⟩ := st.closed y hys yP e he hexp
          refine ⟨List.mem_cons_of_mem _ c1, fun m => ?_⟩
          rcases List.mem_cons.mp m with m | m
          · apply new
            rw [← m]
            exact c1
          · exact c2 m
        · intro y hy hyP
          have yP : y ∉ P := fun m => hyP (List.mem_cons_of_mem _ m)
          have hys : y ∈ seen := (List.mem_cons.mp hy).resolve_left fun ey => by
            apply hyP
            rw [ey]
            exact List.mem_cons_self
          exact st.acyclic y hys yP
      have sub0 : ∀ z ∈ frame.current :: P, z ∈ frame.current :: seen := by
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · rw [hz]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub z hz)
      obtain ⟨st1, mono, cur⟩ :=
        list_ok ih (frame.current :: P) _ d' (Nat.lt_succ_self _) kids sub0 st0
      refine ⟨⟨?_, ?_⟩, fun z hz => mono z (List.mem_cons_of_mem _ hz),
        fun _ => ⟨mono _ List.mem_cons_self, outside⟩⟩
      · intro y hy hyP s hs hexp
        by_cases yx : y = frame.current
        · subst yx
          obtain ⟨c1, c2⟩ := cur _ (children_mem hs) hexp
          exact ⟨c1, fun m => c2 (List.mem_cons_of_mem _ m)⟩
        · obtain ⟨c1, c2⟩ :=
            st1.closed y hy (fun m => (List.mem_cons.mp m).elim yx hyP) s hs hexp
          exact ⟨c1, fun m => c2 (List.mem_cons_of_mem _ m)⟩
      · intro y hy hyP
        by_cases yx : y = frame.current
        · subst yx
          rintro ⟨steps, ne, tr, keep⟩
          cases steps with
          | nil => exact ne rfl
          | cons s ss =>
            obtain ⟨own, ⟨name, get⟩, rest⟩ := tr
            have hs := step_edge own get (keep s List.mem_cons_self)
            obtain ⟨c1, c2⟩ := cur _ (children_mem hs) (expandable_back rest xe)
            have back := closure_trace (B := fun z => z ∈ S ∧ z ∉ frame.current :: P)
              (fun z hz e he hx => st1.closed z hz.1 hz.2 e he hx) ss ⟨c1, c2⟩ rest
              (fun e he => keep e (List.mem_cons_of_mem _ he)) xe
            exact back.2 List.mem_cons_self
        · exact st1.acyclic y hy fun m => (List.mem_cons.mp m).elim yx hyP
    | pass h fresh d' =>
      cases d'
      refine ⟨st, fun x hx => hx, fun hexp => ⟨seen_of fresh hexp, ?_⟩⟩
      intro hm
      rw [← hP] at hm
      exact below_misses h hm

theorem below_complete {t : Ty} {S : List Ty} {B : Option Obstruction} {n : Nat} {r : Return}
    (d : Explores inv .belowRoot t [] none [⟨t, []⟩] (.fin S B) n)
    (rep : Replay inv t .belowRoot r) (keep : Retained inv r) : False := by
  have st0 : Settled inv [] [] := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨st, -, cur⟩ :=
    single_ok t n [] none ⟨t, []⟩ S B [] d rfl (fun _ h => by cases h) st0
  obtain ⟨-, u, stem, ne, cycle⟩ := rep
  have hu : expandable u = true := expandable_of_trace cycle ne
  have ht : t ∈ S := (cur (expandable_back stem hu)).1
  have hu' : u ∈ S := closure_trace (B := (· ∈ S))
    (fun z hz e he hx => (st.closed z hz List.not_mem_nil e he hx).1) r.stem ht stem
    (fun e he => keep e (List.mem_append_left _ he)) hu
  exact st.acyclic u hu' List.not_mem_nil
    ⟨r.cycle, ne, cycle, fun e he => keep e (List.mem_append_right _ he)⟩

/-- `Laws.complete`. -/
theorem complete_law (inv : Inventory) (q : Query) (t : Ty) (r : Return) (rep : Replay inv t q r)
    (keep : Retained inv r) : ∃ found, search inv q t = .found found := by
  obtain ⟨res, n, d, eq⟩ := search_run inv q t
  cases res with
  | found r' => exact ⟨r', eq⟩
  | fin S B =>
    exfalso
    cases q with
    | exactRoot => exact exact_complete d rep keep
    | belowRoot => exact below_complete d rep keep

theorem loop_of_cycle {u : Ty} (h : LayoutCycle inv u) :
    ∃ s ss, LayoutTrace inv u (s :: ss) u := by
  obtain ⟨n, ne⟩ := h
  cases hl : layoutCycles inv u n [] u with
  | nil => exact absurd hl ne
  | cons c cs =>
    have mem : c ∈ layoutCycles inv u n [] u := by
      rw [hl]
      exact List.mem_cons_self
    obtain ⟨w, hw, back⟩ := RootCycles.reach_of_cycles n mem
    obtain ⟨i, name, get⟩ := index_of_step hw
    obtain ⟨xs, tr⟩ := reach_trace back
    exact ⟨⟨u, i, w⟩, xs, rfl, ⟨name, get⟩, tr⟩

theorem replay_of_answers {t : Ty} {q : Query} (h : Answers inv t q) : ∃ r, Replay inv t q r := by
  cases q with
  | exactRoot =>
    obtain ⟨s, ss, tr⟩ := loop_of_cycle (u := t) h
    exact ⟨⟨[], s :: ss⟩, fun _ => rfl, t, rfl, List.cons_ne_nil _ _, tr⟩
  | belowRoot =>
    obtain ⟨u, reach, cyc⟩ := (h : CyclicBelow inv t)
    obtain ⟨stem, hs⟩ := reach_trace reach
    obtain ⟨s, ss, tr⟩ := loop_of_cycle cyc
    exact ⟨⟨stem, s :: ss⟩, (fun e => by cases e), u, hs, List.cons_ne_nil _ _, tr⟩

/-- `Laws.exhaustive`. -/
theorem exhaustive_law (inv : Inventory) (q : Query) (t : Ty) (ans : Answers inv t q) :
    (∃ r, search inv q t = .found r) ∨ ∃ b, search inv q t = .blocked b := by
  obtain ⟨res, n, d, eq⟩ := search_run inv q t
  cases res with
  | found r => exact .inl ⟨r, eq⟩
  | fin S B =>
    cases B with
    | some b => exact .inr ⟨b, eq⟩
    | none =>
      exfalso
      obtain ⟨start_in, closed, -, blocks⟩ := closed_of_fin d
      obtain ⟨r, rep⟩ := replay_of_answers ans
      obtain ⟨stem_nil, u, stem, ne, cycle⟩ := rep
      have whole : LayoutTrace inv t (r.stem ++ r.cycle) u := trace_append.mpr ⟨u, stem, cycle⟩
      rcases retained_or_obstructed closed (r.stem ++ r.cycle) start_in whole with keep | ⟨y, hy, ob⟩
      · obtain ⟨found, hf⟩ := complete_law inv q t r ⟨stem_nil, u, stem, ne, cycle⟩ keep
        rw [hf] at eq
        simp [RunEnd.outcome] at eq
      · exact blocks y hy ob rfl

/-! ## Agreement -/

theorem frontier_agree {a b : Inventory} {relevant : DeclId → Prop} (look : Lookups a b relevant) :
    ∀ {rs : Routes}, (∀ p ∈ rs, relevant p.1) → frontier a rs = frontier b rs := by
  intro rs
  induction rs with
  | nil =>
    intro _
    rfl
  | cons p rs ih =>
    intro h
    unfold frontier at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    obtain ⟨v, prev⟩ := p
    have hv : relevant v := h (v, prev) List.mem_cons_self
    simp only [dependencies, look.same v hv]

theorem saturate_agree {a b : Inventory} {relevant : DeclId → Prop} (look : Lookups a b relevant) :
    ∀ rs : Routes, (∀ p ∈ rs, relevant p.1) → (saturate a rs).val = (saturate b rs).val := by
  intro rs
  refine saturate.induct (inv := a)
    (motive := fun rs => (∀ p ∈ rs, relevant p.1) → (saturate a rs).val = (saturate b rs).val)
    ?_ ?_ rs
  · intro rs hn h
    have same := frontier_agree look h
    have hn' := hn
    rw [same] at hn'
    have ha : (saturate a rs).val = rs := by
      unfold saturate
      split
      · rfl
      · rename_i r hs
        cases hn.symm.trans hs
    have hb : (saturate b rs).val = rs := by
      unfold saturate
      split
      · rfl
      · rename_i r hs
        cases hn'.symm.trans hs
    rw [ha, hb]
  · intro rs r hs ih h
    have same := frontier_agree look h
    have hs' := hs
    rw [same] at hs'
    have new : relevant r.1 := by
      obtain ⟨⟨v, prev⟩, hv, hm⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hs)
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      exact look.closed v (h _ hv) w hw
    have ha : (saturate a rs).val = (saturate a (r :: rs)).val := by
      generalize e : saturate a (r :: rs) = out
      unfold saturate
      split
      · rename_i hn
        cases hn.symm.trans hs
      · rename_i r' hr
        cases hs.symm.trans hr
        subst e
        rfl
    have hb : (saturate b rs).val = (saturate b (r :: rs)).val := by
      generalize e : saturate b (r :: rs) = out
      unfold saturate
      split
      · rename_i hn
        cases hn.symm.trans hs'
      · rename_i r' hr
        cases hs'.symm.trans hr
        subst e
        rfl
    rw [ha, hb]
    apply ih
    intro p hp
    rcases List.mem_cons.mp hp with e | hp
    · rw [e]
      exact new
    · exact h p hp

theorem route_agree {a b : Inventory} {relevant : DeclId → Prop} (look : Lookups a b relevant)
    {x : DeclId} (hx : relevant x) (y : DeclId) : route a x y = route b x y := by
  unfold route
  rw [saturate_agree look [(x, [])] (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact hx)]

/-- `Agreement.fields`. -/
theorem fields_agree (a b : Inventory) (relevant : DeclId → Prop) (look : Lookups a b relevant)
    (i : DeclId) (hi : relevant i) (d : Decl) (hd : a.find? i = some d) (f : Field)
    (hf : f ∈ d.allFields) : fieldBlock a i f = fieldBlock b i f := by
  unfold fieldBlock
  congr 1
  apply Kernel.EntryChange.flatMap_agree
  intro u hu
  cases u with
  | named x ts cs fs =>
    have arc : Arc a i x := by
      unfold Arc dependencies
      rw [hd]
      exact List.mem_flatMap.mpr ⟨f, hf, List.mem_filterMap.mpr ⟨_, hu, rfl⟩⟩
    simp only [exclusions, route_agree look (look.closed i hi x arc)]
  | _ => rfl

theorem decision_agree {a b : Inventory} {t : Ty}
    (h : ∀ i ts cs fs, t = .named i ts cs fs → a.find? i = b.find? i ∧
      ∀ d, a.find? i = some d → ∀ f ∈ d.allFields, fieldBlock a i f = fieldBlock b i f)
    (j : Nat) : decision a t j = decision b t j := by
  cases t with
  | named i ts cs fs =>
    obtain ⟨hf, hb⟩ := h i ts cs fs rfl
    have row : rowOf a (.named i ts cs fs) = rowOf b (.named i ts cs fs) := by
      simp only [rowOf]
      rw [hf]
    cases hd : a.find? i with
    | none => rw [decision_missing hd, decision_missing (hf.symm.trans hd)]
    | some d =>
      cases hj : d.allFields[j]? with
      | none => rw [decision_short hd hj, decision_short (hf.symm.trans hd) hj]
      | some f =>
        by_cases cell : (rowOf a (.named i ts cs fs)).layout = .fieldsInSequence ∨
            (rowOf a (.named i ts cs fs)).layout = .tagThenPayloads
        · have cellb : (rowOf b (.named i ts cs fs)).layout = .fieldsInSequence ∨
              (rowOf b (.named i ts cs fs)).layout = .tagThenPayloads := by
            rw [← row]
            exact cell
          rw [decision_fields cell hd hj, decision_fields cellb (hf.symm.trans hd) hj,
            hb d hd f (List.mem_of_getElem? hj)]
        · have cellb : ¬ ((rowOf b (.named i ts cs fs)).layout = .fieldsInSequence ∨
              (rowOf b (.named i ts cs fs)).layout = .tagThenPayloads) := by
            rw [← row]
            exact cell
          rw [decision_off cell, decision_off cellb]
  | _ => rfl

/-- `Agreement.order`. -/
theorem order_agree (a b : Inventory) (t : Ty) (steps : layoutFieldSteps a t = layoutFieldSteps b t)
    (h : ∀ i ts cs fs, t = .named i ts cs fs → a.find? i = b.find? i ∧
      ∀ d, a.find? i = some d → ∀ f ∈ d.allFields, fieldBlock a i f = fieldBlock b i f) :
    edges a t = edges b t := by
  rw [successors, successors]
  unfold indexed
  rw [steps]
  apply List.map_congr_left
  rintro ⟨⟨u, nm⟩, i⟩ _
  dsimp only
  rw [decision_agree h i]

theorem explores_transfer {a b : Inventory} {q : Query} {t : Ty}
    (same : ∀ u, Reach (layoutStepTys a) t u → edges a u = edges b u) :
    ∀ {seen : List Ty} {blocked : Option Obstruction} {todo : List Frame} {res : RunEnd} {n : Nat},
      Explores a q t seen blocked todo res n →
      (∀ f ∈ todo, Reach (layoutStepTys a) t f.current) → Explores b q t seen blocked todo res n := by
  intro seen blocked todo res n d
  induction d with
  | nil seen blocked =>
    intro _
    exact .nil _ _
  | ret h =>
    intro _
    exact .ret h
  | @grow seen blocked frame tail res n h fresh _ ih =>
    intro reach
    have hx := reach frame List.mem_cons_self
    have sub := ih (by
      intro f hf
      rcases List.mem_append.mp hf with hc | ht
      · obtain ⟨edge, he, eq⟩ := List.mem_filterMap.mp hc
        cases edge with
        | error _ => simp at eq
        | ok s =>
          have ef := Option.some.inj eq
          subst ef
          obtain ⟨_, ⟨_, get⟩, _⟩ := ok_mem.mp he
          exact RootCycles.reach_trans hx (.step _ _ _ (step_mem get) (.refl _))
      · exact reach f (List.mem_cons_of_mem _ ht))
    rw [same _ hx] at sub
    exact .grow h fresh sub
  | pass h fresh _ ih =>
    intro reach
    exact .pass h fresh (ih fun f hf => reach f (List.mem_cons_of_mem _ hf))

/-- `Agreement.search_eq`. -/
theorem search_agree (a b : Inventory) (t : Ty)
    (same : ∀ u, Reach (layoutStepTys a) t u → edges a u = edges b u) (q : Query) :
    search a q t = search b q t := by
  obtain ⟨res, n, d, eq⟩ := search_run a q t
  have d' := explores_transfer same d (by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact .refl _)
  rw [eq]
  unfold search
  exact (walk_of d' _).symm

theorem agreement : Agreement := ⟨fields_agree, order_agree, search_agree⟩

theorem laws : Laws :=
  ⟨agreement, equality, successors, replay_law, projection_law, complete_law, excluded_law,
    exhaustive_law⟩

end Kernel.L3.LayoutSearch.CycleSearch

namespace Kernel
open L3

/-- #1563. The search is correct on every inventory. -/
theorem layoutSearchExact : LayoutSearchExact := L3.LayoutSearch.CycleSearch.laws

/-- The search's agreement clause, the first of the two #1558 takes. -/
theorem layoutSearchAgreement : L3.LayoutSearch.Agreement :=
  L3.LayoutSearch.CycleSearch.agreement

/-- `LayoutCycleDecides` from field retention. `layoutFieldsRetained_of`
(CycleFields.lean, #1562) proves retention from three proved premises;
#1043 applies it to them. -/
theorem layoutCycleDecides_of_fields (fields : LayoutFieldsRetained) : LayoutCycleDecides :=
  layoutCycleDecides_of fields layoutSearchExact

/-- `LayoutCyclesBelow` from field retention, as above, and reporting
(#1564), which `layoutReportsExact` proves (`layoutCyclesBelow_of_fields`). -/
theorem layoutCyclesBelow_of_parts (fields : LayoutFieldsRetained) (reports : LayoutReportsExact) :
    LayoutCyclesBelow :=
  layoutCyclesBelow_of fields layoutSearchExact reports

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.L3.LayoutSearch.CycleSearch
theorem head_mem {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_head? h
end Kernel.L3.LayoutSearch.CycleSearch
