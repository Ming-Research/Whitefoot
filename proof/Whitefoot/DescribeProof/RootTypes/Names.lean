module

public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.RootTypes.Typed
public import Whitefoot.SourceRootTypes

/-!
# The walks of a statement, in a state whose roots have the source's types (#2031)

`walk_typed` takes what a walk reads names and types by (`WalkTypes`) and the
types of the roots of those names (`Rooted`). Here both come from the point:
each name in scope is a binding of the function (`scope_root`), a held value's
name has no referent the code knows (`held_referent`), and in an atomic
statement's guard the statement's bindings are the newest names (`scope_inner`).
So `row_typed` says of each walk `rowReads` lists that its value has the type
the reading gives, where the roots have the source's types (`RootsTyped`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend

/-! ## Positions -/

theorem zip_get {α : Type} {l : List α} {i : Nat} {a : α} (h : (i, a) ∈ (List.range l.length).zip l) :
    l[i]? = some a := by
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_range] at e
  cases e
  exact List.getElem?_eq_getElem _

theorem zip_mem {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (i, a) ∈ (List.range l.length).zip l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have bound : i < ((List.range l.length).zip l).length := by simpa using hi
  have mem := List.getElem_mem bound
  rwa [List.getElem_zip, List.getElem_range] at mem

theorem position_inv {n : Nat} {ss : List Tree} {b x : SPos} (h : x ∈ positionsIn (n + 1) ss b) :
    ∃ i s, ss[i]? = some s ∧ (x = b ++ [i] ∨
      ∃ k blk, (blocksOf s)[k]? = some blk ∧ x ∈ positionsIn n blk (b ++ [i, k])) := by
  simp only [positionsIn, List.mem_flatMap] at h
  obtain ⟨⟨i, s⟩, hi, h⟩ := h
  refine ⟨i, s, zip_get hi, ?_⟩
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · obtain ⟨⟨k, blk⟩, hk, h⟩ := List.mem_flatMap.1 h
    refine .inr ⟨k, blk, zip_get hk, ?_⟩
    have assoc : b ++ [i] ++ [k] = b ++ [i, k] := List.append_assoc b [i] [k]
    rw [← assoc]
    exact h

theorem position_here {n : Nat} {ss : List Tree} {b : SPos} {i : Nat} {s : Tree} (h : ss[i]? = some s) :
    b ++ [i] ∈ positionsIn (n + 1) ss b := by
  simp only [positionsIn, List.mem_flatMap]
  exact ⟨(i, s), zip_mem h, List.mem_cons_self⟩

theorem position_in {n : Nat} {ss : List Tree} {b x : SPos} {i k : Nat} {s : Tree} {blk : List Tree}
    (h : ss[i]? = some s) (hk : (blocksOf s)[k]? = some blk) (hx : x ∈ positionsIn n blk (b ++ [i, k])) :
    x ∈ positionsIn (n + 1) ss b := by
  simp only [positionsIn, List.mem_flatMap]
  refine ⟨(i, s), zip_mem h, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(k, blk), zip_mem hk, ?_⟩)⟩
  have assoc : b ++ [i] ++ [k] = b ++ [i, k] := List.append_assoc b [i] [k]
  rw [← assoc] at hx
  exact hx

/-! ## The bindings in scope -/

/-- The statement at a position introduces a name with the root it stands
for. -/
def Introduces (s : Tree) (pos : SPos) (e : String × String) : Prop :=
  (e.1 ∈ bindsAfter s ∧ e.2 = binderName e.1 pos) ∨
    ∃ k, k < (blocksOf s).length ∧ e.1 ∈ bindsIn s k ∧ e.2 = binderName e.1 (pos ++ [k])

theorem lets_from : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)) (e : String × String),
    e ∈ letsBefore ss b j i env →
      e ∈ env ∨ ∃ n s, ss[n]? = some s ∧ e.1 ∈ bindsAfter s ∧ e.2 = binderName e.1 (b ++ [j + n])
  | [], _, _, _, _, _, h => .inl (by simpa only [letsBefore] using h)
  | s :: rest, b, j, i, env, e, h => by
    simp only [letsBefore] at h
    split at h
    · rcases lets_from rest b (j + 1) i _ e h with h | ⟨n, s', hs, hb, hr⟩
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨0, s, rfl, List.mem_reverse.1 hx, rfl⟩
        · exact .inl h
      · refine .inr ⟨n + 1, s', by simpa using hs, hb, ?_⟩
        rw [hr, show j + 1 + n = j + (n + 1) by omega]
    · exact .inl h

theorem lets_zero (ss : List Tree) (b : SPos) (env : List (String × String)) : letsBefore ss b 0 0 env = env := by
  cases ss <;> simp [letsBefore]

/-- Each name in scope at a position is of the outer scope, or one a statement
at a position introduces. -/
theorem scope_from : ∀ (n : Nat) (ss : List Tree) (b r : SPos) (env : List (String × String)),
    b ++ r ∈ positionsIn n ss b → ∀ e ∈ scopeIn (fun _ _ => []) ss b r env, e ∈ env ∨
      ∃ p s, b ++ p ∈ positionsIn n ss b ∧ stmtAt ss p = some s ∧ Introduces s (b ++ p) e
  | 0, _, _, _, _, h => by simp [positionsIn] at h
  | n + 1, ss, b, r, env, h => by
    intro e he
    have lets : ∀ i, e ∈ letsBefore ss b 0 i env → e ∈ env ∨
        ∃ p s, b ++ p ∈ positionsIn (n + 1) ss b ∧ stmtAt ss p = some s ∧ Introduces s (b ++ p) e := fun i he => by
      rcases lets_from ss b 0 i env e he with h | ⟨m, s, hs, hb, hr⟩
      · exact .inl h
      · exact .inr ⟨[m], s, position_here hs, hs, .inl ⟨hb, by rw [hr, Nat.zero_add]⟩⟩
    obtain ⟨i, s, hs, h | ⟨k, blk, hk, h⟩⟩ := position_inv h
    · have h : r = [i] := List.append_cancel_left h
      subst h
      simp only [scopeIn] at he
      exact lets i he
    · obtain ⟨j, t, shape⟩ := Formed.positionsIn_mem n blk _ _ h
      rw [List.append_assoc] at shape
      have shape : r = i :: k :: j :: t := List.append_cancel_left shape
      subst shape
      simp only [scopeIn, hs, hk] at he
      have assoc : ∀ l : SPos, b ++ [i, k] ++ l = b ++ i :: k :: l := fun l => List.append_assoc b [i, k] l
      rcases scope_from n blk (b ++ [i, k]) (j :: t) _ (by rw [assoc]; exact h) e he with he | ⟨p, s', hp, hs', hi⟩
      · rcases List.mem_append.1 he with he | he
        · unfold boundIn at he
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          refine .inr ⟨[i], s, position_here hs, hs, .inr ⟨k, ?_, List.mem_reverse.1 hx, ?_⟩⟩
          · exact (List.getElem?_eq_some_iff.1 hk).1
          · show binderName x (b ++ [i, k]) = binderName x (b ++ [i] ++ [k])
            rw [List.append_assoc] <;> rfl
        · exact lets i (by simpa using he)
      · rw [assoc] at hp hi
        refine .inr ⟨i :: k :: p, s', ?_, ?_, hi⟩
        · exact position_in hs hk hp
        · simp only [stmtAt, hs, hk]
          exact hs'

variable {f : SourceFn} {q pos : SPos}

theorem introduced_root {s : Tree} {e : String × String} (here : pos ∈ fnPositions f)
    (hs : stmtAt f.body pos = some s) (h : Introduces s pos e) : e.2 ∈ bindingRoots f := by
  unfold bindingRoots
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨pos, here, ?_⟩)
  simp only [hs]
  rcases h with ⟨hb, hr⟩ | ⟨k, lt, hb, hr⟩
  · rw [hr]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hb, rfl⟩))
  · rw [hr]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨k, List.mem_range.2 lt, List.mem_map.2 ⟨_, hb, rfl⟩⟩))

/-- A name in scope at a position of a function stands for one of its
bindings. -/
theorem scope_root (here : q ∈ fnPositions f) {x r : String} (h : (scopeAt f q).lookup x = some r) :
    r ∈ bindingRoots f := by
  have mem := StateProof.mem_of_lookup _ h
  unfold scopeAt at mem
  rcases scope_from (Tree.sizeList f.body) f.body [] q _ here (x, r) mem with h | ⟨p, s, hp, hs, hi⟩
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    cases e
    exact List.mem_append_left _ (List.mem_reverse.1 hp)
  · exact introduced_root (e := (x, r)) hp hs hi

/-- The scope at the first statement of a statement's block 0 has what the
statement binds there onto its own. -/
theorem scope_inner : ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)) {s : Tree}
    {blk : List Tree}, stmtAt ss pos = some s → (blocksOf s)[0]? = some blk →
    scopeIn (fun _ _ => []) ss b (pos ++ [0, 0]) env =
      boundIn s 0 (b ++ pos ++ [0]) ++ scopeIn (fun _ _ => []) ss b pos env
  | [], _, _, _, _, _, h, _ => by simp [stmtAt] at h
  | [i], ss, b, env, s, blk, h, hb => by
    have h : ss[i]? = some s := h
    have shape : b ++ [i] ++ [0] = b ++ [i, 0] := List.append_assoc b [i] [0]
    show scopeIn _ ss b [i, 0, 0] env = _
    rw [shape]
    simp only [scopeIn, h, hb, lets_zero, List.nil_append]
  | i :: k :: rest, ss, b, env, s, blk, h, hb => by
    simp only [stmtAt] at h
    split at h
    · next s0 hs =>
      split at h
      · next blk0 hk =>
        have shape : b ++ i :: k :: rest = b ++ [i, k] ++ rest := (List.append_assoc b [i, k] rest).symm
        show scopeIn _ ss b (i :: k :: (rest ++ [0, 0])) env = _
        rw [shape]
        simp only [scopeIn, hs, hk]
        exact scope_inner rest blk0 (b ++ [i, k]) _ h hb
      · cases h
    · cases h

/-! ## The words of a function -/

/-- No word a function binds a name by starts with `#`, as the names of held
values do. -/
structure Words (f : SourceFn) : Prop where
  refs : ∀ x ∈ f.refParams, x.toList.head? ≠ some '#'
  body : ∀ s ∈ f.body, Each Fit s
  params : ∀ x ∈ f.refParams, x ∈ f.params

theorem first_word {ks : List Tree} {t : Tok} (h : firstLeaf? ks = some t) : Tree.leaf t ∈ ks := by
  unfold firstLeaf? at h
  split at h
  · cases h
    exact List.mem_cons_self
  · cases h

theorem words {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) : Words f := by
  refine ⟨?_, fun s hs => (body_derived reads hf s hs).imp fun _ h => h.fit, ?_⟩
  rotate_left
  · obtain ⟨d, rfl, _⟩ := decl_derived reads hf
    intro x h
    obtain ⟨p, hp, h⟩ := List.mem_filterMap.1 h
    split at h
    · exact List.mem_filterMap.2 ⟨p, hp, h⟩
    · cases h
  obtain ⟨d, rfl, derived⟩ := decl_derived reads hf
  have fit : Each Fit d := derived.imp fun _ h => h.fit
  intro x hx
  obtain ⟨p, hp, hx⟩ := List.mem_filterMap.1 hx
  split at hx
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    split at hp
    · next pl found =>
      exact (((fit.kid (List.mem_of_find?_eq_some found)).kid (List.mem_filter.1 hp).1).kid (first_word ht)).self
    · cases hp
  · cases hx

theorem Words.stmt (W : Words f) {s : Tree} (h : stmtAt f.body pos = some s) : Each Fit s.stmt :=
  down_stmt (each_down Fit) (down_stmtAt (each_down Fit) W.body h)

theorem target_word {s : Tree} (fit : Each Fit s.stmt) : ∀ p ∈ atomicTargets s, p.1.toList.head? ≠ some '#' := by
  intro p hp
  unfold atomicTargets at hp
  dsimp only at hp
  obtain ⟨i, _, h⟩ := List.mem_filterMap.1 hp
  split at h
  · next x eq amp t more hd =>
    split at h
    · cases h
      have mem : Tree.leaf x ∈ s.stmt.kids := List.mem_of_mem_drop (i := i) (by rw [hd]; exact List.mem_cons_self)
      exact (fit.kid mem).self
    · cases h
  · cases h

theorem binder_word {arm : Tree} (fit : Each Fit arm) : ∀ p ∈ armBinders arm, p.2.toList.head? ≠ some '#' := by
  intro p hp
  unfold armBinders at hp
  split at hp
  · next fl found =>
    obtain ⟨fb, hb, h⟩ := List.mem_filterMap.1 hp
    split at h
    · next a k b hk =>
      cases h
      have mem : Tree.leaf b ∈ fb.kids := by
        rw [hk]
        simp
      exact (((fit.kid (List.mem_of_find?_eq_some found)).kid (List.mem_filter.1 hb).1).kid mem).self
    · cases h
  · cases hp

/-- A binding's root starts as its name does. -/
theorem binder_head {x : String} (h : (binderName x pos).toList.head? = some '#') : x.toList.head? = some '#' := by
  unfold binderName at h
  rw [String.toList_append, String.toList_append] at h
  cases hx : x.toList with
  | nil =>
    rw [hx, show "@".toList = ['@'] by decide] at h
    exact absurd h (by simp)
  | cons c l =>
    rw [hx] at h
    exact h

/-! ## What a reference binding is made from -/

theorem guarded {p : Prop} [Decidable p] {α : Type} {k : Unit → Option α} {v : α}
    (h : ((guard p : Option Unit) >>= k) = some v) : p ∧ k () = some v := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp] using h⟩
  · have e : (guard p : Option Unit) = none := by
      unfold guard
      rw [ite_eq_right hp] <;> rfl
    rw [e] at h
    have h : (none : Option α) = some v := h
    cases h

/-- The `let` that makes the binding `r` a reference to the place `p`. -/
def FromLet (s : Tree) (pos : SPos) (r : String) (p : Tree) : Prop :=
  s.prod = "let_stmt" ∧ ∃ w x rest rhs e ak, s.kids = w :: .leaf x :: rest ∧ binderName x.text pos = r ∧
    s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs ∧ rhs.kids.find? (·.prod == "expr") = some e ∧
      e.kids = [.node "atom" ak] ∧ referredPlace? (.node "atom" ak) = some p

/-- The arm whose binder `r` refers to a payload, by the step `payload`, of the
place `p`. -/
def FromArm (s : Tree) (pos : SPos) (r : String) (p : Tree) (payload : SPath) : Prop :=
  ∃ e k a v field b, ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e ∧
    scrutineeThrough? e = some p ∧ (a, k) ∈ (armsOf s).zipIdx ∧ firstLeaf? a.kids = some v ∧
      (field, b) ∈ armBinders a ∧ binderName b (pos ++ [k]) = r ∧ payload = [.payload v.text field]

theorem source_of {positions : List SPos} {r : String} {p : Tree} {payload : SPath}
    (h : referenceSource f positions r = some (pos, p, payload)) :
    pos ∈ positions ∧ ∃ s, stmtAt f.body pos = some s ∧
      (FromLet s.stmt pos r p ∧ payload = [] ∨ FromArm s.stmt pos r p payload) := by
  unfold referenceSource at h
  obtain ⟨at_, mem, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  rcases Growing.orElse_cases h with h | h
  · obtain ⟨is, h⟩ := guarded h
    split at h
    · next w x rest hk =>
      obtain ⟨same, h⟩ := guarded h
      obtain ⟨rhs, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next ak h3 =>
        obtain ⟨p', h4, e'⟩ := Option.map_eq_some_iff.1 h
        cases e'
        exact ⟨mem, s, hs, .inl ⟨⟨eq_of_beq is, w, x, rest, rhs, e, ak, hk, eq_of_beq same, h1, h2, h3, h4⟩, rfl⟩⟩
      · cases h
    · cases h
  · obtain ⟨e, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p', h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨a, k⟩, hm, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨v, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨field, b⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
    have h := Option.some.inj h
    cases h
    exact ⟨mem, s, hs, .inr ⟨e, k, a, v, field, b, h1, h2, hm, h3, List.mem_of_find?_eq_some h4,
      eq_of_beq (by have is := List.find?_some h4; exact is), rfl⟩⟩

theorem arms_fit {s : Tree} (fit : Each Fit s.stmt) : ∀ a ∈ armsOf s, Each Fit a := by
  intro a ha
  unfold armsOf at ha
  have ha := (List.mem_filter.1 ha).1
  cases hv : valueForm? s.stmt with
  | none =>
    rw [hv] at ha
    exact fit.kid ha
  | some v =>
    rw [hv] at ha
    unfold valueForm? at hv
    split at hv
    · exact (fit.kid (List.mem_of_find?_eq_some hv)).kid ha
    · cases hv

theorem held_source (W : Words f) {r : String} (hr : r.toList.head? = some '#') (positions : List SPos) :
    referenceSource f positions r = none := by
  cases h : referenceSource f positions r with
  | none => rfl
  | some v =>
    obtain ⟨at_, p, payload⟩ := v
    obtain ⟨_, s, hs, h⟩ := source_of h
    have fit := W.stmt hs
    rcases h with ⟨⟨_, w, x, rest, _, _, _, hk, same, _⟩, _⟩ | ⟨_, k, a, _, _, b, _, _, ha, _, hb, same, _⟩
    · rw [← same] at hr
      have mem : Tree.leaf x ∈ s.stmt.kids := by
        rw [hk]
        simp
      exact absurd (binder_head hr) (fit.kid mem).self
    · rw [← same] at hr
      have mem : a ∈ armsOf s.stmt := by
        obtain ⟨n, hn, e⟩ := List.getElem_of_mem ha
        rw [List.getElem_zipIdx] at e
        cases e
        exact List.getElem_mem _
      exact absurd (binder_head hr) (binder_word (arms_fit (down_stmt (each_down Fit) fit) a mem) (_, b) hb)

theorem held_static (W : Words f) {r : String} (hr : r.toList.head? = some '#') : (staticRefs f q).lookup r = none := by
  cases h : (staticRefs f q).lookup r with
  | none => rfl
  | some u =>
    have mem := StateProof.mem_of_lookup _ h
    unfold staticRefs at mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
      cases e
      exact absurd hr (W.refs _ hx)
    · obtain ⟨at_, _, mem⟩ := List.mem_flatMap.1 mem
      split at mem
      · next s hs =>
        split at mem
        · obtain ⟨⟨x, t⟩, hx, e⟩ := List.mem_map.1 mem
          cases e
          exact absurd (binder_head hr) (target_word (W.stmt hs) (x, t) hx)
        · cases mem
      · cases mem

/-- The code knows no referent of a held value's binding. -/
theorem held_referent (W : Words f) {r : String} (hr : r.toList.head? = some '#') : referentAt f q r = none := by
  have within : ∀ n, referentWithin f (fnPositions f) n q r = none := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      unfold referentWithin
      rw [held_static W hr, held_source W hr]
      cases rebindsRoot f (fnPositions f) r <;> rfl
  unfold referentAt referentPlaceAt
  rw [within] <;> rfl

/-- A binding's root ends with its position, so it is no constant's. -/
theorem binder_no_constant (x : String) (pos : SPos) : constantOfRoot (binderName x pos) = none := by
  obtain ⟨u, eq⟩ := position_closed pos
  refine constantOfRoot_last (front := (x ++ "@").toList ++ u) (last := ']') ?_ (by decide)
  unfold binderName
  rw [String.toList_append, eq, List.append_assoc]

theorem binder_not_constant {x c : String} {pos : SPos} (same : binderName x pos = State.constRootName c) : False := by
  have off := binder_no_constant x pos
  rw [same, constantOfRoot_name] at off
  cases off

/-- The code knows no referent of a constant's root that no binding has. -/
theorem constant_referent (W : Words f) {c : String} (free : State.constRootName c ∉ bindingRoots f) :
    referentAt f q (State.constRootName c) = none := by
  have source : ∀ positions, referenceSource f positions (State.constRootName c) = none := by
    intro positions
    cases h : referenceSource f positions (State.constRootName c) with
    | none => rfl
    | some v =>
      obtain ⟨at_, p, payload⟩ := v
      obtain ⟨_, s, hs, h⟩ := source_of h
      rcases h with ⟨⟨_, w, x, rest, _, _, _, hk, same, _⟩, _⟩ | ⟨_, k, a, _, _, b, _, _, ha, _, hb, same, _⟩
      · exact (binder_not_constant same).elim
      · exact (binder_not_constant same).elim
  have static_ : (staticRefs f q).lookup (State.constRootName c) = none := by
    cases h : (staticRefs f q).lookup (State.constRootName c) with
    | none => rfl
    | some u =>
      have mem := StateProof.mem_of_lookup _ h
      unfold staticRefs at mem
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
        have same := (Prod.mk.inj e).1
        exact absurd (List.mem_append_left _ (same ▸ W.params x hx)) free
      · obtain ⟨at_, _, mem⟩ := List.mem_flatMap.1 mem
        split at mem
        · split at mem
          · obtain ⟨⟨x, t⟩, _, e⟩ := List.mem_map.1 mem
            exact (binder_not_constant (Prod.mk.inj e).1).elim
          · cases mem
        · cases mem
  have within : ∀ n, referentWithin f (fnPositions f) n q (State.constRootName c) = none := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      unfold referentWithin
      rw [static_, source]
      cases rebindsRoot f (fnPositions f) (State.constRootName c) <;> rfl
  unfold referentAt referentPlaceAt
  rw [within] <;> rfl

theorem constant_free {σ : StateSetting} {prm : RowParams} {src : Source} {c : String}
    (used : usesConstant σ prm src f c = true) : State.constRootName c ∉ bindingRoots f :=
  of_decide_eq_true (usesConstant_known used).2.1

/-! ## The walks -/

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {m : PartMove} {rd : ActReads σ} {st : State σ}

mutual
/-- With no held value a tree is the source's own. -/
theorem written_none (none_ : m.held = []) : ∀ t : Tree, m.written t = t
  | .leaf t => written_leaf t
  | .node p ks => by
    cases whole : movedWhole? p ks with
    | some x => exact written_unheld whole (by rw [none_]; rfl)
    | none =>
      by_cases callee : p = "callee"
      · subst callee
        exact written_callee ks
      · rw [written_kept whole callee, written_all_none none_ ks]

theorem written_all_none (none_ : m.held = []) : ∀ ks : List Tree, ks.map m.written = ks
  | [] => rfl
  | k :: ks => by rw [List.map_cons, written_none none_ k, written_all_none none_ ks]
end

/-- What the source says of a part move's held values: each is an atom, which
the reading types where it is read; and a moved part has the type it has as a
place that is read. -/
structure HeldRead (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (m : PartMove) : Prop where
  atoms : HeldAtoms m.held
  typed : ∀ x ∈ m.held, (q, atomExpr (heldAtom x.2)) ∈ typedExprs f
  same : ∀ x a, m.held.lookup x = some a → (q, atomExpr a) ∈ typedExprs f →
    sp.exprTy f q (atomExpr a) = sp.exprTy f q (atomExpr (heldAtom a))

/-- What the source says of a part move's held values at a state: as `HeldRead`,
but that no slot of theirs has a version where a moved part's type as a place
is not known. A first row forms the slots from the places it reads, so a state
that has one is of a move whose parts have types (`MovesParts`). -/
structure HeldAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (q : SPos)
    (m : PartMove) (st : State σ) : Prop where
  atoms : HeldAtoms m.held
  typed : ∀ x ∈ m.held, (q, atomExpr (heldAtom x.2)) ∈ typedExprs f
  same : HeldRead prm sp src f q m ∨ ∀ x ∈ m.held, st.rootVer (binderName x.1 q) = none

/-- The roots of the names of a walk have the types `B` gives the names: a
binding's or its referent's by the source, and a slot's where it has a
version. -/
theorem rooted_by (W : Words f) (here : q ∈ fnPositions f) {phase : Nat}
    (roots : RootsTyped prm sp src f rootTy q phase st) (atoms : HeldAtoms m.held) {B : String → Option σ.Ty}
    (free : ∀ x, m.held.lookup x = none → B x = rootTy (sourceRoot f q x))
    (slots : ∀ x a, m.held.lookup x = some a → ∀ ver ty, st.rootVer (binderName x q) = some ver →
      st.tyOf ver = some ty → B x = some ty)
    (names : ∀ x, rd.names.lookup x = (m.names q ++ scopeAt f q).lookup x) (refers : rd.referent = referentAt f q)
    (constants : rd.constant = usesConstant σ prm src f) : Rooted rd B st := by
  intro x r base
  rcases ActReads.base_cases base with hx | ⟨none_, used, rfl⟩
  rotate_left
  · rw [constants] at used
    have apart := constant_free used
    rw [names, lookup_append] at none_
    unfold PartMove.names at none_
    rw [lookup_names] at none_
    cases held : m.held.lookup x with
    | some a =>
      rw [held] at none_
      cases none_
    | none =>
      rw [held] at none_
      have none_ : (scopeAt f q).lookup x = none := none_
      rw [free x held, sourceRoot_constant none_]
      refine ⟨fun ty ht => ?_, fun u hu => ?_⟩
      · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
        rw [← roots.constants x used ver hv]
        exact ht
      · rw [refers, constant_referent W apart] at hu
        cases hu
  rw [names, lookup_append] at hx
  unfold PartMove.names at hx
  rw [lookup_names] at hx
  cases held : m.held.lookup x with
  | some a =>
    rw [held] at hx
    have hx : r = binderName x q := (Option.some.inj hx).symm
    subst hx
    have mem : (x, a) ∈ m.held := StateProof.mem_of_lookup _ held
    refine ⟨fun ty ht => ?_, fun u hu => ?_⟩
    · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
      exact slots x a held ver ty hv ht
    · have word : (binderName x q).toList.head? = some '#' := by
        have head : x.toList.head? = some '#' := (atoms (x, a) mem).1
        unfold binderName
        rw [String.toList_append, String.toList_append]
        cases hl : x.toList with
        | nil =>
          rw [hl] at head
          cases head
        | cons c l =>
          rw [hl] at head
          exact head
      rw [refers, held_referent W word] at hu
      cases hu
  | none =>
    rw [held] at hx
    have hx : (scopeAt f q).lookup x = some r := hx
    have bound := scope_root here hx
    rw [free x held, sourceRoot_scope hx]
    refine ⟨fun ty ht => ?_, fun u hu ty ht => ?_⟩
    · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
      rw [← roots.bindings r bound ver hv]
      exact ht
    · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
      rw [refers] at hu
      rw [← roots.referents r bound u (.inr hu) ver hv]
      exact ht

/-- The roots of the names of a walk over held values, or of a statement's own
trees, have the types of the names. -/
theorem rooted_names (W : Words f) (here : q ∈ fnPositions f) {phase : Nat}
    (roots : RootsTyped prm sp src f rootTy q phase st) (H : HeldRead prm sp src f q m)
    (is : m ∈ heldMoves prm src f q phase ∨ m.held = [])
    (names : ∀ x, rd.names.lookup x = (m.names q ++ scopeAt f q).lookup x) (refers : rd.referent = referentAt f q)
    (constants : rd.constant = usesConstant σ prm src f) : Rooted rd (nameTy sp f q m rootTy) st := by
  refine rooted_by W here roots H.atoms (fun _ h => nameTy_scope h) (fun x a held ver ty hv ht => ?_) names refers
    constants
  have mem : (x, a) ∈ m.held := StateProof.mem_of_lookup _ held
  have of : nameTy sp f q m rootTy x = operandTy sp f q (heldAtom a) := by
    unfold nameTy
    rw [held]
  rcases is with is | none_
  · rw [of, ← roots.held m is (x, a) mem (H.typed (x, a) mem) ver hv]
    exact ht
  · rw [none_] at mem
    cases mem

/-- The blocks of an atomic statement: its one. -/
theorem atomic_block {s : Tree} (is : s.stmt.prod = "atomic_stmt") : ∃ blk, (blocksOf s)[0]? = some blk := by
  refine ⟨(bracedBlocks s.stmt.kids).headD [], ?_⟩
  simp [blocksOf, valueForm?, formBlocks, is]

/-- The atomic statement a tree wraps binds in its block what the tree does. -/
theorem bound_atomic {s : Tree} (is : s.stmt.prod = "atomic_stmt") (blk : SPos) :
    boundIn s.stmt 0 blk = boundIn s 0 blk := by
  have same : s.stmt.stmt = s.stmt := by
    generalize s.stmt = t at is ⊢
    unfold Tree.stmt
    split
    · exact absurd is (show ("stmt" : String) ≠ "atomic_stmt" by decide)
    · rfl
  unfold boundIn bindsIn
  dsimp only
  rw [same]

/-- The scope of an atomic statement's guard is its bindings onto the
statement's. -/
theorem guard_scope {s : Tree} (hs : stmtAt f.body pos = some s) (is : s.stmt.prod = "atomic_stmt") :
    scopeAt f (pos ++ [0, 0]) = boundIn s.stmt 0 (pos ++ [0]) ++ scopeAt f pos := by
  obtain ⟨blk, hb⟩ := atomic_block is
  rw [bound_atomic is]
  unfold scopeAt
  rw [scope_inner pos f.body [] _ hs hb] <;> rfl

theorem rooted_guard (W : Words f) (here : pos ∈ fnPositions f) {phase : Nat} (roots : RootsTyped prm sp src f rootTy pos phase st)
    {s : Tree} (hs : stmtAt f.body pos = some s) (is : s.stmt.prod = "atomic_stmt") (none_ : m.held = [])
    (names : rd.names = boundIn s.stmt 0 (pos ++ [0]) ++ scopeAt f pos)
    (refers : rd.referent = fun r => if (boundIn s.stmt 0 (pos ++ [0])).any (·.2 == r) then
      some (referentName r) else referentAt f pos r)
    (constants : rd.constant = usesConstant σ prm src f) :
    Rooted rd (nameTy sp f (pos ++ [0, 0]) m rootTy) st := by
  intro y r base
  rcases ActReads.base_cases base with hy | ⟨none_, used, rfl⟩
  rotate_left
  · rw [constants] at used
    have apart := constant_free used
    rw [names] at none_
    rw [nameTy_scope (by rw [none_]; rfl), sourceRoot_constant (by rw [guard_scope hs is]; exact none_), refers]
    refine ⟨fun ty ht => ?_, fun u hu => ?_⟩
    · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
      rw [← roots.constants y used ver hv]
      exact ht
    · dsimp only at hu
      split at hu
      · next has =>
        obtain ⟨e, mem, same⟩ := List.any_eq_true.1 has
        unfold boundIn at mem
        obtain ⟨x, _, shape⟩ := List.mem_map.1 mem
        rw [← (Prod.mk.inj shape).2] at same
        exact (binder_not_constant (eq_of_beq same)).elim
      · rw [constant_referent W apart] at hu
        cases hu
  rw [names] at hy
  have bound : r ∈ bindingRoots f := by
    rw [lookup_append] at hy
    cases e : (boundIn s.stmt 0 (pos ++ [0])).lookup y with
    | some r' =>
      rw [e] at hy
      have same : r' = r := Option.some.inj hy
      rw [same, bound_atomic is] at e
      have mem := mem_of_lookup _ e
      unfold boundIn at mem
      obtain ⟨x, hx, shape⟩ := List.mem_map.1 mem
      obtain ⟨blk, hb⟩ := atomic_block is
      rw [← (Prod.mk.inj shape).2]
      exact introduced_root (e := (x, binderName x (pos ++ [0]))) here hs
        (.inr ⟨0, (List.getElem?_eq_some_iff.1 hb).1, List.mem_reverse.1 hx, rfl⟩)
    | none =>
      rw [e] at hy
      exact scope_root here hy
  rw [nameTy_scope (by rw [none_]; rfl), sourceRoot_scope (by rw [guard_scope hs is]; exact hy), refers]
  refine ⟨fun ty ht => ?_, fun u hu ty ht => ?_⟩
  · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
    rw [← roots.bindings r bound ver hv]
    exact ht
  · obtain ⟨ver, hv, ht⟩ := rootTyOf_ver ht
    dsimp only at hu
    split at hu
    · rw [← roots.referents r bound u (.inl (Option.some.inj hu).symm) ver hv]
      exact ht
    · rw [← roots.referents r bound u (.inr hu) ver hv]
      exact ht

/-- What each walk of a statement at a point of the symbolic code reads names and
types by, and the types the roots of its names have, where the roots have the
source's types. -/
theorem row_walks (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pt : SourcePt} {tree : Tree} {fuel : Nat}
    {w : Tree → Tree} (mem : (tree, rd, fuel, q, w) ∈ rowReads prm sp src f pt)
    (held : ∀ m ∈ heldMoves prm src f pt.pos (SPt.of pt).phase, HeldAt prm sp src f pt.pos m st)
    (roots : RootsTyped prm sp src f rootTy pt.pos (SPt.of pt).phase st) :
    ∃ (m : PartMove) (B : String → Option σ.Ty), w = m.written ∧ WalkTypes prm sp src f q m rd rootTy B ∧
      Rooted rd B st := by
  have W := words reads hf
  unfold rowReads at mem
  split at mem
  · cases mem
  · next s0 hs =>
    have here : pt.pos ∈ fnPositions f := mem_bodyPositions hs
    dsimp only at mem
    have plain : HeldRead prm sp src f pt.pos ⟨[], [], s0⟩ :=
      ⟨.nil, fun _ h => (by simp at h), fun _ _ h => (by simp at h)⟩
    have own : ∀ e, (PartMove.mk [] [] s0).written e = e := written_none rfl
    rcases List.mem_cons.1 mem with mem | mem
    · cases mem
      exact ⟨⟨[], [], s0⟩, _, funext fun e => (own e).symm, WalkReads.types
        ⟨fun _ => rfl, fun e => (congrArg (sp.exprTy f _) (own e)).symm, rfl, rfl, plain.atoms, plain.same⟩,
        rooted_names W here roots plain (.inr rfl) (fun _ => rfl) rfl rfl⟩
    · rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨m, hm, e⟩ := List.mem_map.1 mem
        cases e
        obtain ⟨atoms, _, H | none_⟩ := held m hm
        · exact ⟨m, _, rfl, WalkReads.types ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, H.atoms, H.same⟩,
            rooted_names W here roots H (.inl hm) (fun _ => rfl) rfl rfl⟩
        · let B : String → Option σ.Ty := fun x =>
            match m.held.lookup x with
            | some _ => none
            | none => rootTy (sourceRoot f pt.pos x)
          have free : ∀ x, m.held.lookup x = none → B x = rootTy (sourceRoot f pt.pos x) := fun x hx => by
            simp only [B, hx]
          have untyped : ∀ x a, m.held.lookup x = some a → B x = none := fun x a hx => by simp only [B, hx]
          exact ⟨m, B, rfl,
            ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, atoms, free, fun x a hx _ t ht => by
              rw [untyped x a hx] at ht
              cases ht⟩,
            rooted_by W here roots atoms free (fun x a hx ver ty hv _ => by
              have gone := none_ (x, a) (StateProof.mem_of_lookup _ hx)
              rw [gone] at hv
              cases hv) (fun _ => rfl) rfl rfl⟩
      · split at mem
        · next guard =>
          have is : s0.stmt.prod = "atomic_stmt" := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
          cases List.mem_singleton.1 mem
          refine ⟨⟨[], [], s0⟩, _, funext fun e => (own e).symm, WalkReads.types
            ⟨fun z => ?_, fun e => (congrArg (sp.exprTy f _) (own e)).symm, rfl, rfl, plain.atoms,
              fun _ _ h => (by simp at h)⟩, rooted_guard W here roots hs is rfl rfl rfl rfl⟩
          rw [guard_scope hs is] <;> rfl
        · cases mem

/-- The reading gives the expression of each walk of a statement at a point of
the symbolic code a type, and the walk's acts leave its name a value of that
type, where the roots have the source's types. -/
theorem row_typed (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (map : MapRead prm sp src f rootTy pageTy) {pt : SourcePt} {tree : Tree} {fuel : Nat} {w : Tree → Tree}
    (mem : (tree, rd, fuel, q, w) ∈ rowReads prm sp src f pt)
    (held : ∀ m ∈ heldMoves prm src f pt.pos (SPt.of pt).phase, HeldAt prm sp src f pt.pos m st)
    (roots : RootsTyped prm sp src f rootTy pt.pos (SPt.of pt).phase st) (wf : WF st) {e : Tree}
    (typed : (q, w e) ∈ typedExprs f) {fuel' : Nat} {name x : String} {acts : List (Act σ)}
    (h : exprActs prm sp src rd σ.truth fuel' name e = some (acts, x)) (formed : st.actsFormed acts = true) :
    ∃ t, rd.exprTy e = some t ∧ (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some t := by
  obtain ⟨m, B, rfl, walk, rooted⟩ := row_walks reads hf mem held roots
  exact walk_typed reads laws hf map walk typed h wf formed rooted

end Kernel.DescribeProof.RootTypes
