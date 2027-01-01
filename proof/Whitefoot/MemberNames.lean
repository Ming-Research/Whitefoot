module

public import Whitefoot.ReferenceFlow
public import Whitefoot.SourceSites
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.DescribeProof.RootTypes.Names

/-! # A member's launch gives it no name it declares itself (#2409)

A member gets, for each name declared outside it, the activation that name is of
where the member was launched. None of those names is one that a statement of the
member declares: a declared name is keyed by its position, which lies in the
member's region, and the names outside are keyed by positions that do not, or are
parameters, which have no key.
-/

@[expose] public section


namespace Kernel.MemberNames

open DescribeProof.RootTypes (binder_position binder_chars lets_from)

/-- No parameter is spelled as a key is: `@` is no character of a source name. -/
def Unkeyed (f : SourceFn) : Prop := ∀ p, p ∈ f.params ∨ p ∈ f.refParams → '@' ∉ p.toList

theorem binder_key (x : String) (p : SPos) : '@' ∈ (binderName x p).toList := by
  rw [binder_chars]
  exact List.mem_append_right _ List.mem_cons_self

/-- A reference parameter is a parameter. -/
theorem readFn_refParams {d : Tree} {x : String} (h : x ∈ (readFn d).refParams) : x ∈ (readFn d).params := by
  unfold readFn at h ⊢
  dsimp only at h ⊢
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
  split at h
  · exact List.mem_filterMap.mpr ⟨p, hp, h⟩
  · cases h

/-- The functions a checked source has are so. -/
theorem unkeyed_of_reads {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) :
    ∀ f ∈ src.fns, Unkeyed f := by
  intro f hf p given
  refine DescribeProof.RootTypes.param_char reads hf ?_ (by decide)
  rcases given with param | ref
  · exact param
  · obtain ⟨d, _, _, rfl⟩ := reads.functions f hf
    exact readFn_refParams ref

theorem stmtAt_odd : ∀ (pos : SPos) (ss : List Tree) {s : Tree}, stmtAt ss pos = some s → pos.length % 2 = 1
  | [], _, _, h => by simp [stmtAt] at h
  | [_], _, _, _ => rfl
  | i :: k :: rest, ss, s, h => by
    simp only [stmtAt] at h
    split at h
    · split at h
      · have odd := stmtAt_odd rest _ h
        simp only [List.length_cons]
        omega
      · cases h
    · cases h

section
variable {keeps : Tree → SPos → List (String × String)}

private theorem lets_bound {ss : List Tree} {b : SPos} {i n : Nat} {env : List (String × String)} {e : String × String}
    (pos : 0 < n) (h : e ∈ letsBefore ss b 0 i env) :
    e ∈ env ∨ ∃ x c, e.2 = binderName x c ∧ c.length ≤ b.length + n := by
  rcases lets_from ss b 0 i env e h with old | ⟨m, _, _, _, eq⟩
  · exact .inl old
  · refine .inr ⟨_, _, eq, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem scope_bound (small : ∀ t q, ∀ e ∈ keeps t q, ∃ x, e.2 = binderName x q) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)), ∀ e ∈ scopeIn keeps ss b pos env,
      e ∈ env ∨ ∃ x c, e.2 = binderName x c ∧ c.length ≤ b.length + pos.length
  | [], ss, b, env, e, h => .inl (by simpa only [scopeIn] using h)
  | [i], ss, b, env, e, h => by
    simp only [scopeIn] at h
    exact lets_bound (Nat.lt_succ_self 0) h
  | i :: k :: rest, ss, b, env, e, h => by
    have lets : e ∈ letsBefore ss b 0 i env →
        e ∈ env ∨ ∃ x c, e.2 = binderName x c ∧ c.length ≤ b.length + (i :: k :: rest).length :=
      lets_bound (Nat.zero_lt_succ _)
    have around : ∀ t, e ∈ boundIn t k (b ++ [i, k]) ++ (keeps t (b ++ [i]) ++ letsBefore ss b 0 i env) →
        e ∈ env ∨ ∃ x c, e.2 = binderName x c ∧ c.length ≤ b.length + (i :: k :: rest).length := by
      intro t mem
      rcases List.mem_append.mp mem with bound | mem
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp bound
        refine .inr ⟨x, _, rfl, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rcases List.mem_append.mp mem with kept | old
      · obtain ⟨x, eq⟩ := small _ _ _ kept
        refine .inr ⟨x, _, eq, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact lets old
    simp only [scopeIn] at h
    split at h
    · split at h
      · rcases scope_bound small rest _ _ _ e h with mem | ⟨x, c, eq, le⟩
        · exact around _ mem
        · refine .inr ⟨x, c, eq, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at le ⊢
          omega
      · exact around _ h
    · exact lets h

end

variable {f : SourceFn} {r : String} {pos : SPos} {m : SoloMember}

theorem roots_bound (h : r ∈ rootsBefore f pos) :
    r ∈ f.params ∨ ∃ x c, r = binderName x c ∧ c.length ≤ pos.length := by
  unfold rootsBefore at h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp h
  rcases scope_bound (fun t q e kept => by
      change e ∈ (if t.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else []) at kept
      split at kept
      · obtain ⟨x, capture, rfl⟩ := List.mem_map.mp kept
        simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at capture
        rcases capture with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · cases kept) _ _ _ _ e mem with env | ⟨x, c, eq, le⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp env
    exact .inl (List.mem_reverse.mp hp)
  · exact .inr ⟨x, c, eq, by simpa using le⟩

/-- A name in scope at a point is a parameter or keyed by a position that is no
longer than the point's, or than its first block's from phase 2 on. -/
theorem point_bound {phase : Nat} (h : r ∈ scopeOfPoint f pos phase) :
    r ∈ f.params ∨ ∃ x c, r = binderName x c ∧ c.length ≤ pos.length + 1 ∧ (phase < 2 → c.length ≤ pos.length) := by
  unfold scopeOfPoint at h
  rcases List.mem_append.mp h with own | before
  · have block : ∀ s, r ∈ (boundIn s 0 (pos ++ [0])).map (·.2) → ∃ x, r = binderName x (pos ++ [0]) := by
      intro s mem
      obtain ⟨e, bound, rfl⟩ := List.mem_map.mp mem
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp bound
      exact ⟨x, rfl⟩
    have long : (pos ++ [0]).length ≤ pos.length + 1 := by simp
    split at own
    · split at own
      · rename_i late
        have two : 2 ≤ phase := by simpa using (Bool.and_eq_true_iff.mp late).2
        rcases List.mem_append.mp own with bound | capture
        · obtain ⟨x, eq⟩ := block _ bound
          exact .inr ⟨x, _, eq, long, fun lt => by omega⟩
        · simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at capture
          rcases capture with eq | eq
          · exact .inr ⟨_, pos, eq, by omega, fun lt => by omega⟩
          · exact .inr ⟨_, pos, eq, by omega, fun lt => by omega⟩
      · split at own
        · rename_i late
          have two : 2 ≤ phase := by simpa using (Bool.and_eq_true_iff.mp late).2
          obtain ⟨x, eq⟩ := block _ own
          exact .inr ⟨x, _, eq, long, fun lt => by omega⟩
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp own
          exact .inr ⟨x, pos, rfl, by omega, fun _ => Nat.le_refl _⟩
    · cases own
  · rcases roots_bound before with param | ⟨x, c, eq, le⟩
    · exact .inl param
    · exact .inr ⟨x, c, eq, by omega, fun _ => le⟩

theorem outside_key {region : SPos} (h : r ∈ boundOutside f region) :
    ∃ x c, r = binderName x c ∧ ¬ region <+: c := by
  unfold boundOutside at h
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · split at h
    · cases h
    · rename_i no
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact ⟨x, p, rfl, fun pre => no (List.isPrefixOf_iff_prefix.mpr pre)⟩
  · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · cases h
    · rename_i no
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact ⟨x, _, rfl, fun pre => no (List.isPrefixOf_iff_prefix.mpr pre)⟩

/-- A name a member declares is keyed by a position below its region, or is what
the loop binds for an iteration. -/
theorem declared_key (h : r ∈ declaredInside m f) :
    ∃ x c, r = binderName x c ∧ ((m.region <+: c ∧ m.region.length < c.length) ∨
      ∃ q s, m = .iteration q ∧ stmtAt f.body q = some s ∧ x ∈ bindsIn s.stmt 0 ∧ c = q ++ [0]) := by
  unfold declaredInside at h
  rcases List.mem_append.mp h with h | h
  · cases m with
    | statement _ _ => cases h
    | iteration q =>
      cases at_ : stmtAt f.body q with
      | none => simp [at_] at h
      | some s =>
        simp only [at_, Option.map_some, Option.getD_some] at h
        obtain ⟨x, bound, rfl⟩ := List.mem_map.mp h
        exact ⟨x, _, rfl, .inr ⟨q, s, rfl, at_, bound, rfl⟩⟩
  · obtain ⟨p, here, h⟩ := List.mem_flatMap.mp h
    have pre : m.region <+: p := List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp here).2
    rcases List.mem_append.mp h with h | h
    · split at h
      · cases h
      · rename_i ne
        unfold declaredBy at h
        split at h
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
          refine ⟨x, p, rfl, .inl ⟨pre, ?_⟩⟩
          rcases Nat.lt_or_ge m.region.length p.length with lt | ge
          · exact lt
          · exact absurd (beq_iff_eq.mpr (pre.eq_of_length_le ge).symm) ne
        · cases h
    · split at h
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        refine ⟨x, _, rfl, .inl ⟨pre.trans (List.prefix_append _ _), ?_⟩⟩
        have le := pre.length_le
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · cases h

/-- What the rest of a launch's names are, besides those in scope. -/
private theorem rest_apart (un : Unkeyed f) {region : SPos} {x : String} {c : SPos} (inside : region <+: c) :
    binderName x c ∉ boundOutside f region ∧ binderName x c ∉ f.refParams.map entryName := by
  constructor
  · intro mem
    obtain ⟨y, d, eq, no⟩ := outside_key mem
    rw [binder_position eq] at inside
    exact no inside
  · intro mem
    obtain ⟨y, param, eq⟩ := List.mem_map.mp mem
    have key := binder_key x c
    rw [← eq] at key
    have spelled : (entryName y).toList = "$in".toList ++ y.toList := by
      show ("$in" ++ y).toList = _
      rw [String.toList_append]
    rw [spelled, show "$in".toList = ['$', 'i', 'n'] by decide] at key
    rcases List.mem_append.mp key with head | tail
    · exact absurd head (by decide)
    · exact un y (.inr param) tail

/-- A statement launched as a member of a run gets no name that a member at its
region declares. -/
theorem run_outside (un : Unkeyed f) {s : Tree} (region : m.region = pos) (at_ : stmtAt f.body pos = some s)
    (h : r ∈ declaredInside m f) : r ∉ namesOutside f pos (scopeOfPoint f pos 0) := by
  obtain ⟨x, c, rfl, place⟩ := declared_key h
  have deep : pos <+: c ∧ pos.length < c.length := by
    rcases place with below | ⟨q, t, rfl, there, _, _⟩
    · exact region ▸ below
    · have one := stmtAt_odd _ _ at_
      have two := stmtAt_odd _ _ there
      have eq : q ++ [0] = pos := region
      rw [← eq] at one
      simp only [List.length_append, List.length_cons, List.length_nil] at one
      exfalso
      omega
  obtain ⟨apart, entry⟩ := rest_apart (x := x) un deep.1
  intro mem
  unfold namesOutside at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · rcases point_bound mem with param | ⟨y, d, eq, _, short⟩
      · exact un _ (.inl param) (binder_key x c)
      · have le := short (by decide)
        rw [← binder_position eq] at le
        omega
    · exact apart mem
  · exact entry mem

/-- A counted loop binds one name for its iterations. -/
theorem loop_one {t : Tree} (kind : t.prod = "for_stmt") : ∀ x ∈ bindsIn t 0, x = (bindsIn t 0).headD "" := by
  have same : t.stmt = t := by
    unfold Tree.stmt
    split
    · simp [Tree.prod] at kind
    · rfl
  unfold bindsIn
  simp only [same, kind, beq_self_eq_true, ↓reduceIte]
  cases t.kids.find? (·.prod == "for_binding") with
  | none => simp
  | some b => cases leaf : firstLeaf? b.kids <;> simp [leaf]

/-- An iteration gets no name that a member at its region declares: the scope of
the header leaves out what the loop binds. -/
theorem loop_outside (un : Unkeyed f) {s : Tree} (region : m.region = pos ++ [0]) (at_ : stmtAt f.body pos = some s)
    (one : ∀ x ∈ bindsIn s.stmt 0, x = (bindsIn s.stmt 0).headD "") (h : r ∈ declaredInside m f) :
    r ∉ namesOutside f (pos ++ [0]) ((scopeOfPoint f pos 2).filter (· != loopBinder s.stmt pos)) := by
  obtain ⟨x, c, rfl, place⟩ := declared_key h
  have deep : pos ++ [0] <+: c ∧ ((pos ++ [0]).length < c.length ∨ binderName x c = loopBinder s.stmt pos) := by
    rcases place with below | ⟨q, t, rfl, there, bound, rfl⟩
    · rw [← region]
      exact ⟨below.1, .inl below.2⟩
    · obtain rfl : q = pos := List.append_cancel_right region
      obtain rfl := Option.some.inj (at_.symm.trans there)
      exact ⟨List.prefix_refl _, .inr (by unfold loopBinder; rw [← one x bound])⟩
  obtain ⟨apart, entry⟩ := rest_apart (x := x) un deep.1
  intro mem
  unfold namesOutside at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨around, ne⟩ := List.mem_filter.mp mem
      rcases deep.2 with long | binder
      · rcases point_bound around with param | ⟨y, d, eq, le, _⟩
        · exact un _ (.inl param) (binder_key x c)
        · rw [← binder_position eq] at le
          simp only [List.length_append, List.length_cons, List.length_nil] at long
          omega
      · exact (bne_iff_ne.mp ne) binder
    · exact apart mem
  · exact entry mem

#print axioms run_outside
#print axioms loop_outside

end Kernel.MemberNames
