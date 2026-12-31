module

public import Whitefoot.DescribeProof.KnownReferents.Source
public import Whitefoot.DescribeProof.RootTypes.Taken

/-!
# The roots of places found through references (part L8, #2193)

A place used to form a reference goes through a binding whose referent is
fixed, never to that binding itself. This holds of the source of a copy and of
a payload binder too (`source_through`). Consequently the root of any place the
source finds, including a range with a path below a reference, is no such
binding (`place_clear`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own FromLet FromArm found_prod node_of stmt_derived root_of)
open DeliveryProof (production_mem kid_ref)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pos : SPos} {r : String} {s p e : Tree}

/-- The two shapes that have an arm among their children. -/
theorem arm_production : ∀ pr ∈ grammar, "arm" ∈ DeliveryProof.refsE pr.rhs →
    pr.name = "match_stmt" ∨ pr.name = "value_match" := by decide +kernel

theorem arm_parent (d : RootTypes.Derived s) {a : Tree} (ha : a ∈ s.kids) (arm : a.prod = "arm") :
    s.prod = "match_stmt" ∨ s.prod = "value_match" := by
  cases s with
  | leaf _ => cases ha
  | node q ks =>
    obtain ⟨l, rfl⟩ := node_of arm (by decide)
    obtain ⟨pr, hp, shape⟩ := d
    have mem := production_mem hp
    have kind := arm_production pr mem.1 (kid_ref shape ha)
    rw [mem.2] at kind
    exact kind

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem copied (h : (pos, e) ∈ typedExprs f) : copiesReferences f pos e = true :=
  List.all_eq_true.1 (Bool.and_eq_true_iff.1 (reads.known.used f hf)).1 _ h

/-- A match that gives a payload binding has its scrutinee among its own
expressions, and is no statement with a guard. -/
theorem arm_own (hs : stmtAt f.body pos = some s) {a : Tree} (ha : a ∈ armsOf s.stmt)
    (h : ((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr") = some e) :
    Own s.stmt e ∧ s.stmt.prod ∉ RootTypes.guardNames ∧ s.stmt.prod ≠ "" := by
  have D := stmt_derived reads hf hs
  have R := root_of D
  cases v : valueForm? s.stmt with
  | some t =>
    obtain ⟨is, mem, right⟩ := RootTypes.value_right v
    rw [v] at h
    have h : t.kids.find? (·.prod == "expr") = some e := h
    exact ⟨(RootTypes.right_own R is mem right).kid R
      (List.mem_of_find?_eq_some h) (by rw [found_prod h]; decide), by rw [is]; decide, by rw [is]; decide⟩
  | none =>
    have bare := RootTypes.stmt_bare (StatementNodes.down_stmtAt (RootTypes.each_down RootTypes.Derived)
      (RootTypes.body_derived reads hf) hs)
    rw [RootTypes.arms_kids bare] at ha
    unfold RootTypes.matched at ha
    rw [v] at ha h
    have ha : a ∈ s.stmt.kids.filter (·.prod == "arm") := ha
    have h : s.stmt.kids.find? (·.prod == "expr") = some e := h
    have kind := arm_parent D.self (List.mem_filter.1 ha).1 (eq_of_beq (List.mem_filter.1 ha).2)
    exact ⟨(Own.self (t := s.stmt) (by rcases kind with is | is <;> rw [is] <;> decide)).kid R
        (List.mem_of_find?_eq_some h) (by rw [found_prod h]; decide),
      by rcases kind with is | is <;> rw [is] <;> decide, by rcases kind with is | is <;> rw [is] <;> decide⟩

/-- So the scrutinee is among the expressions checked for uses of references. -/
theorem arm_typed (hs : stmtAt f.body pos = some s) {a : Tree} (ha : a ∈ armsOf s.stmt)
    (h : ((valueForm? s.stmt).getD s.stmt).kids.find? (·.prod == "expr") = some e) :
    (pos, e) ∈ typedExprs f := by
  obtain ⟨own, other, node⟩ := arm_own reads hf hs ha h
  exact RootTypes.own_expr reads hf (mem_bodyPositions hs) hs other node own (found_prod h)

theorem arm_through (hs : stmtAt f.body pos = some s) {payload : SPath} (h : FromArm s.stmt pos r p payload) :
    throughReferent f pos p = true := by
  obtain ⟨e, k, a, _, _, _, found, through, ha, _⟩ := h
  have use := copied reads hf (arm_typed reads hf hs (zipped_mem ha) found)
  unfold scrutineeThrough? at through
  split at through
  · next amp p' kids =>
    cases through
    unfold copiesReferences at use
    rw [kids] at use
    exact (Bool.and_eq_true_iff.1 use).1
  · next p' _ kids =>
    split at through
    · next yes =>
      cases through
      have kind := eq_of_beq (Bool.and_eq_true_iff.1 yes).1
      have tail := (Bool.and_eq_true_iff.1 yes).2
      obtain ⟨l, rfl⟩ := node_of kind (by decide)
      have many : l.length ≠ 1 := by
        intro one
        obtain ⟨x, eq⟩ := List.length_eq_one_iff.1 one
        subst l
        cases tail
      unfold copiesReferences at use
      rw [kids] at use
      have use : (l.length == 1 || throughReferent f pos (.node "place" l)) = true := use
      rwa [beq_eq_false_iff_ne.2 many, Bool.false_or] at use
    · cases through
  · cases through

theorem let_through (hs : stmtAt f.body pos = some s) (h : FromLet s.stmt pos r p) :
    throughReferent f pos p = true := by
  obtain ⟨is, w, x, rest, rhs, e, ak, hk, _, right, expr, atom, refers⟩ := h
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨_, _, own, isExpr, _⟩ :=
    RootTypes.let_typed reads hf map.toMapGiven (mem_bodyPositions hs) hs is hk right expr
  have use := copied reads hf (RootTypes.own_expr reads hf (mem_bodyPositions hs) hs
    (by rw [is]; decide) (by rw [is]; decide) own isExpr)
  unfold copiesReferences at use
  rw [atom] at use
  unfold referredPlace? at refers
  split at refers
  · next amp p' hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst ak
    exact (Bool.and_eq_true_iff.1 use).1
  · next base hak =>
    cases refers
    unfold throughReferent
    generalize he : (Tree.node "place" [base, .node "psuffix" [wordLeaf "^"]]).kids = ks
    split
    · next x steps =>
      have tail : [Tree.node "psuffix" [wordLeaf "^"]] = steps := (List.cons.inj he).2
      subst steps
      cases (scopeAt f pos).lookup x.text with
      | none => rfl
      | some b =>
        change (!knownReference f b || true) = true
        exact Bool.or_true _
    · rfl
  · cases refers

theorem source_through {payload : SPath} (h : referenceSource f (fnPositions f) r = some (pos, p, payload)) :
    throughReferent f pos p = true := by
  obtain ⟨_, s, hs, h⟩ := RootTypes.source_of h
  rcases h with ⟨local_, _⟩ | arm
  · exact let_through reads hf hs local_
  · exact arm_through reads hf hs arm

omit reads hf in
theorem through_first {y : Tok} {steps : List Tree} (use : throughReferent f pos p = true)
    (kids : p.kids = .node "pbase" [.leaf y] :: steps) (base : (scopeAt f pos).lookup y.text = some r)
    (known : knownReference f r = true) : (steps.take 1).any isReferentStep = true := by
  unfold throughReferent at use
  rw [kids] at use
  simpa [base, known, Option.all] using use

/-- Even a source place whose path or run prevents the whole-root shortcut
cannot start at a fixed reference binding. -/
theorem within_clear : ∀ n pos r rp, referentWithin f (fnPositions f) n pos r = some rp →
    ¬ (sourceFixes sp f).Whole rp.root := by
  intro n
  induction n with
  | zero => intro pos r rp h; unfold referentWithin at h; cases h
  | succ n ih =>
    intro pos r rp h
    unfold referentWithin at h
    obtain ⟨_, h⟩ := RootTypes.guarded h
    split at h
    · next root static =>
      cases h
      have eq := RootTypes.static_name static
      subst root
      exact no_referent reads hf _
    · obtain ⟨⟨q, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next y steps hk =>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        have first := through_first (source_through reads hf source) hk hb
        cases steps with
        | nil =>
          obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          rintro ⟨R, point⟩
          cases first (Points.known point)
        | cons a rest =>
          dsimp only at h
          split at h
          · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, inner, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            exact ih q b above inner
          · next no =>
            obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            cases start
            obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            rintro ⟨R, point⟩
            exact no (by simpa using first (Points.known point))
      · cases h

theorem place_clear {rp : ReferentPlace} (h : referentPlaceAt f pos r = some rp) :
    ¬ (sourceFixes sp f).Whole rp.root := within_clear reads hf _ _ _ rp h

theorem referent_clear {root : String} (h : referentAt f pos r = some root) : ¬ (sourceFixes sp f).Whole root := by
  unfold referentAt at h
  obtain ⟨rp, found, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
    exact place_clear reads hf found
  · cases h

omit reads hf in
/-- A binding assigned outright cannot have a fixed referent, even at an
earlier position of the function. -/
theorem set_clear {x : Tok} (hs : stmtAt f.body pos = some s) (is : s.stmt.prod = "set_stmt")
    (found : s.stmt.kids.find? (·.prod == "place") = some p) (bare : p.kids = [.node "pbase" [.leaf x]])
    (named : (scopeAt f pos).lookup x.text = some r) : ¬ (sourceFixes sp f).Whole r := by
  rintro ⟨R, points⟩
  have yes : rebindsRoot f (fnPositions f) r = true := by
    unfold rebindsRoot
    refine List.any_eq_true.2 ⟨pos, mem_bodyPositions hs, ?_⟩
    simp [hs, is, found, bare, named]
  exact Bool.noConfusion (yes.symm.trans (Points.stable points))

omit reads hf in
theorem scope_from {e : String × String} : ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
    e ∈ scopeIn (fun _ _ => []) ss b pos env → e ∈ env ∨ ∃ x p, e.2 = binderName x p
  | [], _, _, _, h => .inl h
  | [i], ss, b, env, h =>
    (RootTypes.lets_from ss b 0 i env e h).imp_right fun ⟨_, _, _, _, eq⟩ => ⟨_, _, eq⟩
  | i :: k :: rest, ss, b, env, h => by
    have lets : e ∈ letsBefore ss b 0 i env → e ∈ env ∨ ∃ x p, e.2 = binderName x p := fun h =>
      (RootTypes.lets_from ss b 0 i env e h).imp_right fun ⟨_, _, _, _, eq⟩ => ⟨_, _, eq⟩
    rw [scopeIn] at h
    dsimp only at h
    split at h
    · next s _ =>
      have step : e ∈ boundIn s k (b ++ [i, k]) ++ ([] ++ letsBefore ss b 0 i env) →
          e ∈ env ∨ ∃ x p, e.2 = binderName x p := by
        intro h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨x, _, rfl⟩
        · exact lets h
      split at h
      · exact (scope_from rest _ _ _ h).elim step .inr
      · exact step h
    · exact lets h

/-- A name in scope stands for a binding, whose name is not that of a parameter's
referent. -/
theorem scope_apart {x : String} (named : (scopeAt f pos).lookup x = some r) (y : String) : r ≠ referentName y := by
  rcases scope_from pos _ _ _ (StateProof.mem_of_lookup _ named) with mem | ⟨x, p, eq⟩
  · obtain ⟨p, hp, eq⟩ := List.mem_map.1 mem
    cases eq
    exact RootTypes.binding_no_referent reads hf (List.mem_append_left _ (List.mem_reverse.1 hp)) y
  · have eq : r = binderName x p := eq
    rw [eq]
    exact RootTypes.binder_no_referent x y p

theorem released_clear {pt : SourcePt} {gone : List String} (fn : pt.fn = f.name)
    (mem : r ∈ releasedRoots prm pt gone) : ¬ (sourceFixes sp f).Whole r := by
  rintro ⟨R, points⟩
  have no := reads.known.released f hf pt gone fn r mem
  exact Bool.noConfusion ((Points.known points).symm.trans no)

end Kernel.DescribeProof.KnownReferents
