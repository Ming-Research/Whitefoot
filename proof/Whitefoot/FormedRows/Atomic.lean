module

public import Whitefoot.FormedRows.Expressions

/-! # The target and test of an atomic statement -/

@[expose] public section


namespace Kernel.FormedRows

open DeliveryProof ReadRecords

variable {fuel : Nat} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}
  {scope : List (String × String)}

private theorem no_when {x : Ebnf} {ks : List Tree} (shape : Shapes x ks)
    (no : L3.SourceRecord.token (termsE x) "when" = false)
    (words : ∀ t, Tree.leaf t ∈ ks → t.shaped = true) :
    ∀ k ∈ ks, (!k.isLeafOf "when") = true := by
  intro k mem
  cases k with
  | node => rfl
  | leaf t =>
    rcases kid_of shape _ mem with ⟨_, y, eq, hy, sat⟩ | ⟨_, _, eq, _⟩
    · cases eq
      have ok := token_of ⟨words _ mem, sat⟩ hy
      have ne : t.text ≠ "when" := by intro e; rw [e, no] at ok; contradiction
      simp [Tree.isLeafOf, ne]
    · cases eq

private theorem guard_expr {ks : List Tree} (h : Within fuel (.node "atomic_stmt" ks))
    {g : Tree} (found : atomicGuard? (.node "atomic_stmt" ks) = some g) : Expression fuel g := by
  have shape : Shapes (.seq (atomicPre ++ blockTail [])) ks :=
    h.good.rhs (q := "atomic_stmt") rfl (by decide +kernel)
  obtain ⟨first, last, rfl, pre, body⟩ := inv_seqApp shape
  obtain ⟨head, opt, rfl, handles, tail⟩ := inv_seqApp (xs := atomicPre.take 6) (ys := atomicPre.drop 6) pre
  obtain ⟨guard_, rest, rfl, guardShape, empty⟩ := inv_seqCons tail
  cases inv_seqNil empty
  simp only [List.append_nil, List.append_assoc] at h found
  have before := no_when handles (by decide +kernel) fun t ht => h.good.leaf (List.mem_append_left _ ht)
  let test := fun k : Tree => !k.isLeafOf "when"
  change (match (head ++ (guard_ ++ last)).dropWhile test with
    | _ :: x :: _ => some x
    | _ => none) = some g at found
  rw [List.dropWhile_append_of_pos before] at found
  rcases inv_opt guardShape with rfl | present
  · have after := no_when body (by decide +kernel) fun t ht => h.good.leaf (List.mem_append_right _ ht)
    have gone : (last ++ []).dropWhile test = [].dropWhile test := List.dropWhile_append_of_pos after
    simp only [List.append_nil, List.dropWhile_nil] at gone
    rw [List.nil_append, gone] at found
    cases found
  · obtain ⟨t, _, rfl, sat, more⟩ := seq_term present
    obtain ⟨es, _, rfl, done⟩ := seq_ref more
    cases inv_seqNil done
    have text : (t.text == "when") = true := sat
    simp [Tree.isLeafOf, text] at found
    subst g
    exact (h.child (r := "expr") (js := es) (List.mem_append_right _ (by simp))).expression

/-- The guard of an atomic statement that calls a function is an expression of
the statement. -/
theorem guard_call {caller : String} {ks : List Tree} {g : Tree} (h : Within fuel (.node "atomic_stmt" ks))
    (found : guardCall? prm src caller (.node "atomic_stmt" ks) = some g) : Expression fuel g :=
  guard_expr h (Option.filter_eq_some_iff.mp found).1

private theorem test_ends {row : Row Bool} (h : RowEnds (fun _ => True) Other row) :
    TestEnds Other (rowTest row) := by
  have refused : Other "a guard that writes, consumes or claims" := by decide +kernel
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | outside _ ok => exact .outside _ ok
  | finish c _ => cases c <;> first | exact .result _ | exact .outside _ refused
  | _ => exact .outside _ refused

theorem header_ends {pi : PosInfo} {ks : List Tree} (formed : SourceFormed prm src)
    (stmt : pi.stmt = .node "atomic_stmt" ks) (h : Within pi.fuel pi.stmt)
    {ro : Bool} {seen : List Held} : TestEnds Other ((atomicHeader prm src pt act pi ro).test seen) := by
  rw [stmt] at h
  simp only [atomicHeader, stmt]
  split
  · split
    · exact .result _
    refine test_ends (Expression.ends formed (guard_expr h (by assumption)) fun v => ?_)
    repeat' first | exact .finish _ True.intro | exact .outside _ (by decide +kernel) | split
  · exact .result _

private theorem target_lt {n : Nat} (pos : 0 < n) {xs ys : List Nat}
    (left : ∀ i ∈ xs, i < n) (right : ∀ i ∈ ys, i < n) : (xs ++ ys).headD 0 < n := by
  cases xs with
  | cons => exact left _ List.mem_cons_self
  | nil =>
    cases ys with
    | cons => exact right _ List.mem_cons_self
    | nil => exact pos

theorem chosen {n k : Nat} {ro : Bool} (h : atomicChoice prm src pt n = .ok (k, ro)) : k < n := by
  cases n with
  | zero => cases h
  | succ n =>
    cases n with
    | zero => simp only [atomicChoice] at h; split at h <;> cases h; decide
    | succ n =>
      simp only [atomicChoice] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; apply target_lt (by omega) <;> exact fun _ m => List.mem_range.mp (List.mem_filter.mp m).1)

theorem choice_error {n : Nat} {why : String} (pos : 0 < n)
    (h : atomicChoice prm src pt n = .error why) : Other why := by
  cases n with
  | zero => omega
  | succ n =>
    cases n <;> simp only [atomicChoice] at h
    all_goals repeat' split at h
    all_goals first | (cases h; done) | (cases h; decide +kernel)

theorem handles_ends {P : Type} {K : Control P → Prop} {ps : List Tree}
    (places : ∀ p ∈ ps, PlaceShape p ∧ 2 * p.tokens.length + 2 ≤ fuel)
    {k : List ObjId → Row P} (hk : ∀ os, os.length = ps.length → RowEnds K Other (k os)) :
    RowEnds K Other (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil => exact hk [] rfl
  | cons p ps ih =>
    obtain ⟨shape, le⟩ := places p List.mem_cons_self
    rw [withHandles]
    refine (evaluation K prm src act scope fuel).place shape le fun q => .read _ _ fun h => ?_
    split
    · exact ih (fun a m => places _ (List.mem_cons_of_mem _ m)) fun os eq => hk (_ :: os) (congrArg Nat.succ eq)
    · exact .outside _ (by decide +kernel)

theorem targets_formed {ks : List Tree} (h : Within fuel (.node "atomic_stmt" ks))
    {p : Tree} (mem : p ∈ (atomicTargets (.node "atomic_stmt" ks)).map (·.2)) :
    PlaceShape p ∧ 2 * p.tokens.length + 2 ≤ fuel := by
  obtain ⟨_, hit, rfl⟩ := List.mem_map.mp mem
  unfold atomicTargets at hit
  obtain ⟨i, _, found⟩ := List.mem_filterMap.mp hit
  split at found
  · next x eq amp t more hd =>
    split at found
    · next yes =>
      cases found
      have inside : t ∈ ks := by
        apply List.mem_of_mem_drop (i := i)
        change ks.drop i = _ at hd
        rw [hd]
        simp
      have name : t.prod = "place" := eq_of_beq (Bool.and_eq_true_iff.mp yes).2
      cases t with
      | leaf => simp [Tree.prod] at name
      | node q js =>
        change q = "place" at name
        subst q
        have place := h.child inside
        have := place.enough
        exact ⟨place.toChecked.place, by dsimp only; omega⟩
    · cases found
  · cases found

theorem enters_atomic {body : List Tree} {p : SPos} {s : Tree}
    (found : stmtAt body p = some s) (kind : s.stmt.prod = "atomic_stmt") :
    (enterWith body p 0).isSome = true := by
  have block : blockAt body (p ++ [0]) = some ((bracedBlocks s.stmt.kids).headD []) := by
    simp [blockAt, found, blocksOf, valueForm?, kind, formBlocks]
  unfold enterWith resumeAtWith
  rw [resumeCore, block]
  simp only [List.getLast?_concat, List.dropLast_concat, found, Option.map_some, kind]
  repeat' split
  all_goals rfl

end Kernel.FormedRows
