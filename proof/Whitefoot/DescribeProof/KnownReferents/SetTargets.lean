module

public import Whitefoot.DescribeProof.KnownReferents.Operands

/-!
# A set target cannot be a fixed binding (part L8, #2193)

Replacing operands for the second row leaves the left side of a set
unchanged. A target written with just one token must be a bare name.
This also covers the call argument of an in-place update, since the test
compares the two spellings, without comparing their source positions.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Each node_of ref_one place_steps stmt_derived)
open DeliveryProof (inv_seqCons inv_term)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {p s s0 target : Tree} {ks : List Tree}

def SameTarget (s0 s : Tree) : Prop := s.prod = "set_stmt" →
  s.kids.find? (·.prod == "place") = s0.stmt.kids.find? (·.prod == "place")

private theorem refill_target : ∀ ks ns : List Tree, (∀ e ∈ ns, e.prod = "expr") →
    (refill (·.prod == "expr") ks ns).find? (·.prod == "place") = ks.find? (·.prod == "place")
  | [], _, _ => by simp only [refill]
  | _ :: _, [], _ => by simp only [refill]
  | k :: ks, n :: ns, h => by
    rw [refill]
    split
    · next hk =>
      rw [List.find?_cons, List.find?_cons, h n List.mem_cons_self, eq_of_beq hk]
      exact refill_target ks ns fun e he => h e (List.mem_cons_of_mem _ he)
    · rw [List.find?_cons, List.find?_cons, refill_target ks (n :: ns) h]

theorem same_target {scope : List (String × String)} (R : RootTypes.Root s0.stmt)
    (moves : partMove? scope s0.stmt = some m) : SameTarget s0 m.stmt := by
  obtain ⟨_, es, stmt, _, all⟩ := RootTypes.partMove_restored moves (fun _ => RootTypes.row_written R)
  intro is
  rw [stmt] at is ⊢
  have is : s0.stmt.prod = "set_stmt" := is
  unfold withRowExprs
  rw [is]
  exact refill_target s0.stmt.kids es all

private theorem suffix_nonempty (d : RootTypes.Derived (.node "psuffix" ks)) : Tree.tokensList ks ≠ [] := by
  obtain ⟨pr, hp, shape⟩ := d
  have rhs : pr.rhs = .alt [.seq [.k ".", .term .ident], .seq [.k ".", .term .typeid, .k ".", .term .ident],
      .seq [.k "[", .r "atom", .opt (.r "range_tail"), .k "]"], .k "^"] :=
    DeliveryProof.rhs_of (n := "psuffix") (by decide +kernel) hp
  rw [rhs] at shape
  cases shape with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals
      try obtain ⟨_, _, rfl, shape, _⟩ := inv_seqCons shape
      obtain ⟨_, rfl, _⟩ := inv_term shape
      intro no
      cases no

theorem one_token_place {x : String} (d : Each RootTypes.Derived target) (is : target.prod = "place")
    (one : target.tokens.map (·.text) = [x]) : ∃ t : Tok, target.kids = [.node "pbase" [.leaf t]] ∧ t.text = x := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  obtain ⟨pr, hp, shape⟩ := d.self
  have steps := place_steps hp shape
  have rhs : pr.rhs = .seq [.r "pbase", .star (.r "psuffix")] :=
    DeliveryProof.rhs_of (n := "place") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, tail, rfl, base, _⟩ := inv_seqCons shape
  obtain ⟨bs, rfl⟩ := ref_one base
  obtain ⟨b, hb, shape⟩ := (d.kid (k := .node "pbase" bs) List.mem_cons_self).self
  have rhs : b.rhs = .alt [.term .ident, .seq [.k "entry", .k "(", .term .ident, .star (.r "psuffix"), .k ")"]] :=
    DeliveryProof.rhs_of (n := "pbase") (by decide +kernel) hb
  rw [rhs] at shape
  cases shape with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain ⟨t, rfl, _⟩ := inv_term shape
      change t.text :: (Tree.tokensList tail).map (·.text) = [x] at one
      obtain ⟨eq, nil⟩ := List.cons.inj one
      cases tail with
      | nil => exact ⟨t, rfl, eq⟩
      | cons s rest =>
        obtain ⟨ss, rfl⟩ := node_of (steps s List.mem_cons_self) (by decide)
        have no := suffix_nonempty (d.kid (k := .node "psuffix" ss)
          (List.mem_cons_of_mem _ List.mem_cons_self)).self
        simp [Tree.tokensList, Tree.tokens, no] at nil
    · obtain ⟨_, _, rfl, entry, more⟩ := inv_seqCons shape
      obtain ⟨_, _, rfl, paren, _⟩ := inv_seqCons more
      obtain ⟨_, rfl, _⟩ := inv_term entry
      obtain ⟨_, rfl, _⟩ := inv_term paren
      cases one

theorem path_write {F : Fixes} {A : Tree → Prop} (read : PathInput F rd A true p)
    (bare : ∀ x : Tok, p.kids = [.node "pbase" [.leaf x]] → ∀ r, rd.base x.text = some r → ¬F.Whole r) :
    PathInput F rd A false p := by
  intro x steps hk
  obtain ⟨start, offsets⟩ := read x steps hk
  refine ⟨fun r hr known => ?_, offsets⟩
  rcases start r hr known with ⟨_, rfl⟩ | through
  · exact absurd known (bare x hk r hr)
  · exact .inr through

theorem set_path (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s0) (is : s0.stmt.prod = "set_stmt")
    (left : s0.stmt.kids.find? (·.prod == "place") = some target)
    (names : RowNames sp f q m rd) (read : PathInput (sourceFixes sp f) rd (Operand f q m) true p)
    (tokens : p.tokens.map (·.text) = target.tokens.map (·.text)) :
    PathInput (sourceFixes sp f) rd (Operand f q m) false p := by
  refine path_write read fun x hk r name => ?_
  rcases ActReads.base_cases name with name | ⟨_, constant, rfl⟩
  rotate_left
  · exact names.constants _ constant
  have d := (stmt_derived reads hf hs).kid (List.mem_of_find?_eq_some left)
  have one : target.tokens.map (·.text) = [x.text] := by
    rw [← tokens]
    cases p with
    | leaf _ => cases hk
    | node pr ks =>
      have hk : ks = [.node "pbase" [.leaf x]] := hk
      subst ks
      rfl
  obtain ⟨y, shape, word⟩ := one_token_place d
    (eq_of_beq (List.find?_some (p := fun t : Tree => t.prod == "place") left)) one
  have plain : y.text.toList.head? ≠ some '#' := ((d.kid (k := .node "pbase" [.leaf y]) (by rw [shape]; exact List.mem_cons_self)).kid
    (k := .leaf y) List.mem_cons_self).self.fit
  rw [← word, names.scope plain] at name
  exact set_clear hs is left shape name

end Kernel.DescribeProof.KnownReferents
