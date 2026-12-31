module

public import Whitefoot.DescribeProof.KnownReferents.Results

/-!
# Destructuring a place (part L8, #2193)

A move has its own operand in the statement's row. It may have been
replaced by a move of a holding variable. Either way it cannot consume
a fixed reference, and each field gets a fresh local binding.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own stmt_derived root_of)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 p v : Tree}

theorem moved_operand (R : RootTypes.Root s0.stmt) (is : s0.stmt.prod = "let_stmt")
    (mem : p ∈ s0.stmt.kids) (place : p.prod = "place") (move : hasLeaf s0.stmt.kids "move" = true) :
    Tree.node "expr" [.node "atom" [wordLeaf "move", p]] ∈ rowExprs s0.stmt := by
  have some_ : ∃ e, e ∈ rowExprs s0.stmt := by
    unfold rowExprs
    rw [is]
    let select := fun k : Tree =>
      if k.prod == "call" then some (Tree.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf s0.stmt.kids "move" then
        some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none
    change ∃ e, e ∈ (s0.stmt.kids.findSome? select).toList
    cases found : s0.stmt.kids.findSome? select with
    | some e => exact ⟨e, List.mem_cons_self⟩
    | none =>
      have no := List.findSome?_eq_none_iff.1 found p mem
      simp [select, place, move, letRights] at no
  obtain ⟨e, he⟩ := some_
  rw [RootTypes.place_operand R is mem place he] at he
  exact he

theorem move_leaf (kids : s.kids = s0.stmt.kids.map fun k => if k.prod == "place" then v else k)
    (kind : v.prod = "place") (move : hasLeaf s.kids "move" = true) : hasLeaf s0.stmt.kids "move" = true := by
  rw [kids, hasLeaf] at move
  obtain ⟨_, mem, is⟩ := List.any_eq_true.1 move
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
  refine List.any_eq_true.2 ⟨k, hk, ?_⟩
  by_cases hit : (k.prod == "place") = true
  · rw [ite_eq_left hit] at is
    obtain ⟨_, rfl⟩ := RootTypes.node_of kind (by decide)
    cases is
  · rw [ite_eq_right hit] at is
    exact is

structure TakenApart (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (s : Tree) (q : SPos) (v : Tree) : Prop where
  path : PathInput F rd A (!hasLeaf s.kids "move") v
  fields : ∀ fb ∈ (s.kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids,
    ∀ fld k x, fb.kids = [.leaf fld, k, .leaf x] → ¬F.Whole (binderName x.text q)

theorem taken_apart (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (hs : stmtAt f.body q = some s0) (names : RowNames prm src sp f q m rd)
    (is : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (kids : s.kids = s0.stmt.kids.map fun k => if k.prod == "place" then v else k)
    (kind : v.prod = "place")
    (origin : RootTypes.PlaceOrigin m p v) :
    TakenApart (sourceFixes (prm.storage src) sp f) rd (Operand f q m) s q v := by
  have R := root_of (stmt_derived reads hf hs)
  constructor
  · rcases origin with same | ⟨y, rfl, held, _⟩
    · have seen : Seen f q (m.written v) := by
        rw [same]
        exact stmt_seen reads hf hs (by rw [is]; decide) (by rw [is]; decide)
          ((Own.self (by rw [is]; decide)).kid R mem (by rw [place]; decide))
      cases move : hasLeaf s.kids "move" with
      | false => exact read_input reads hf names seen (by rw [same]; exact place)
      | true =>
        have listed : (q, s0) ∈ statementsOf f := List.mem_filterMap.2 ⟨q, mem_bodyPositions hs, by rw [hs]; rfl⟩
        have checked := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (reads.known.used f hf)).2 _ listed
        apply source_path names seen
        left
        rw [same]
        exact List.all_eq_true.1 checked _ (moved_operand R is mem place (move_leaf kids kind move))
    · intro t ss shape
      obtain ⟨start, offsets⟩ := held_path reads hf names held t ss shape
      refine ⟨fun r hr h => ?_, offsets⟩
      rcases start r hr h with ⟨bad, _⟩ | first
      · cases bad
      · exact .inr first
  · intro fb hb fld k x hk
    have fields := (RootTypes.replaced_place R is mem place kids kind).2.2.2
    exact result_clear reads hf hs is mem (by rw [place]; decide) (by rw [place]; decide)
      (RootTypes.part_after R is mem place (fields _ hb) hk)

end Kernel.DescribeProof.KnownReferents
