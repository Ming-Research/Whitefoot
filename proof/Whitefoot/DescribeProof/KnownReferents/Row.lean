module

public import Whitefoot.DescribeProof.KnownReferents.Destructure
public import Whitefoot.DescribeProof.KnownReferents.Assignments
public import Whitefoot.DescribeProof.KnownReferents.Parts

/-!
# A row and the statement it comes from (part L8, #2193)

A row can read the statement as written or read held operands. In both
cases the left side of an assignment is unchanged. Restoring operands
recovers the original children except for a destructuring, which has
its own rule for the place and no other initializer.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Back noMove scopeReads heldReads letParts root_of stmt_derived found_prod)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 p v : Tree}

structure RowSource (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (q : SPos) (m : PartMove) (rd : ActReads σ) (s0 s : Tree) : Prop where
  names : RowNames prm src sp f q m rd
  direct : Direct prm sp src f q s0 s rd
  target : SameTarget s0 s
  prod : s.prod = s0.stmt.prod
  other : (testKind? s).getD s.prod ≠ "let_stmt" → Back s0 m s
  right : ∀ {n t}, letParts.contains n = true → n ≠ "place" → s.kids.find? (·.prod == n) = some t → Back s0 m s
  parts : s.prod = "let_stmt" → ∀ p, s.kids.find? (·.prod == "place") = some p →
    TakenApart (sourceFixes (prm.storage src) sp f) rd (Operand f q m) s q p

theorem RowSource.regular (names : RowNames prm src sp f q m rd) (direct : Direct prm sp src f q s0 s rd)
    (same : SameTarget s0 s) (b : Back s0 m s)
    (away : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place") :
    RowSource prm sp src f q m rd s0 s := by
  refine ⟨names, direct, same, b.prod, fun _ => b, fun _ _ _ => b, fun is _ found => ?_⟩
  have orig := b.find found
  exact absurd (found_prod orig) (away (b.prod.symm.trans is) _ (List.mem_of_find?_eq_some orig))

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (hs : stmtAt f.body q = some s0)
include reads hf hs

theorem row_parts (names : RowNames prm src sp f q m rd) (direct : Direct prm sp src f q s0 s rd)
    (is : s0.stmt.prod = "let_stmt") (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    (kind : s.prod = "let_stmt") (kids : s.kids = s0.stmt.kids.map fun k => if k.prod == "place" then v else k)
    (target : v.prod = "place")
    (origin : RootTypes.PlaceOrigin m p v) :
    RowSource prm sp src f q m rd s0 s := by
  obtain ⟨absent, form, one, _⟩ := RootTypes.replaced_place (root_of (stmt_derived reads hf hs)) is mem place kids target
  refine ⟨names, direct, ?_, kind.trans is.symm, ?_, ?_, ?_⟩
  · intro bad
    exact absurd (kind.symm.trans bad) (by decide)
  · intro ne
    apply False.elim
    apply ne
    unfold testKind?
    rw [form, Option.getD_none, kind] <;> rfl
  · intro n t part ne found
    rw [absent part ne] at found
    cases found
  · intro _ t found
    rw [one t found]
    exact taken_apart reads hf hs names is mem place kids target origin

theorem row_plain : RowSource prm sp src f q noMove (scopeReads prm sp src f q) s0 s0.stmt := by
  have names := scope_names reads hf q
  have same := RootTypes.written_none (m := noMove) rfl
  by_cases apart : s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place"
  · obtain ⟨is, p, mem, place⟩ := apart
    refine row_parts reads hf hs names (.inl ⟨rfl, rfl⟩) is mem place is (RootTypes.map_same fun k hk => ?_).symm
      place (.inl (same p))
    split
    · next hit => exact (RootTypes.place_one (stmt_derived reads hf hs).self is mem place hk (eq_of_beq hit)).symm
    · rfl
  · exact .regular names (.inl ⟨rfl, rfl⟩) (fun _ => rfl)
      ⟨names.atoms, rfl, (RootTypes.written_all_none (m := noMove) rfl _).symm, .inl same⟩
      fun is k hk place => apart ⟨is, k, hk, place⟩

theorem row_second {ph : Nat} (moves : partMove? (scopeAt f q) s0.stmt = some m)
    (held : m ∈ heldMoves prm src f q ph) :
    RowSource prm sp src f q m (heldReads m q (scopeReads prm sp src f q)) s0 m.stmt := by
  have names := held_names reads hf q (slot_atoms reads hf hs held)
  have R := root_of (stmt_derived reads hf hs)
  by_cases apart : s0.stmt.prod = "let_stmt" ∧ ∃ p ∈ s0.stmt.kids, p.prod = "place"
  · obtain ⟨is, p, mem, place⟩ := apart
    obtain ⟨kind, v, kids, target, origin⟩ := RootTypes.second_place R names.atoms moves is mem place
    exact row_parts reads hf hs names (.inr (RootTypes.partMove_moves moves)) is mem place kind kids target origin
  · have no : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" :=
      fun is k hk place => apart ⟨is, k, hk, place⟩
    exact .regular names (.inr (RootTypes.partMove_moves moves)) (same_target R moves)
      (RootTypes.second_back R names.atoms moves no) no

theorem RowSource.joined (row : RowSource prm sp src f q m rd s0 s) {x : String} {ck : List Tree}
    (found : spawnBinding? s = some (x, ck)) : ¬(sourceFixes (prm.storage src) sp f).Whole (binderName x q) := by
  have self := RootTypes.stmt_same (s := s) (by rw [row.prod]; exact RootTypes.stmt_bare_at reads hf hs)
  obtain ⟨_, _, _, _, _, _, _, _, right, _⟩ := RootTypes.spawn_let found self
  exact joined_clear reads hf hs (row.right (by decide) (by decide) right) row.direct found

end Kernel.DescribeProof.KnownReferents
