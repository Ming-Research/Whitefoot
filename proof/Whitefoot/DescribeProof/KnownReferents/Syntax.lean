module

public import Whitefoot.DescribeProof.KnownReferents.Expressions
public import Whitefoot.DescribeProof.KnownReferents.Operands
public import Whitefoot.DescribeProof.RootTypes.Slots

/-!
# Where the source checks a row's arguments (part L8, #2193)

The tree of a second row can contain moves of held values. Restoring them
keeps the children of expressions and argument lists in order. Follow those
children to the original atom, including a named argument's value and the
operands of a call that stands alone as a statement.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own exprNames HeldAtoms written_node written_prod written_leaf kids_back node_of
  scopeReads heldReads noMove stmt_derived)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {a t s e : Tree} {ck : List Tree}

theorem written_kid (atoms : HeldAtoms m.held) (seen : Seen f q (m.written t)) (ha : a ∈ t.kids)
    (atom : t.prod ≠ "atom") (callee : t.prod ≠ "callee") (is : a.prod ∈ exprNames) : Seen f q (m.written a) := by
  refine seen.kid ?_ (by rw [written_prod atoms]; exact is)
  rw [kids_back atom callee]
  exact List.mem_map_of_mem ha

theorem list_atoms (atoms : HeldAtoms m.held) (call : Seen f q (m.written (.node "call" ck))) :
    ∀ a ∈ (callArgs ck).map (·.2), Operand f q m a := by
  intro a ha
  have below : ∀ {k : Tree}, k ∈ ck → k.prod ∈ exprNames → Seen f q (m.written k) :=
    fun mem is => written_kid atoms call mem (show ("call" : String) ≠ "atom" by decide)
      (show ("call" : String) ≠ "callee" by decide) is
  obtain ⟨arg, mem, rfl⟩ := List.mem_map.1 ha
  unfold callArgs at mem
  split at mem
  · next as found =>
    have list := below (List.mem_of_find?_eq_some found) (show "atom_list" ∈ exprNames by decide)
    obtain ⟨atom, member, rfl⟩ := List.mem_map.1 mem
    obtain ⟨inside, is⟩ := List.mem_filter.1 member
    have is := eq_of_beq is
    exact .atom is (written_kid atoms list inside (show ("atom_list" : String) ≠ "atom" by decide)
      (show ("atom_list" : String) ≠ "callee" by decide) (by rw [is]; decide))
  · next pr fs _ found =>
    have named : pr = "atom_list" ∨ pr = "fieldinit_list" := by
      have hit := List.find?_some (p := fun k : Tree => k.prod == "atom_list" || k.prod == "fieldinit_list") found
      rcases Bool.or_eq_true_iff.1 hit with h | h
      · exact .inl (eq_of_beq h)
      · exact .inr (eq_of_beq h)
    have list := below (List.mem_of_find?_eq_some found) (show pr ∈ exprNames by
      rcases named with rfl | rfl <;> decide)
    obtain ⟨i, hi, got⟩ := List.mem_filterMap.1 mem
    obtain ⟨inside, is⟩ := List.mem_filter.1 hi
    obtain ⟨ks, rfl⟩ := node_of (eq_of_beq is) (by decide)
    have init := written_kid atoms list inside
      (show pr ≠ "atom" by rcases named with rfl | rfl <;> decide)
      (show pr ≠ "callee" by rcases named with rfl | rfl <;> decide) (show "fieldinit" ∈ exprNames by decide)
    split at got
    · next n c a hk =>
      cases got
      have hk : ks = [.leaf n, c, a] := hk
      subst ks
      rw [written_node (p := "fieldinit") (by decide) (by decide), List.map_cons, written_leaf] at init
      change Seen f q (.node "fieldinit" [.leaf n, m.written c, m.written a]) at init
      have atom := RootTypes.field_atom init.derived.self
      exact .atom ((written_prod atoms a).symm.trans atom) (init.kid
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [atom]; decide))
    · cases got
  · cases mem

theorem call_operands (atoms : HeldAtoms m.held) (hk : e.kids = [.node "call" ck])
    (call : Seen f q (m.written (.node "call" ck))) : Args (Operand f q m) e := by
  unfold Args operandsOf
  rw [hk]
  exact list_atoms atoms call

theorem seen_args (atoms : HeldAtoms m.held) (seen : Seen f q (m.written e)) (is : e.prod = "expr") :
    Args (Operand f q m) e := by
  have kid : ∀ {k : Tree}, k ∈ e.kids → k.prod ∈ exprNames → Seen f q (m.written k) :=
    fun mem kind => written_kid atoms seen mem (by rw [is]; decide) (by rw [is]; decide) kind
  intro a ha
  unfold operandsOf at ha
  split at ha
  · next l o r hk =>
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    have hk : ks = [l, .node "infix_tail" [o, r]] := hk
    subst ks
    rw [written_node (p := "expr") (by decide) (by decide), List.map_cons, List.map_cons, List.map_nil,
      written_node (p := "infix_tail") (by decide) (by decide)] at seen
    change Seen f q (.node "expr" [m.written l, .node "infix_tail" [m.written o, m.written r]]) at seen
    have tail := seen.kid (a := .node "infix_tail" [m.written o, m.written r])
      (List.mem_cons_of_mem _ List.mem_cons_self) (show "infix_tail" ∈ exprNames by decide)
    have left := RootTypes.infix_left seen.derived.self
    have right := RootTypes.infix_right tail.derived.self
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .atom ((written_prod atoms _).symm.trans left) (seen.kid List.mem_cons_self (by rw [left]; decide))
    · cases List.mem_singleton.1 ha
      exact .atom ((written_prod atoms _).symm.trans right) (tail.kid (List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [right]; decide))
  · next ak hk =>
    cases List.mem_singleton.1 ha
    exact .atom rfl (kid (by rw [hk]; exact List.mem_cons_self) (show "atom" ∈ exprNames by decide))
  · next row rest hk =>
    have truth := kid (k := .node "truth_apply" (row :: rest))
      (by rw [hk]; exact List.mem_cons_self) (show "truth_apply" ∈ exprNames by decide)
    obtain ⟨mem, is⟩ := List.mem_filter.1 ha
    have is := eq_of_beq is
    exact .atom is (written_kid atoms truth (List.mem_cons_of_mem _ mem)
      (show ("truth_apply" : String) ≠ "atom" by decide) (show ("truth_apply" : String) ≠ "callee" by decide)
      (by rw [is]; decide))
  · next ck hk =>
    exact list_atoms atoms (kid (k := .node "call" ck) (by rw [hk]; exact List.mem_cons_self)
      (show "call" ∈ exprNames by decide)) a ha
  · cases ha

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem stmt_seen (hs : stmtAt f.body q = some s) (other : s.stmt.prod ∉ RootTypes.guardNames)
    (node : s.stmt.prod ≠ "") (own : Own s.stmt t) : Seen f q t := by
  have root := RootTypes.root_of (stmt_derived reads hf hs)
  refine ⟨own.derived root, s.stmt, root.small, own, fun e he => Listed.typed_at (mem_bodyPositions hs) hs ?_⟩
  rw [Listed.no_guard node (RootTypes.no_when root.derived other)]
  exact he

theorem scope_names (q : SPos) : RowNames prm src sp f q noMove (scopeReads prm sp src f q) :=
  ⟨⟨none, fun _ => rfl⟩, .nil, fun _ _ h => referent_clear reads hf h, fun _ _ h => by
    obtain ⟨_, hit, same, _⟩ := selectedReferent_source h
    rw [← same]; exact place_clear reads hf hit,
   fun _ _ _ h => measure_base (prm := prm) (src := src) h,
   fun _ whole => whole_known whole⟩

theorem held_names (q : SPos) (atoms : HeldAtoms m.held) :
    RowNames prm src sp f q m (heldReads m q (scopeReads prm sp src f q)) :=
  ⟨⟨none, fun _ => rfl⟩, atoms, fun _ _ h => referent_clear reads hf h, fun _ _ h => by
    obtain ⟨_, hit, same, _⟩ := selectedReferent_source h
    rw [← same]; exact place_clear reads hf hit,
   fun _ _ _ h => measure_base (prm := prm) (src := src) h,
   fun _ whole => whole_known whole⟩

theorem item_names (i : Nat) (q : SPos) (atoms : HeldAtoms m.held) :
    RowNames prm src sp f q m { scopeReads prm sp src f q with
      names := m.savedNames q (some i) ++ scopeAt f q
      exprTy := fun e => sp.exprTy f q (m.written e) } :=
  ⟨⟨some i, fun _ => rfl⟩, atoms, fun _ _ h => referent_clear reads hf h, fun _ _ h => by
    obtain ⟨_, hit, same, _⟩ := selectedReferent_source h
    rw [← same]; exact place_clear reads hf hit,
   fun _ _ _ h => measure_base (prm := prm) (src := src) h,
   fun _ whole => whole_known whole⟩

theorem guard_names (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt")
    (w : RowNames prm src sp f q m rd) (empty : m.held = []) :
    RowNames prm src sp f (q ++ [0, 0]) m (guardReadsAt sp f q s.stmt rd) := by
  obtain ⟨index, names⟩ := w.names
  refine ⟨⟨index, fun y => ?_⟩, w.atoms, fun r R h => ?_, fun r rp h => ?_, w.measure, w.fixed⟩
  · unfold guardReadsAt
    dsimp only
    rw [RootTypes.guard_scope hs is, RootTypes.lookup_append, names]
    simp only [PartMove.savedNames, empty, List.map_nil, List.nil_append, RootTypes.lookup_append]
  · unfold guardReadsAt at h
    dsimp only at h
    split at h
    · cases h
      exact no_referent reads hf _
    · exact w.refers r R h
  · unfold guardReadsAt at h
    dsimp only at h
    split at h
    · cases h
      exact no_referent reads hf _
    · exact w.place r rp h

end Kernel.DescribeProof.KnownReferents
