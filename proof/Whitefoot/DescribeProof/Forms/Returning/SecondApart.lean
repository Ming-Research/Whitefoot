import Whitefoot.DescribeProof.Forms.Returning.SecondKinds

/-!
# Destructuring a held value (#2124)

The rewritten let reads the temporary in place of the moved part.
The type path and the list of field bindings still come from the source.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes StateProof StateProof.Extend

private theorem fields_unchanged {g : Tree → Tree} (prod : ∀ k, (g k).prod = k.prod)
    (same : ∀ k, k.prod = "fieldbind_list" → g k = k) (ks : List Tree) :
    (ks.map g).filter (·.prod == "fieldbind_list") = ks.filter (·.prod == "fieldbind_list") := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, prod, ih]
    by_cases is : k.prod = "fieldbind_list"
    · rw [same k is]
    · simp [is]

theorem second_binders {t p : Tree} {scope : List (String × String)} {move : PartMove}
    (root : RootTypes.Root t) (kind : t.prod = "let_stmt") (mem : p ∈ t.kids) (place : p.prod = "place")
    (moves : partMove? scope t = some move) {fuel : Nat} (enough : 2 ≤ fuel) :
    OneList move.stmt.kids ∧ fieldsBound move.stmt.kids = fieldsBound t.kids ∧
      namedType fuel move.stmt.kids = destructuredPath t := by
  obtain ⟨g, shape, prod, same⟩ := let_moved root moves kind
  have fields : move.stmt.kids.filter (·.prod == "fieldbind_list") = t.kids.filter (·.prod == "fieldbind_list") := by
    rw [shape]
    exact fields_unchanged prod (fun k is => same k (by rw [is]; decide) (by rw [is]; decide)
      (by rw [is]; decide)) _
  refine ⟨?_, by unfold fieldsBound; rw [fields], ?_⟩
  · unfold OneList
    simp only [← List.head?_filter, fields]
    simpa only [OneList, ← List.head?_filter] using one_list root kind
  · rw [← named_path root kind mem place enough, shape]
    have leaf : ∀ y, g (.leaf y) = .leaf y := fun y => same (.leaf y)
      (show ("" == "call") = false by decide) (show letRights.contains "" = false by decide)
      (show ("" == "place") = false by decide)
    obtain ⟨k, first, rest, eq, ⟨x, rfl, _⟩ | ⟨tl, rfl⟩⟩ := let_apart root kind mem place
    · simp only [eq, Tree.kids, List.map_cons, leaf, namedType]
    · have path := same (.node "type_path" tl) (show ("type_path" == "call") = false by decide)
        (show letRights.contains "type_path" = false by decide) (show ("type_path" == "place") = false by decide)
      simp only [eq, Tree.kids, List.map_cons, leaf, path, namedType]

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- The temporary names the type of the place from which the first row
moved the value. A missing version cannot supply a formed read. -/
theorem Here.held_place_named (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    {p : Tree} {y : Tok} (held : move.held.lookup y.text = some (.node "atom" [wordLeaf "move", p]))
    (moved : (movedPart? (.node "atom" [wordLeaf "move", p])).isSome = true)
    {t : (R.setting src).Ty} (typed : (R.stateParams src).exprTy fn f.point.pos (placeExpr p) = some t)
    {fuel : Nat} {tag : String} :
    PlaceNamed R src f st0 (secondReads R src fn f.point move) fuel
      (.node "place" [.node "pbase" [.leaf y]]) tag t := by
  intro near acts q value _ gives whole edge
  obtain ⟨wf, formed, wanted⟩ := edge_rooted accepts reads laws h.fn_ edge
  obtain ⟨rootTy, _, map⟩ := RootTypes.map_read reads h.mem
  have here := (h.listed accepts reads).2.2
  have mem : move ∈ heldMoves (R.params src) (R.source src) fn f.point.pos (SPt.of f.point).phase := by
    change move ∈ heldMoves _ _ _ _ f.point.phase
    unfold heldMoves
    rw [h.stands]
    dsimp only
    rw [← h.named, none_]
    exact Option.mem_toList.2 moves
  have names := held_at reads h.mem map wf wanted mem
  have rooted : Rooted (secondReads R src fn f.point move) (nameTy (R.stateParams src) fn f.point.pos move rootTy) st0 := by
    rcases names.same with H | gone
    · exact second_rooted reads h.mem map here wf wanted mem H
    refine rooted_by (words reads h.mem) here (roots_typed reads h.mem map.toMapGiven wf wanted)
      names.atoms (fun _ free => nameTy_scope free) ?_ (fun _ => rfl) rfl
    intro x a ha ver ty hv _
    rw [gone (x, a) (StateProof.mem_of_lookup _ ha)] at hv
    cases hv
  have named : nameTy (R.stateParams src) fn f.point.pos move rootTy y.text = some t := by
    unfold nameTy
    rw [held]
    show operandTy (R.stateParams src) fn f.point.pos (heldAtom (.node "atom" [wordLeaf "move", p])) = some t
    unfold heldAtom
    rw [ite_eq_left moved]
    exact typed
  obtain ⟨u, read, same⟩ := place_value laws gives whole wf formed rooted (o := some t) (by
    refine ⟨fun x steps held path t' u' hk below start walk => ?_, fun x above s rest _ _ _ _ _ _ _ hk => ?_⟩
    · have hk : [Tree.node "pbase" [.leaf y]] = .node "pbase" [.leaf x] :: steps := hk
      cases hk
      obtain ⟨off, as⟩ := below
      have off : held = false := off.symm
      subst off
      have start : nameTy (R.stateParams src) fn f.point.pos move rootTy y.text = some t' := start
      rw [named] at start
      cases start
      cases path with
      | nil => exact walk
      | cons _ _ => exact absurd as (fun h => h)
    · have hk : [Tree.node "pbase" [.leaf y]] = .node "pbase" [.leaf x] :: (above ++ s :: rest) := hk
      have impossible := (List.cons.inj hk).2
      cases above <;> cases impossible)
  cases same
  exact read

end Kernel.FormsProof
