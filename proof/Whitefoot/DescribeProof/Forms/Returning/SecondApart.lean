module

public import Whitefoot.DescribeProof.Forms.Returning.SecondKinds

/-!
# Destructuring a held value (#2124)

The rewritten let reads the temporary in place of the moved part.
The type path and the list of field bindings still come from the source.
-/

@[expose] public section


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
    (kind : s0.stmt.prod = "let_stmt")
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
    rw [SPt.of_plain h.caller]
    unfold heldMoves
    rw [h.stands]
    dsimp only
    rw [← h.named, none_]
    apply Option.mem_toList.2
    simp [statementMove?, stagedList?, kind, moves]
  have names := held_at reads h.mem map wf wanted mem
  have rooted : Rooted (secondReads R src fn f.point move) (nameTy (R.stateParams src) fn f.point.pos move rootTy) st0 := by
    rcases names.same with H | gone
    · exact second_rooted reads h.mem map here wf wanted mem H
    refine rooted_by none (words reads h.mem) here (roots_typed reads h.mem map.toMapGiven wf wanted)
      names.atoms (fun _ free => nameTy_scope free) ?_ (fun _ => rfl) rfl
    intro x a ha ver ty hv _
    simp only [saveIndex, SPt.of_plain h.caller, h.stands, Option.bind_some, ← h.named, none_, Option.map_none] at gone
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

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

open DeliveryProof in
theorem Here.second_apart (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (kind : s0.stmt.prod = "let_stmt") {p : Tree} (mem : p ∈ s0.stmt.kids) (place : p.prod = "place")
    {pi : PosInfo} {fuel : Nat} (stmt : pi.stmt = move.stmt) (enough : 2 ≤ fuel)
    (row : AtRow R src env start m prior s f st0 strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
      (secondReads R src fn f.point move) fuel move.written)
    (reads : PlaceReads R src m prior s f st0 inputs strand fn (secondReads R src fn f.point move) fuel move.written)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi []
      (R.reading src m prior s f) inputs) :
    Takes R src m prior s f st0 inputs strand fn ⟨fn.name, f.point.pos, 0, none⟩ pi
      (secondReads R src fn f.point move) fuel m.store [] := by
  have here := (h.listed premises.accepts premises.reads).2.2
  have derived := stmt_derived premises.reads h.mem h.stands
  have top := root_of derived
  obtain ⟨test, form, _⟩ := row_apart (fn := fn) (pos := f.point.pos) derived kind mem place
  rw [rowStmt_some moves] at test form
  obtain ⟨one, fieldsEq, path⟩ := second_binders top kind mem place moves enough
  obtain ⟨e, he, _⟩ := partMove_moves moves
  obtain ⟨moved, rows⟩ := apart_moves derived.self kind mem place he
  obtain rfl := place_operand top kind mem place he
  obtain ⟨z, held, atom, part, shape⟩ := lone_operand (a := .node "atom" [wordLeaf "move", p]) moves rows rfl
  have lookup : move.held.lookup z.1 = some (.node "atom" [wordLeaf "move", p]) := by
    obtain ⟨x, a⟩ := z
    rw [held, ← atom, List.lookup_cons, beq_self_eq_true]
  obtain ⟨target, _⟩ := apart_operand derived.self kind mem place moved z.1
  have kids : move.stmt.kids = (withRowExprs s0.stmt [.node "expr" [moveOf z.1]]).kids := congrArg Tree.kids shape
  rw [← kids] at target
  have found := place_found top kind mem place
  refine destructure_takes row reads (by rw [stmt, Formed.partMove_prod moves, kind]) (by rw [stmt]; exact test)
    (k := "let_stmt") (by rw [stmt]; exact form) (p := .node "place" [.node "pbase" [wordLeaf z.1]])
    (by rw [stmt]; exact target) (.inr (.inl rfl)) rfl (by rw [stmt]; exact one) (fun tag fields callee some_ => ?_)
    (fun _ acts q root gives edge direct at_ => ?_) begun
  · rw [stmt, path] at callee
    rw [stmt, fieldsEq] at some_ ⊢
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨fb, hfb, binds⟩ := List.mem_filterMap.1 hb
    obtain ⟨fld, y, bt, hk⟩ : ∃ fld y bt, fb.kids = [.leaf fld, y, .leaf bt] := by
      unfold bindOf at binds
      split at binds
      · next fld y bt hk => exact ⟨fld, y, bt, hk⟩
      · cases binds
    obtain ⟨_, _, map⟩ := RootTypes.map_read premises.reads h.mem
    obtain ⟨t, _, typed, _⟩ := part_typed premises.reads h.mem map here h.stands kind mem place hfb hk
    obtain ⟨fl, hl, _⟩ := List.mem_flatMap.1 hfb
    have has : hasNode s0.stmt.kids "fieldbind_list" = true :=
      List.any_eq_true.2 ⟨fl, (List.mem_filter.1 hl).1, (List.mem_filter.1 hl).2⟩
    obtain ⟨struct, names⟩ := premises.reads.places.destructured fn h.mem (f.point.pos, s0)
      (List.mem_filterMap.2 ⟨_, here, by rw [h.stands]; rfl⟩) has kind p tag fields t found callee typed
    exact ⟨names, t, h.held_place_named premises.accepts premises.reads premises.laws none_ moves kind
      (y := { shape := .lower, text := z.1, start := 0, stop := 0 }) lookup part typed, struct⟩
  · obtain ⟨wf, formed, _⟩ := edge_rooted premises.accepts premises.reads premises.laws h.fn_ edge
    obtain ⟨_, look⟩ := direct_root gives direct at_
    exact ((states_referents premises.laws (acceptedCodeFormed R src premises.accepts premises.reads)
      (Formed.accepted_wellFormed R src premises.accepts premises.reads premises.laws) _ _ h.state).acts
        premises.laws wf formed).own ((reads_own premises.reads h.mem row.reads).2 _ _ look)

/-- The held place is consumed before the bindings leave. The rewritten
edge goes to the same successor as the source let. -/
theorem Here.second_apart_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (expressions : ExpressionsTake R src env start m prior)
    (placeReads : ReadsAtFoundPlaces R src env start m prior)
    (now : R.Described src env start (m :: prior))
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (ret : move.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (jumps : PlainJump R src m f strand)
    (kind : s0.stmt.prod = "let_stmt") {p : Tree} (mem : p ∈ s0.stmt.kids) (place : p.prod = "place") :
    ReturningStep R src m prior s f strand fn st0 inputs := by
  obtain ⟨test, form, target⟩ := row_apart (fn := fn) (pos := f.point.pos)
    (stmt_derived H.base.reads h.mem h.stands) kind mem place
  rw [rowStmt_some moves] at test form target
  refine h.second_noncall H.base expressions H.writes none_ moves second ret passed jumps ?_
  intro pi fuel stmt enough row begun
  refine ⟨h.spent_apart H.base H.free H.reach expressions H.writes none_ moves second kind mem place form jumps,
    opening_of_takes <| h.second_apart H.base none_ moves kind mem place stmt enough row
      (placeReads now _ _ _ inputs _ _ _ _ _ _ row.atReads fuel (Nat.le_refl _)) begun, ?_⟩
  rw [stmt]
  exact first_lands (by simp [Formed.prodAt, h.stands, Formed.partMove_prod moves]) rfl
    (.inr (.inr ⟨test, (Formed.partMove_prod moves).trans kind, form, target⟩))

end Kernel.FormsProof
