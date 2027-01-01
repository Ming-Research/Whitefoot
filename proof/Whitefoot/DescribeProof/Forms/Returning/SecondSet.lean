module

public import Whitefoot.DescribeProof.Forms.Returning.SecondKinds
public import Whitefoot.DescribeProof.Forms.PlainRows

/-!
# Assignment after a partial move (#2124)

The right side uses the held values. The target retains its written base
and offsets. Only its base needs a lookup in the extended scope to show
that the source gives it a type.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes
open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

theorem Here.second_assignment (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (kind : s0.stmt.prod = "set_stmt") {p e : Tree} {fuel : Nat}
    (listed : (move.stmt, secondReads R src fn f.point move, fuel, f.point.pos, move.written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (target : move.stmt.kids.find? (·.prod == "place") = some p)
    (expr : move.stmt.kids.find? (·.prod == "expr") = some e) :
    AssignsTyped R src st0 (secondReads R src fn f.point move) fuel p e ∧
    ∀ tag v ws, targetActs (secondReads R src fn f.point move) fuel tag v p = some ws →
      ((secondReads R src fn f.point move).exprTy e).isSome = true := by
  obtain ⟨p', e', S⟩ := set_second reads h.mem h.stands kind moves
  have hp := Option.some.inj (S.target.symm.trans target)
  have he := Option.some.inj (S.expr.symm.trans expr)
  subst p' e'
  let rd := secondReads R src fn f.point move
  obtain ⟨_, _, here⟩ := h.listed accepts reads
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads h.mem
  have whole := unguarded (grown_at reads h.mem h.stands) (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have place := found_prod S.target0
  have there := kid_place here h.stands whole (List.mem_of_find?_eq_some S.target0) live place
  have inside := kid_typed here h.stands whole (List.mem_of_find?_eq_some S.expr0) live (found_prod S.expr0)
  have passes := target_passed here h.stands reads.types h.mem kind S.target0 S.expr0
  have fit : Each Fit p := ((typed_fit reads h.mem _ there).kid (k := .node "atom" [p]) List.mem_cons_self).kid
    List.mem_cons_self
  constructor
  · intro tag tag' acts v ws value writes formed before act last
    obtain ⟨wf, typed⟩ := (RootTypes.coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
    have mem : move ∈ heldMoves (R.params src) (R.source src) fn f.point.pos f.point.phase := by
      unfold heldMoves
      rw [h.stands]
      dsimp only
      rw [← h.named, none_]
      apply Option.mem_toList.2
      simp [statementMove?, stagedList?, kind, moves]
    have rooted : Rooted rd (nameTy (R.stateParams src) fn f.point.pos move rootTy) st0 := by
      rcases (held_at reads h.mem map wf typed mem).same with H | gone
      · exact second_rooted reads h.mem map here wf typed mem H
      refine rooted_by none (words reads h.mem) here (roots_typed reads h.mem map.toMapGiven wf typed)
        S.atoms (fun _ free => nameTy_scope free) ?_ S.names S.refers
      intro x a ha ver ty hv _
      simp only [saveIndex, h.stands, Option.bind_some, ← h.named, none_, Option.map_none] at gone
      rw [gone (x, a) (StateProof.mem_of_lookup _ ha)] at hv
      cases hv
    have base := S.place_typed (prm := R.params src) (src := R.source src) fit
      (written_place reads laws h.mem map (scope_walks (prm := R.params src) (sp := R.stateParams src)
        (src := R.source src) (f := fn) (pos := f.point.pos)).types (written_none rfl) rfl place there)
    unfold targetActs at writes
    obtain ⟨⟨as, q⟩, found, rest⟩ := Option.bind_eq_some_iff.1 writes
    dsimp only at rest
    obtain ⟨act', gives, rest⟩ := Option.bind_eq_some_iff.1 rest
    cases rest
    rw [← List.append_assoc] at last
    obtain ⟨rfl, same⟩ := List.append_inj' last rfl
    cases same
    obtain ⟨f1, f2⟩ := formed_append formed
    have w1 := applyAll_wf laws wf f1
    rw [applyAll_append]
    refine RootTypes.target_written laws found gives w1 f2 (rooted.along laws wf f1 (Formed.expr_rootless value))
      base fun ty has => ?_
    have phase : (SPt.of f.point).phase = f.point.phase := by rw [SPt.of_plain h.caller]
    rw [← phase] at typed
    obtain ⟨pm, B, eq, walk, roots⟩ := row_walks reads h.mem listed
      (fun _ hm => held_at reads h.mem map wf typed hm) (roots_typed reads h.mem map.toMapGiven wf typed)
    obtain ⟨t, given, own⟩ := walk_typed reads laws h.mem map walk (e := e)
      (by rw [← eq]; exact inside) value wf f1 roots
    have same : t = ty := Option.some.inj (given.symm.trans (passes ty has))
    subst t
    exact (keeps_acts laws w1 (formed_append f2).1).value own
  · intro tag v ws writes
    unfold targetActs at writes
    obtain ⟨⟨as, q⟩, found, _⟩ := Option.bind_eq_some_iff.1 writes
    have names : ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps →
        rd.names.lookup x.text = (scopeAt fn f.point.pos).lookup x.text := by
      intro x steps hk
      obtain ⟨_, _, _, word⟩ := place_shape (m := move) S.atoms (by rw [S.still]; exact fit) hk
      change (move.names f.point.pos ++ scopeAt fn f.point.pos).lookup x.text = _
      rw [lookup_append]
      unfold PartMove.names
      rw [lookup_names, not_held S.atoms word]
      rfl
    obtain ⟨ty, typed⟩ : ∃ ty, (R.stateParams src).exprTy fn f.point.pos (placeExpr p) = some ty := by
      cases p with
      | leaf _ => exact absurd (show "" = "place" from place) (by decide)
      | node pr ks =>
        have fixed := fixed_place (prm := R.params src) (sp := R.stateParams src) (src := R.source src)
          (rootTy := rootTy) (pageTy := pageTy) (f := fn) f.point.pos pr ks
        by_cases measured : (measured? (R.params src) (R.source src) (.node pr ks)).isSome = true
        · rw [ite_eq_left measured] at fixed
          obtain ⟨t, _, given⟩ := map.toMapGiven.expr there fixed
          exact ⟨t, given⟩
        · rw [ite_eq_right measured] at fixed
          cases chosen : entriesBorrow? ((R.params src).key (R.source src)) (.node pr ks) with
          | some _ =>
            obtain ⟨t, _, given⟩ := map.toMapGiven.expr there (fixed.trans (sourcePlaceTy_entries chosen))
            exact ⟨t, given⟩
          | none =>
            rw [sourcePlaceTy_plain chosen] at fixed
            obtain ⟨_, selected⟩ := acts_selected_base (sp := R.stateParams src) (rootTy := rootTy)
              (pageTy := pageTy) (f := fn) (pos := f.point.pos) names fit found
            obtain ⟨t, _, given⟩ := map.toMapGiven.expr there (fixed.trans selected)
            exact ⟨t, given⟩
    change ((R.stateParams src).exprTy fn f.point.pos (move.written e)).isSome = true
    rw [passes ty typed]
    rfl

end Kernel.FormsProof
