module

public import Whitefoot.DescribeProof.ObjectSites
public import Whitefoot.DescribeStatements.Premises

/-! # Types at object creation

The symbolic code lists creations even when no execution visits them.
Recover the argument from the edge that supplied the listing. Its source
point determines the reading, while every node at the same symbolic point
must agree with that reading.
-/

@[expose] public section


namespace Kernel.DescribeProof.ObjectRows

open OwedRows CallEdges EntryCalls

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {pt : SourcePt} {P : Prop}

def Origin (P : Prop) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.object ≠ none → P

private theorem empty : Origin P ([] : List (SymEdge σ)) := fun _ h => by cases h

private theorem plain {est : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} :
    Origin P (mkEdge f pt est k q acts call owns) := by
  intro e he obj
  obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.mp he
  cases call <;> exact (obj rfl).elim

private theorem both {a b : List (SymEdge σ)} (ha : Origin P a) (hb : Origin P b) :
    Origin P (a ++ b) := by
  intro e he
  exact (List.mem_append.mp he).elim (ha e) (hb e)

private theorem eachEdge {α : Type} {xs : List α} {g : α → List (SymEdge σ)}
    (h : ∀ x, Origin P (g x)) : Origin P (xs.flatMap g) := by
  intro e he
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp he
  exact h x e hx

set_option maxHeartbeats 4000000 in
private theorem stmt_origin {s : Tree} {rd : ActReads σ} {fuel : Nat} :
    Origin (pt.phase = 0 ∧ ∃ e op a, RowCall s e ∧ objectOf prm src e = some (op, [a]))
      (stmtEdges prm sp src f pt s rd fuel) := by
  let Q := pt.phase = 0 ∧ ∃ e op a, RowCall s e ∧ objectOf prm src e = some (op, [a])
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ k q acts call owns, Origin Q (edge k q acts call owns) := fun _ _ _ _ _ => plain
  have hWith : ∀ est k q dc after, Origin Q (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · exact plain
    · exact empty
  have hCall : ∀ k q dc after, Origin Q (callEdge k q dc after) := hWith []
  have hBranches : ∀ acts c, Origin Q (branches acts c) := fun _ _ => both plain plain
  have hArms : ∀ acts after v m, Origin Q (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    refine eachEdge ?_
    rintro ⟨⟨_, _⟩, _⟩
    exact plain
  have hEnding : ∀ k acts call, Origin Q (ending k acts call) := by
    intro k acts call ed mem obj
    simp only [ending] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact (obj rfl).elim
  have hReturning : ∀ k acts, Origin Q (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact eachEdge fun ⟨_, _⟩ => plain
  have hReturnCall : ∀ k dc after, Origin Q (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact empty
    · exact eachEdge fun ⟨_, _⟩ => hCall _ _ _ _
  have hStart : ∀ q e, Origin Q (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · intro ed mem obj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact hEdge _ _ _ _ _ x hx obj
    · exact empty
  have hApart : ∀ es, apart = some es → Origin Q es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first | exact empty | exact hEdge _ _ _ _ _ | split | dsimp only
    · cases h
  have hObject : ∀ q e name holder after, pt.phase = 0 → RowCall s e →
      Origin Q (objectEdge q e name holder after) := by
    intro q e name holder after zero at_
    simp only [objectEdge]
    split
    · exact fun _ _ _ => ⟨zero, e, _, _, at_, by assumption⟩
    · exact empty
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  split
  · exact hEdge _ _ _ _ _
  split
  all_goals
    with_reducible repeat' first
      | exact empty
      | exact hEdge _ _ _ _ _
      | exact hCall _ _ _ _
      | exact hStart _ _
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturnCall _ _ _
      | exact hApart _ rfl
      | apply both
      | (refine eachEdge ?_
         rintro ⟨⟨_, _⟩, _⟩
         exact hWith _ _ _ _ _)
      | (refine hObject _ _ _ _ _ (by assumption) ?_
         first
         | exact call_bound (by assumption) (by first | assumption | with_unfolding_all assumption)
         | exact call_assigned (by assumption) (by assumption)
         | exact call_given (by assumption) (by assumption)
         | exact call_alone (by assumption) (by assumption)
         | exact call_returned (by assumption) (by assumption))
      | split
      | dsimp only

private theorem list_origin {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool} :
    Origin (∃ e, es[i]? = some e ∧
      ((partMove? rd.names (.node "return_stmt" [e]) = none ∧ ∃ op a, objectOf prm src e = some (op, [a])) ∨
       (∃ m, partMove? rd.names (.node "return_stmt" [e]) = some m ∧ second = true ∧
         ∃ op a, objectOf prm src ((rowExprs m.stmt).headD e) = some (op, [a]))))
      (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  dsimp only
  split
  · exact empty
  · rename_i e he
    dsimp only [listedItem, ListedItem.evaluated]
    split
    · rename_i whole
      repeat' first
        | with_reducible exact empty
        | with_reducible exact plain
        | (exact fun _ _ _ => ⟨e, he, .inl ⟨whole, _, _, by assumption⟩⟩)
        | split
        | dsimp only
    · rename_i m moved
      split
      · rename_i later
        repeat' first
          | with_reducible exact empty
          | with_reducible exact plain
          | (exact fun _ _ _ => ⟨e, he, .inr ⟨m, moved, later, _, _, by assumption⟩⟩)
          | split
          | dsimp only
      · split
        · exact plain
        · exact empty

private theorem edge_argument {ed : SymEdge σ} (caller : pt.caller = none)
    (own : ed ∈ symEdgesOf prm sp src f pt) (obj : ed.object ≠ none)
    {bound : List (String × Owned)} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) :
    ∃ rd fuel w a, Argued prm sp src f pt rd fuel w a := by
  unfold symEdgesOf at own
  split at own
  · cases own
  · rename_i s0 stands
    have here : pt.pos ∈ fnPositions f := mem_bodyPositions stands
    have derived := RootTypes.stmt_derived reads hf stands
    have held : ∀ m ∈ heldMoves prm src f pt.pos pt.phase, RootTypes.HeldAtoms m.held :=
      fun m hm x hx => by
        have h := RootTypes.held_reads (RootTypes.body_derived reads hf) stands hm x hx
        exact ⟨h.1, h.2.1⟩
    dsimp only at own
    cases stage : listStage? prm src f.name s0.stmt pt.phase with
    | some triple =>
      obtain ⟨es, i, second⟩ := triple
      simp only [stage] at own
      obtain ⟨e, there, whole | taken⟩ := list_origin ed own obj
      · obtain ⟨still, op, a, object⟩ := whole
        exact ⟨_, _, _, _, argued_listed here stands derived stage there still object⟩
      · obtain ⟨m, moved, rfl, op, a, object⟩ := taken
        refine ⟨_, _, _, _, argued_taken here stands derived caller stage there moved (held m ?_) object⟩
        rw [RootTypes.stage_held stands stage, there, Option.bind_some, moved]
        exact List.mem_singleton.mpr rfl
    | none =>
      simp only [stage] at own
      split at own
      · rename_i still
        obtain ⟨zero, e, op, a, at_, object⟩ := stmt_origin ed own obj
        exact ⟨_, _, _, _, argued_first here stands derived stage zero
          ((statementMove_at_zero zero stage _).symm.trans still) at_ object⟩
      · rename_i m moved
        split at own
        · split at own
          · cases List.mem_singleton.mp own
            exact (obj rfl).elim
          · cases own
        · rename_i later
          split at own
          · rename_i second
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp own
            have has : x.object ≠ none := by
              split at obj <;> exact obj
            obtain ⟨_, e, op, a, at_, object⟩ := stmt_origin x hx has
            refine ⟨_, _, _, _, argued_second here stands derived caller stage (eq_of_beq second) moved
              (held m ?_) at_ object⟩
            rw [RootTypes.unstaged_held stands stage, moved]
            exact List.mem_singleton.mpr rfl
          · exact (later (beq_iff_eq.mpr (stmt_origin ed own obj).1)).elim

end Kernel.DescribeProof.ObjectRows

namespace Kernel

/-- Each resolved node for this symbolic point must agree with the mapped
type of the argument. Two distinct source points can share a symbolic point. -/
def CreationArgumentsAgree {T : Type} (resolve : SourcePt → Option (Node T)) (q : SPt)
    (arg : Option T) : Prop :=
  ∀ p node y from_ own, SPt.of p = q → resolve p = some node →
    node.evs.getLast? = some (.share y from_ own) → arg = some own

namespace DescribeProof.ObjectRows

open RootTypes
open _root_.Kernel.DescribeProof.Formed (liveEdges)

variable {R : Reader} {src : SourceProgram}

def creationNode (w : Witness R) (src : SourceProgram) (p : SourcePt) : Option (Node R.BodyTy) :=
  (w.nodeOf.node p).bind fun kn => ((R.bodies src)[kn.1]?).bind fun b => b.nodes[kn.2]?

/-- What translation must give for the argument of each creation. This
compares only the source reading and the events of the resulting bodies. -/
def CreationReading (w : Witness R) (src : SourceProgram) : Prop :=
  ∀ f ∈ (R.source src).fns, ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
    e.object ≠ none → ∀ rd fuel written a,
    Argued (R.params src) (R.stateParams src) (R.source src) f e.src rd fuel written a →
    CreationArgumentsAgree (creationNode w src) (SPt.of e.src) ((rd.exprTy (atomExpr a)).bind (R.ownType src))

theorem created {w : Witness R} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (agree : CreationReading w src)
    (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
    (k n : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy)
    (listed : (SPt.of p, acts, x) ∈ (R.symbolic src).objects) (state : R.stateAt src (SPt.of p) = some st)
    (at_ : w.nodeOf.node p = some (k, n)) (body : (R.bodies src)[k]? = some b) (get : b.nodes[n]? = some node) :
    CreationTypesAgree (R.ownType src) (st.applyAll acts) x node := by
  rw [symbolic_objects] at listed
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.mp listed
  rw [part_objects reads hf] at mem
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨as, v⟩, obj, eq⟩ := Option.map_eq_some_iff.mp eq
  have eq : (SPt.of e.src, as, v) = (SPt.of p, acts, x) := eq
  obtain ⟨same, pair⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  obtain ⟨own, named, caller⟩ := Formed.edge_from (.inl he)
  have has : e.object ≠ none := by rw [obj]; exact Option.some_ne_none _
  obtain ⟨rd, fuel, written, a, argued⟩ := edge_argument caller own has reads hf
  have maps := agree f hf e he has rd fuel written a argued p node
  obtain ⟨_, _, _, _, _, nm, made, prefixEq, value⟩ := (argued.edges e own).acts
  cases obj.symm.trans made
  obtain ⟨tree, reading, _⟩ := argued.reads
  have typed := argued.typed
  obtain ⟨ak, rfl⟩ := node_of argued.atom (by decide)
  have gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel nm
      (atomExpr (.node "atom" ak)) = some (as, v) := by
    unfold exprActs
    exact value
  obtain ⟨taken, begins, _, transfer⟩ := Formed.edge_coded accepts reads hf (.inl he)
  obtain ⟨after, takenEq⟩ := begins.1 as _ prefixEq (Formed.atom_rootless value).plain
  rw [← same] at state
  rw [takenEq, state] at transfer
  have formed := (formed_append (transfers_formed R src accepts reads _ st _ transfer)).1
  obtain ⟨wf, wanted⟩ := (coded R src accepts reads laws hf).along _ st _ [] (as ++ after) transfer named rfl
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads hf
  obtain ⟨u, arg, actual⟩ := row_typed reads laws hf map reading
    (fun _ h => held_at reads hf map wf wanted h)
    (roots_typed reads hf map.toMapGiven wf wanted) wf typed gives formed
  intro ty y from_ t lookup share
  have resolve : creationNode w src p = some node := by
    simp only [creationNode, at_, Option.bind_some, body, get]
  have result := maps y from_ t same.symm resolve share
  rw [arg, Option.bind_some, Option.some.inj (actual.symm.trans lookup)] at result
  exact result

end DescribeProof.ObjectRows
end Kernel
