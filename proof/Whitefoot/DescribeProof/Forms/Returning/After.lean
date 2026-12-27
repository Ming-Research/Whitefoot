import Whitefoot.DescribeProof.Forms.Returning.Propagating
import Whitefoot.DescribeProof.Forms.Slots

/-!
# A return and a propagation resumed (part L8, #2124)

Where the expression of a return or a propagation enters a function or makes an
object, the statement goes on at its phase 1, whose row takes the value out of
the slot `#result` first (`does_take`). No act of the point's edges names the
slot, so the rest is that of a row that evaluated the expression where it
stands: `returns_after` and `propagates_after`.
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## The edges and the rows -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option ActId} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

theorem after_edges (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (named : ((declaredCall? prm sp src e).isSome || (objectOf prm src e).isSome) = true) :
    ∃ info, stmtEdges prm sp src fn ⟨name, pos, 1, caller⟩ s rd fuel =
      returningEdges prm src fn ⟨name, pos, 1, caller⟩ s (some { value := s!"{pos}.0 {"result"}", info }) [] := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  refine ⟨{ mayHold := match e.kids with
    | [.node "call" ck] =>
      match resolveCall prm src (.node "call" ck) with
      | .construction tag _ => some [tag]
      | _ => none
    | _ => none }, ?_⟩
  have twelve : (12 == 4) = false := rfl
  have nine : (9 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  unfold returningEdges
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · simp only [stmtEdges, early1, test, kind, leavesVia, atomic, twelve, Option.getD_none, Option.toList_some,
      List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  · by_cases joins : startsWhole fn.body = true
    · simp only [stmtEdges, early1, test, kind, leavesVia, atomic, joins, nine, Option.getD_none, Option.toList_some,
        List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases owes : (prm.release ⟨name, pos, 1, caller⟩ ([], 0) (returnScope posInfo fn s pos 1
          (takenAt prm src fn.name fn.body s pos 1))).isEmpty = true
      · simp only [stmtEdges, early1, test, kind, one, named, leavesVia, atomic, joins, owes, Option.getD_none,
          Option.toList_none, List.map_nil, List.isEmpty_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · simp only [stmtEdges, early1, test, kind, leavesVia, atomic, joins, owes, four, Option.getD_none,
          Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl

theorem after_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "return_stmt") :
    ∃ copy, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 1, caller⟩ act fn pi =
      takeOne (Place.binding act (hiddenName "result" pos)) copy fun h =>
        returningRow prm src fn ⟨name, pos, 1, caller⟩ act pi.stmt [h] := by
  have zero : (1 == 0) = false := rfl
  have sixteen : (1 == 16) = false := rfl
  have seventeen : (1 == 17) = false := rfl
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold returningRow
    simp only [stmtRow, early1, kind, zero, sixteen, seventeen, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem propagating_after_edges (kind : s.prod = "let_stmt") (noValue : valueForm? s = none)
    (passed : (propagated? s).isSome = true) {x : String} (binds : bindsAfter s = [x]) :
    stmtEdges prm sp src fn ⟨name, pos, 1, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 1, caller⟩ [] 0 (followingWith fn.body pos)
          ([] ++ succeeding pos 1 x s!"{pos}.0 {"result"}") none [] ++
        returningEdges prm src fn ⟨name, pos, 1, caller⟩ s (failedExit sp fn pos)
          ([] ++ failing pos 1 (failureOf sp fn) s!"{pos}.0 {"result"}") 1 := by
  have test : testKind? s = none := by simp [testKind?, noValue, kind]
  have twelve : (12 == 4) = false := rfl
  have nine : (9 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  have other : ("let_stmt" == "return_stmt") = false := by decide +kernel
  unfold returningEdges
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · simp only [stmtEdges, early1, test, kind, passed, binds, leavesVia, atomic, twelve, Option.getD_none,
      Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  · by_cases joins : startsWhole fn.body = true
    · simp only [stmtEdges, early1, test, kind, passed, binds, leavesVia, atomic, joins, nine, Option.getD_none,
        Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases owes : (prm.release ⟨name, pos, 1, caller⟩ ([], 0) (returnScope posInfo fn s pos 1
          (takenAt prm src fn.name fn.body s pos 1))).isEmpty = true
      · simp only [stmtEdges, early1, test, kind, passed, binds, leavesVia, atomic, joins, owes, other,
          Option.getD_none, Option.toList_none, List.map_nil, List.isEmpty_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · simp only [stmtEdges, early1, test, kind, passed, binds, leavesVia, atomic, joins, owes, four,
          Option.getD_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl

theorem propagating_after_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "let_stmt")
    (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs : Tree}
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (right : (k :: .leaf x :: rest).find? (·.prod == "propagate_let_rhs") = some rhs) :
    ∃ copy, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 1, caller⟩ act fn pi =
      takeOne (Place.binding act (hiddenName "result" pos)) copy fun h =>
        settling prm src fn ⟨name, pos, 1, caller⟩ act pi.stmt x.text pi.next h := by
  have zero : (1 == 0) = false := rfl
  refine ⟨?_, ?_⟩
  rotate_left
  · unfold settling returningRow
    simp only [stmtRow, early1, kind, form, noValue, kids, ordinary, right, zero, Bool.false_eq_true, ↓reduceIte]
    rfl

end Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent} {s0 : Tree}

/-- **A return whose value a call returned or an object's operation made.**

- `taken`, `free`: the row takes the value out of the slot `#result`, a place of
  which no reference selects.
- `slot`, `owned`: the slot holds what the acts named `result` [EXEC], which is no
  reference. -/
theorem returns_after (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 1 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "return_stmt") {e : Tree} (one : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (named : ((declaredCall? (R.params src) (R.stateParams src) (R.source src) e).isSome ||
      (objectOf (R.params src) (R.source src) e).isSome) = true)
    (taken : takenNames (R.params src) (R.source src) name pi.stmt pos = [hiddenName "result" pos])
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 1, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 1, none⟩ f.readAct fn pi) a.store
      acc := by
  obtain ⟨info, edges⟩ := after_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn)
    (name := name) (pos := pos) (caller := none) (rd := rd) (fuel := fuel) kind one named
  obtain ⟨copy, steps⟩ := after_row (prm := R.params src) (src := R.source src) (fn := fn) (name := name) (pos := pos)
    (caller := none) (act := f.readAct) kind
  have stood := begun.stood
  rw [steps] at stood ⊢
  refine does_take row.plain free owned stood fun h' t acc got past => ?_
  refine h.does_beside row (.inr (.inl rfl)) edges rootless_nil begun.along past.path
    (sameOn_fewer past.aside fun r off z mem => off z (List.mem_append_right _ (by rw [taken]; exact mem)))
    past.valid past.entries fun y rs is values v holds covers => ?_
  obtain rfl := Option.some.inj is
  match rs, values with
  | [], values => cases values
  | [r], values =>
    obtain rfl := (List.cons.inj values).1
    exact slot _ got v holds covers
  | _ :: _ :: _, values => cases values

/-- **A propagation whose outcome a call returned.** Its premises are those of
`propagates` and `returns_after`. -/
theorem propagates_after (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 1 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none)
    {k : Tree} {x : Tok} {rest : List Tree} (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs : Tree}
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (right : (k :: .leaf x :: rest).find? (·.prod == "propagate_let_rhs") = some rhs)
    (passed : (propagated? pi.stmt).isSome = true) (binds : bindsAfter pi.stmt = [x.text])
    (taken : takenNames (R.params src) (R.source src) name pi.stmt pos = [hiddenName "result" pos])
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (owned : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → h.targets = none)
    {ty : (R.setting src).Ty} (typed : st0.tyOf (st0.canon s!"{pos}.0 {"result"}") = some ty)
    (fits : ∀ w, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some (.owned w) →
      typedHeld (R.setting src) (.owned w) ty = true)
    (read : ∀ w, (R.setting src).typed w ty = true → OutcomeRead (R.setting src) (R.params src) (R.source src) ty
      (((R.stateParams src).declared fn.name).map (·.resultTy)) w)
    (spares : Spares st0 f.readAct a (outcomeName pos)) (unset : ¬ HasRoot st0 (outcomeName pos))
    (late : ∀ fn' pos', outcomeName pos ∉ rootsBefore fn' pos')
    (vacant : ∀ row t acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row t acc →
      ∀ h, t.root? (.binding f.readAct (outcomeName pos)) = some h → h.targets.isNone = true)
    (fresh : ∀ y ∈ takenNames (R.params src) (R.source src) name pi.stmt pos,
      y ≠ binderName x.text pos ∧ y ≠ outcomeName pos)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 1, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 1, none⟩ f.readAct fn pi) a.store
      acc := by
  have next : pi.next = followingWith fn.body pos := row.next
  have edges := propagating_after_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src)
    (fn := fn) (name := name) (pos := pos) (caller := none) (rd := rd) (fuel := fuel) kind noValue passed binds
  rw [← next] at edges
  have edge : OnEdge R src f st0 [] := by
    have listed := row.listed
    have some_ := row.some_
    rw [edges] at listed some_
    by_cases goes : mkEdge fn ⟨name, pos, 1, none⟩ [] 0 pi.next
        (([] : List (Act (R.setting src))) ++ succeeding pos 1 x.text s!"{pos}.0 {"result"}") none [] = []
    · rw [goes, List.nil_append] at some_
      exact (returning_onEdge_any (fun e mem => listed e (List.mem_append_right _ mem)) some_).before
    · exact onEdge_begins (fun e mem => listed e (List.mem_append_left _ mem)) goes plain_nil
  obtain ⟨copy, steps⟩ := propagating_after_row (prm := R.params src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := none) (act := f.readAct) kind form noValue kids ordinary right
  have stood := begun.stood
  rw [steps] at stood ⊢
  refine does_take row.plain free owned stood fun o t acc got past => ?_
  cases o with
  | owned w =>
    refine settles h row (.inr (.inl rfl)) edges rootless_nil edge begun.along (aside := [hiddenName "result" pos])
      (fun y mem => by rw [taken]; exact mem) past.path past.aside past.valid typed (slot _ got) (fits w got)
      (read w (Bool.and_eq_true_iff.1 (fits w got)).2)
      spares unset late (fun y mem h' at_ => ?_) fresh
    rcases List.mem_cons.1 mem with is | mem
    · rw [is] at at_
      exact vacant _ _ _ past.path h' at_
    · rw [List.mem_singleton.1 mem] at at_
      rcases past.emptied.slot with ⟨gone, _⟩ | same
      · rw [gone] at at_
        cases at_
      · have got : a.store.root? (.binding f.readAct (hiddenName "result" pos)) = some (.owned w) := got
        rw [same, got] at at_
        obtain rfl := Option.some.inj at_
        rfl
  | _ => exact does_outside fun owner => absurd owner forwarded_apart

end FormsProof

end Kernel
