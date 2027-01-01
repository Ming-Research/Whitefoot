module

public import Whitefoot.DescribeProof.Forms.Holding
public import Whitefoot.DescribeProof.Forms.Returning.Packing
public import Whitefoot.DescribeProof.Forms.Returning.Single

/-!
# A return of several expressions (part L8, #2124)

Where none of its expressions has a row of its own, a return of several
evaluates them in one row, and the edges of its point make one value of theirs,
whose fields are the function's results (`several_edges`). `several_takes` says
that the row goes on, or ends the activation, as those edges do.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-- The one value of a result list, with the types `ty` a declared function
gives it: the act that makes it of the values `parts`. -/
def packing {σ : StateSetting} (fn : SourceFn) (name : String) (parts : List (List (Act σ) × String)) (ty : σ.Ty) :
    Act σ :=
  .construct name 0 ((fn.results.zip parts).map fun (r, _, v) => (.field r, v)) ty

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s : Tree} {es : List Tree} {rd : ActReads σ} {fuel : Nat}

theorem several_exit (kind : s.prod = "return_stmt") (listed : s.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e]) :
    statementExit prm sp src fn pos s = (((sp.declared fn.name).map (·.resultTy)).map fun _ =>
      { value := s!"{pos}.0 {"values"}", info := { mayHold := none } }) := by
  rcases es with _ | ⟨e, _ | ⟨_, _⟩⟩
  · simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, listed]
  · exact absurd rfl (several e)
  · simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, listed]

theorem several_edges (kind : s.prod = "return_stmt") (listed : s.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e]) {parts : List (List (Act σ) × String)}
    (gives : (es.zipIdx.mapM fun (e, i) => exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {s!"value {i}"}" e) =
      some parts) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel =
      returningEdges prm src fn ⟨name, pos, 0, caller⟩ s
        (((sp.declared fn.name).map (·.resultTy)).map fun _ =>
          { value := s!"{pos}.0 {"values"}", info := { mayHold := none } })
        (parts.flatMap (·.1) ++ ((sp.declared fn.name).map (·.resultTy)).toList.map
          (packing fn s!"{pos}.{0} {"values"}" parts)) := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  have twelve : (12 == 4) = false := rfl
  have fourteen : (14 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  unfold returningEdges packing
  rcases es with _ | ⟨e1, _ | ⟨e2, rest⟩⟩
  · by_cases atomic : (atomicAround fn.body pos).isSome = true
    · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, twelve, Option.getD_none,
        Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases joins : startsWhole fn.body = true
      · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, fourteen, Option.getD_none,
          Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · by_cases owes : (prm.release ⟨name, pos, 0, caller⟩ ([], 0) (returnScope posInfo fn s pos 0
            (takenAt prm src fn.name fn.body s pos 0))).isEmpty = true
        · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, owes, Option.getD_none,
            Option.toList_none, List.map_nil, List.isEmpty_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl
        · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, owes, four,
            Option.getD_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl
  · exact absurd rfl (several e1)
  · by_cases atomic : (atomicAround fn.body pos).isSome = true
    · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, twelve, Option.getD_none,
        Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases joins : startsWhole fn.body = true
      · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, fourteen, Option.getD_none,
          Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · by_cases owes : (prm.release ⟨name, pos, 0, caller⟩ ([], 0) (returnScope posInfo fn s pos 0
            (takenAt prm src fn.name fn.body s pos 0))).isEmpty = true
        · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, owes, Option.getD_none,
            Option.toList_none, List.map_nil, List.isEmpty_nil, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl
        · simp only [stmtEdges, early0, test, kind, listed, gives, leavesVia, routeReturn, atomic, joins, owes, four,
            Option.getD_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
          all_goals rfl

/-- Without acts for each of its expressions such a return has no edge. -/
theorem several_none (kind : s.prod = "return_stmt") (listed : s.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e])
    (gives : (es.zipIdx.mapM fun (e, i) => exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {s!"value {i}"}" e) =
      none) : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel = [] := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  rcases es with _ | ⟨e1, _ | ⟨e2, rest⟩⟩
  · simp only [stmtEdges, early0, test, kind, listed, gives, Option.getD_none, ↓reduceIte]
  · exact absurd rfl (several e1)
  · simp only [stmtEdges, early0, test, kind, listed, gives, Option.getD_none, ↓reduceIte]

theorem several_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "return_stmt")
    (listed : pi.stmt.kids.filter (·.prod == "expr") = es) (several : ∀ e, es ≠ [e]) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExprs prm src act pi.scope pi.fuel es
        (returningRow prm src fn ⟨name, pos, 0, caller⟩ act pi.stmt) := by
  rcases es with _ | ⟨e1, _ | ⟨e2, rest⟩⟩
  · simp only [stmtRow, early0, kind, listed, Bool.true_or, beq_self_eq_true, ↓reduceIte]
    all_goals rfl
  · exact absurd rfl (several e1)
  · simp only [stmtRow, early0, kind, listed, Bool.true_or, beq_self_eq_true, ↓reduceIte]
    all_goals rfl

end Edges

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {acc : List RowEvent} {s0 : Tree}

/-- The values of the parts, read in the order of the fields. -/
theorem packed_values {σ : StateSetting} (memo : List (String × Option Held)) (canon : String → String) :
    ∀ (rs : List String) (parts : List (List (Act σ) × String)) (ws : List Owned), rs.length = parts.length →
      ws.length = parts.length →
      (∀ (i : Nat) (p : List (Act σ) × String) (w : Owned), parts[i]? = some p → ws[i]? = some w →
        contentIn memo (canon p.2) = some (.owned w)) →
      (((rs.zip parts).map fun (r, _, v) => ((SStep.field r, v) : SStep × String)).map fun f => canon f.2).mapM
        (contentValue memo) = some ws
  | [], [], [], _, _, _ => rfl
  | r :: rs, p :: parts, w :: ws, one, two, each => by
    have here := StateProof.Growing.contentValue_of (each 0 p w rfl rfl)
    have rest := packed_values memo canon rs parts ws (Nat.succ.inj one) (Nat.succ.inj two)
      fun i p w atp atw => each (i + 1) p w atp atw
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.mapM_cons]
    show (contentValue memo (canon p.2)).bind _ = _
    rw [here, Option.bind_some, rest]
    rfl
  | [], _ :: _, _, one, _, _ => by cases one
  | _ :: _, [], _, one, _, _ => by cases one
  | _, [], _ :: _, _, two, _ => by cases two
  | _, _ :: _, [], _, two, _ => by cases two

/-- Each field of the packed result gets the value of the expression at
the same position. Keep the types in that order for `TypesRead.lists`. -/
theorem field_values {σ : StateSetting} (rd : ActReads σ) (ty : σ.Ty) :
    ∀ (es : List Tree) (rs : List String) (ws : List Owned), ws.length = es.length → ws.length = rs.length →
      (∀ p ∈ es.zip rs, ∃ t, fieldTyOf (σ := σ) (some ty) p.2 = some t ∧ rd.exprTy p.1 = some t) →
      (∀ p ∈ es.zip (ws.map Held.owned), ∀ t, rd.exprTy p.1 = some t → typedHeld σ p.2 t = true) →
      ∃ ts : List σ.Ty, rs.map (fieldTyOf (σ := σ) (some ty)) = ts.map some ∧ TypedAs σ ts ws
  | [], [], [], _, _, _, _ => ⟨[], rfl, rfl, fun _ mem => by cases mem⟩
  | e :: es, r :: rs, w :: ws, len, count, fields, fits => by
    obtain ⟨t, field, type⟩ := fields (e, r) List.mem_cons_self
    have typed : typedHeld σ (.owned w) t = true := fits (e, .owned w) List.mem_cons_self t type
    obtain ⟨ts, eq, size, each⟩ := field_values rd ty es rs ws (Nat.succ.inj len) (Nat.succ.inj count)
      (fun p mem => fields p (List.mem_cons_of_mem _ mem))
      (fun p mem => fits p (List.mem_cons_of_mem _ mem))
    refine ⟨t :: ts, ?_, congrArg Nat.succ size, ?_⟩
    · change fieldTyOf (σ := σ) (some ty) r :: _ = some t :: ts.map some
      rw [show fieldTyOf (σ := σ) (some ty) r = some t from field, eq]
    · intro p mem
      rw [List.zip_cons_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact (Bool.and_eq_true_iff.1 typed).2
      · exact each p mem
  | [], _, _ :: _, len, _, _, _ => by cases len
  | _ :: _, _, [], len, _, _, _ => by cases len
  | _, [], _ :: _, _, count, _, _ => by cases count
  | _, _ :: _, [], _, count, _, _ => by cases count

/-- For delayed returns inspect only the slots of an actual successful
row, after all the writes have run. -/
def StoredResults (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (strand : Strand SourcePt) (fn : SourceFn) (pos : SPos) : Prop :=
  ∀ u events ctl, execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok u events ctl →
    fn.results.length ≠ 1 → ∀ i, i < fn.results.length → ∀ v,
    u.get? (returnedSlot f.readAct pos i) = some v → ∃ w, v = .owned w

private theorem owned_parts : ∀ hs : List Held,
    (∀ v ∈ hs, ∃ w, v = .owned w) → ∃ ws : List Owned, hs = ws.map Held.owned
  | [], _ => ⟨[], rfl⟩
  | v :: vs, each => by
    obtain ⟨w, rfl⟩ := each v List.mem_cons_self
    obtain ⟨ws, rfl⟩ := owned_parts vs (fun x mem => each x (List.mem_cons_of_mem _ mem))
    exact ⟨w :: ws, rfl⟩

private theorem delayed_components {hs : List Held} {t : Store} {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (plain : strand.reach.redirect = [])
    (apart : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct (slotNames fn pos))
    (owned : StoredResults R src m f strand fn pos)
    (count : hs.length = fn.results.length) (many : fn.results.length ≠ 1)
    (bad : ¬ ∃ ws : List Owned, hs = ws.map Held.owned)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (writeAll (((List.range fn.results.length).map (returnedSlot f.readAct pos)).zip hs) next) t acc)
    (ends : ∃ ctl, next = .finish ctl) :
    Does strand.reach Post Site
      (writeAll (((List.range fn.results.length).map (returnedSlot f.readAct pos)).zip hs) next) t acc := by
  obtain ⟨ctl, rfl⟩ := ends
  have pairs := slots_pairs f.readAct (fun i => hiddenName s!"ret{i}" pos) (List.range fn.results.length) hs
  rw [show ((List.range fn.results.length).map (returnedSlot f.readAct pos)).zip hs = _ from pairs] at path ⊢
  refine does_slots (s := strand.id) plain apart _ (slots_inside fn pos hs) path fun u more finished _ writes _ => ?_
  have ran := prefix_runs finished
  simp only [execRow] at ran
  apply False.elim
  apply bad
  apply owned_parts
  intro v mem
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [count] at lt
  exact owned _ _ _ ran many i lt v (writes.returned lt at_)

private theorem atomic_finish (prm : RowParams) (a : ActId) (ph : Nat) (taken : List String) :
    ∃ ctl, edge (fun q _ => q) prm posInfo fn a pos ph taken (some ((pos, 12), [])) = .finish ctl := by
  unfold edge
  simp only [Option.map_some]
  obtain ⟨⟨q, p⟩, passed, eq⟩ : ∃ x y, throughCompletion fn.body pos ph ((pos, 12), []) = (x, y) :=
    ⟨_, _, rfl⟩
  rw [eq]
  dsimp only
  split <;> exact ⟨_, rfl⟩

theorem return_components {pt : SourcePt} {stmt : Tree} {hs : List Held} {t : Store}
    {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (plain : strand.reach.redirect = [])
    (apart : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct (slotNames fn pt.pos))
    (owned : StoredResults R src m f strand fn pt.pos)
    (count : hs.length = fn.results.length) (many : fn.results.length ≠ 1)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (returningRow (R.params src) (R.source src) fn pt f.readAct stmt hs) t acc)
    (parts : ∀ ws : List Owned, hs = ws.map Held.owned →
      Does strand.reach Post Site (returningRow (R.params src) (R.source src) fn pt f.readAct stmt hs) t acc) :
    Does strand.reach Post Site (returningRow (R.params src) (R.source src) fn pt f.readAct stmt hs) t acc := by
  by_cases ok : ∃ ws : List Owned, hs = ws.map Held.owned
  · exact ok.elim parts
  unfold returningRow at path ⊢
  rw [ite_eq_right (by simp [count])] at path ⊢
  split at path
  · next atomic =>
      rw [ite_eq_left atomic]
      refine delayed_components plain apart owned count many ok path ?_
      split <;> exact atomic_finish _ _ _ _
  · next atomic =>
    rw [ite_eq_right atomic]
    split at path
    · next starts =>
      rw [ite_eq_left starts]
      exact delayed_components plain apart owned count many ok path ⟨_, rfl⟩
    · next starts =>
      rw [ite_eq_right starts]
      split at path
      · next empty =>
        rw [ite_eq_left empty]
        cases values : ownedAll hs with
        | some ws => exact (ok ⟨ws, ownedAll_eq values⟩).elim
        | none => exact does_outside fun owner => absurd owner reference_apart
      · next owes =>
        rw [ite_eq_right owes]
        exact delayed_components plain apart owned count many ok path ⟨_, rfl⟩

/-- **A return of several expressions, each evaluated where it stands.** -/
theorem several_takes (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 0 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "return_stmt") {es : List Tree} (listed : pi.stmt.kids.filter (·.prod == "expr") = es)
    (several : ∀ e, es ≠ [e]) (inside : ∀ e ∈ es, (f.point.pos, written e) ∈ typedExprs fn)
    (origins : ∀ e ∈ es, RowOrigin R src f fn rd f.point.pos written e)
    (values : ∀ e ∈ es, borrowedOutright e = none)
    (fields : fn.results.length ≠ 1 → ∀ d, (R.stateParams src).declared fn.name = some d → ∀ p ∈ es.zip fn.results,
      ∃ t, fieldTyOf (σ := R.setting src) (some d.resultTy) p.2 = some t ∧ rd.exprTy p.1 = some t)
    (owned : StoredResults R src m f strand fn pos)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, none⟩ f.readAct fn pi) a.store
      acc := by
  cases gives : (es.zipIdx.mapM fun (e, i) => exprActs (R.params src) (R.stateParams src) (R.source src) rd
      (R.setting src).truth fuel s!"{pos}.{0} {s!"value {i}"}" e) with
  | none => exact absurd (several_none kind listed several gives) row.some_
  | some parts =>
    have edges := several_edges (fn := fn) (name := name) (caller := none) kind listed several gives
    have flat : Rootless (parts.flatMap (·.1)) := by
      have all : Gives (es.zipIdx.mapM fun (e, i) => exprActs (R.params src) (R.stateParams src) (R.source src) rd
          (R.setting src).truth fuel s!"{pos}.{0} {s!"value {i}"}" e) fun ps => ∀ p ∈ ps, Rootless p.1 :=
        gives_mapM _ fun ⟨_, _⟩ _ y found => expr_rootless (x := y.2) found
      exact rootless_flat (all _ gives)
    have count : parts.length = es.length := by
      have all : ∀ (l : List (Tree × Nat)) (ps : List (List (Act (R.setting src)) × String)),
          (l.mapM fun (e, i) => exprActs (R.params src) (R.stateParams src) (R.source src) rd
            (R.setting src).truth fuel s!"{pos}.{0} {s!"value {i}"}" e) = some ps → ps.length = l.length := by
        intro l
        induction l with
        | nil =>
          intro ps h
          rw [List.mapM_nil] at h
          obtain rfl := Option.some.inj h
          rfl
        | cons x l ih =>
          intro ps h
          rw [List.mapM_cons] at h
          obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨ys, more, h⟩ := Option.bind_eq_some_iff.1 h
          obtain rfl := Option.some.inj h
          rw [List.length_cons, List.length_cons, ih ys more]
      rw [all _ _ gives, List.length_zipIdx]
    obtain ⟨packed, isPacked⟩ : ∃ packed, (((R.stateParams src).declared fn.name).map (·.resultTy)).toList.map
        (packing fn s!"{pos}.{0} {"values"}" parts) = packed := ⟨_, rfl⟩
    rw [isPacked] at edges
    have rootless : Rootless (parts.flatMap (·.1) ++ packed) := by
      refine rootless_append flat ?_
      rw [← isPacked]
      intro act mem
      obtain ⟨ty, _, rfl⟩ := List.mem_map.1 mem
      rfl
    have edge : OnEdge R src f st0 (parts.flatMap (·.1) ++ packed) :=
      returning_onEdge (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        rootless
    have formed : st0.actsFormed (parts.flatMap (·.1) ++ packed) = true := by
      obtain ⟨after, there⟩ := edge
      exact row.formed _ after there
    rw [actsFormed_append, Bool.and_eq_true] at formed
    have firsts : es.zipIdx.map (·.1) = es := List.zipIdx_map_fst 0 es
    have among : ∀ x ∈ es.zipIdx, x.1 ∈ es := fun x mem => by
      have there := List.mem_map_of_mem (f := (·.1)) mem
      rw [firsts] at there
      exact there
    have stood := begun.stood
    rw [several_row kind listed several, row.scope, row.fuels, ← firsts] at stood
    rw [several_row kind listed several, row.scope, row.fuels, ← firsts]
    refine does_exprs row.expressions row.laws row.wellFormed row.formed row.ordinary row.ready row.at_ row.fn_ row.reads
      (fun i => s!"{pos}.{0} {s!"value {i}"}") es.zipIdx (fun x mem => inside x.1 (among x mem))
      (fun x mem => origins x.1 (among x mem)) (fun x mem => values x.1 (among x mem)) gives begun.along edge.before stood ?_
    intro hs b out acc len along _ stood fits says
    rw [List.length_zipIdx] at len
    by_cases results : hs.length = fn.results.length
    case neg =>
      unfold returningRow
      rw [ite_eq_left (by rw [List.length_map, List.length_range]; exact bne_iff_ne.2 results)]
      exact does_outside fun owner => absurd owner count_apart
    cases declared : ((R.stateParams src).declared fn.name).map (·.resultTy) with
    | none =>
      rw [declared] at isPacked edges
      obtain rfl : [] = packed := isPacked
      rw [List.append_nil] at edges
      exact h.does row (.inl rfl) edges (by rw [several_exit kind listed several, declared]) flat along stood fun _ is => by cases is
    | some ty =>
      rw [declared] at isPacked edges
      obtain rfl : [packing fn s!"{pos}.{0} {"values"}" parts ty] = packed := isPacked
      have many : es.length ≠ 1 := fun eq => by
        obtain ⟨e, is⟩ := List.length_eq_one_iff.1 eq
        exact several e is
      refine return_components (pt := ⟨name, pos, 0, none⟩) (stmt := pi.stmt) (hs := hs)
        row.plain (h.apart.fewer fun _ mem => List.mem_append_left _ mem)
        owned results (by omega) stood.path fun ws values => ?_
      have sizes : ws.length = hs.length := by rw [values, List.length_map]
      obtain ⟨d, decl, eq⟩ := Option.map_eq_some_iff.1 declared
      rw [firsts, values] at fits
      obtain ⟨ts, types, each⟩ := field_values rd d.resultTy es fn.results ws (sizes.trans len)
        (sizes.trans results) (fields (by omega) d decl) fits
      have typed := h.reads.types.lists fn h.here.mem (by omega) d ts ws decl types each
      rw [pack_many (ws := ws) (by omega), show d.resultTy = ty from eq] at typed
      have wf := (StateProof.Identities.acts_ok row.laws _ st0 row.wellFormed formed.1).2
      have one := formed.2
      simp only [State.actsFormed, Bool.and_true] at one
      obtain ⟨taken, content⟩ := construct_taken (a := b) (prior := out) row.laws wf one typed
        fun v holds covers => packed_values _ _ fn.results parts ws (by omega) (by omega) fun i p w atp atw =>
          says v holds covers i p (.owned w) atp (by rw [values, List.getElem?_map, atw]; rfl)
      have roots : (st0.applyAll (parts.flatMap (·.1) ++ [packing fn s!"{pos}.{0} {"values"}" parts ty])).roots =
          (st0.applyAll (parts.flatMap (·.1))).roots := by
        rw [State.applyAll_append]
        exact StateProof.addValue_roots _ _ _ _
      have before : ∀ r ∈ (st0.applyAll (parts.flatMap (·.1) ++ [packing fn s!"{pos}.{0} {"values"}" parts ty])).roots,
          r ∈ (st0.applyAll (parts.flatMap (·.1))).roots := fun r mem => by rw [← roots]; exact mem
      refine h.does row (.inl rfl) edges (by rw [several_exit kind listed several, declared]) rootless (along.step taken fun _ => rfl)
        ⟨stood.path, fun r mem => stood.valid r (before r mem), fun r mem => stood.entries r (before r mem)⟩
        fun x is v holds _ => ?_
      obtain rfl := Option.some.inj is
      have got := content v holds
      refine .packed values ?_
      rw [pack_many (ws := ws) (by omega), State.applyAll_append]
      show contentIn _ (State.canon _ s!"{pos}.0 {"values"}") = _
      rw [← zero_name]
      exact got

end FormsProof

end Kernel
