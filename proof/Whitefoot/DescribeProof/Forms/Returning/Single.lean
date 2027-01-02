module

import all Init.Data.Repr
public import Whitefoot.DescribeProof.Forms.Returning.Direct
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.Forms.Returning.ExitNames

/-!
# A return of one expression (part L8, #2124)

The row of a return of one expression that enters no function evaluates it and
goes on, or ends the activation, with its value (`one_takes`). The edges of
its point have the acts of that evaluation (`one_edges`), and an end there
gives the value the name those acts do.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed

/-! ## Names -/

/-- A name given at phase 0 is the one an exit gives. -/
theorem zero_name (pos : SPos) (tag : String) : s!"{pos}.{0} {tag}" = s!"{pos}.0 {tag}" := by
  have digit : toString (0 : Nat) = "0" := by decide +kernel
  have joined : "." ++ "0" ++ " " = ".0 " := by decide +kernel
  show toString pos ++ "." ++ toString (0 : Nat) ++ " " ++ tag = toString pos ++ ".0 " ++ tag
  rw [digit, ← joined]
  simp only [String.append_assoc]

/-- Acts that place no root give none the name of a hidden binding. -/
theorem hidden_off {σ : StateSetting} {st : State σ} {acts : List (Act σ)}
    (rootless : DescribeProof.Formed.Rootless acts) {x : String} {pos : SPos} (off : ¬ HasRoot st (hiddenName x pos)) :
    ¬ HasRoot (st.applyAll acts) (hiddenName x pos) := by
  rintro ⟨r, mem, same⟩
  obtain ⟨r', mem', eq⟩ := rootless_roots rootless st r mem
  exact off ⟨r', mem', eq.trans same⟩

/-- What a return keeps its values in, and what it takes one from, are hidden
bindings. -/
theorem kept_hidden {prm : RowParams} {src : Source} {fn : SourceFn} {name : String} {s : Tree} {pos : SPos} {x : String}
    (mem : x ∈ slotNames fn pos ++ takenNames prm src name s pos) : ∃ y, x = hiddenName y pos := by
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨_, rfl⟩
  · unfold takenNames at mem
    split at mem
    · split at mem
      · exact ⟨_, List.mem_singleton.1 mem⟩
      · cases mem
    · cases mem

/-! ## The row and the edges -/

/-- An expression with acts of its own is no self-tail transfer. -/
theorem no_tail {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
    {truth : σ.Ty} {fuel : Nat} {tag : String} {e : Tree} {r : List (Act σ) × String}
    (gives : exprActs prm sp src rd truth fuel tag e = some r) (fn : SourceFn) : tailArgs prm src fn e = none := by
  unfold tailArgs
  split
  · rename_i ck kids
    split
    · split
      · rename_i callee resolved
        exfalso
        unfold exprActs at gives
        exact absurd gives (by simp [kids, resolved])
      · rfl
    · rfl
  · rfl

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

theorem one_edges (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (declared : declaredCall? prm sp src fn.name e = none) (object : objectOf prm src e = none)
    {acts : List (Act σ)} {x : String}
    (gives : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"value"}" e = some (acts, x)) :
    ∃ info, stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel =
      returningEdges prm src fn ⟨name, pos, 0, caller⟩ s (some { value := s!"{pos}.0 {"value"}", info }) acts := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  have tail := no_tail gives fn
  have transfer : declaredTail? prm sp src fn e = none := by simp [declaredTail?, tail]
  refine ⟨{ mayHold := match e.kids with
    | [.node "call" ck] =>
      match resolveCall prm src (.node "call" ck) with
      | .construction tag _ => some [tag]
      | _ => none
    | _ => none }, ?_⟩
  have twelve : (12 == 4) = false := rfl
  have fourteen : (14 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  unfold returningEdges
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · simp only [stmtEdges, early0, test, kind, one, transfer, declared, object, gives, leavesVia, routeReturn, atomic, twelve, Option.getD_none,
      Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  · by_cases joins : startsWhole fn.body = true
    · simp only [stmtEdges, early0, test, kind, one, transfer, declared, object, gives, leavesVia, routeReturn, atomic, joins, fourteen,
        Option.getD_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases owes : (prm.release ⟨name, pos, 0, caller⟩ ([], 0) (returnScope posInfo fn s pos 0
          (takenAt prm src fn.name fn.body s pos 0))).isEmpty = true
      · simp only [stmtEdges, early0, test, kind, one, tail, transfer, declared, object, gives, leavesVia, routeReturn, atomic, joins, owes,
          Option.getD_none, Option.toList_none, List.map_nil, List.isEmpty_nil, Option.isSome_none, Bool.or_false,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · simp only [stmtEdges, early0, test, kind, one, transfer, declared, object, gives, leavesVia, routeReturn, atomic, joins, owes, four,
          Option.getD_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl

/-- Without acts for its expression such a return has no edge. -/
theorem one_none (kind : s.prod = "return_stmt") (one : s.kids.filter (·.prod == "expr") = [e])
    (tail : tailArgs prm src fn e = none)
    (declared : declaredCall? prm sp src fn.name e = none) (object : objectOf prm src e = none)
    (gives : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"value"}" e = none) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel = [] := by
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  have transfer : declaredTail? prm sp src fn e = none := by simp [declaredTail?, tail]
  simp only [stmtEdges, early0, test, kind, one, transfer, declared, object, gives, Option.getD_none, ↓reduceIte]

theorem one_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "return_stmt")
    (one : pi.stmt.kids.filter (·.prod == "expr") = [e]) (tail : tailArgs prm src fn e = none)
    (call : callOf prm src e = none) (object : objectOf prm src e = none)
    (library : instanceOf? prm src name none e = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel e fun h =>
        returningRow prm src fn ⟨name, pos, 0, caller⟩ act pi.stmt [h] := by
  have first : (0 == 1) = false := rfl
  unfold returningRow
  first
    | (simp only [stmtRow, early0, kind, one, tail, call, object, library, first, Bool.true_or,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; done)
    | (simp only [stmtRow, early0, kind, one, tail, call, object, library, first, Bool.true_or,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)

end Edges

/-- A binding a construct keeps a value in for the rest of its rows: that of a
value a return gives, of a call's result, of an outcome, or of an expression of
a result list. -/
def Kept (pos : SPos) (x : String) : Prop :=
  (∃ i : Nat, x = hiddenName s!"ret{i}" pos) ∨ x = hiddenName "result" pos ∨ x = binderName "%outcome" pos ∨
    ∃ i : Nat, x = s!"#list{i}"

theorem list_reserved (i : Nat) : ¬ OpenName s!"#list{i}" := fun h =>
  h.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) (by
    show "#list".toList <+: ("#list" ++ toString i).toList
    rw [String.toList_append]
    exact List.prefix_append _ _)

/-- No reference is formed of such a binding, by its name. -/
theorem Kept.reserved {pos : SPos} {x : String} (kept : Kept pos x) : ¬ OpenName x := by
  rcases kept with ⟨i, rfl⟩ | rfl | rfl | ⟨i, rfl⟩
  · refine hidden_reserved (w := "#ret") (by decide +kernel) ?_ pos
    have start : "#".toList ++ "ret".toList = "#ret".toList := by decide +kernel
    show "#ret".toList <+: ("#" ++ ("ret" ++ toString i)).toList
    rw [String.toList_append, String.toList_append, ← List.append_assoc, start]
    exact List.prefix_append _ _
  · exact hidden_reserved (w := "#result") (by decide +kernel) (by decide +kernel) pos
  · exact acting_reserved (by decide +kernel) pos
  · exact list_reserved i

/-- What a return keeps its values in, and what it takes one from, are such
bindings. -/
theorem kept_own {prm : RowParams} {src : Source} {fn : SourceFn} {name : String} {s : Tree} {pos : SPos} {x : String}
    (mem : x ∈ slotNames fn pos ++ takenNames prm src name s pos) : Kept pos x := by
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    exact .inl ⟨i, rfl⟩
  · unfold takenNames at mem
    split at mem
    · split at mem
      · exact .inr (.inl (List.mem_singleton.1 mem))
      · cases mem
    · cases mem

/-! ## The row goes on, or ends the activation -/

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos} {phase : Nat}
  {acc : List RowEvent} {s0 : Tree}

variable (R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0) in
/-- Where a return or a propagation has its values, what the row and the edges
of the point need of the state, the trace and the reading. Its parts are the
premises of `returning_does`; `off` and `stays` speak of the state before the
acts and after those of an edge of the point. -/
structure Returns : Prop where
  here : Here R src m prior s f strand fn s0 st0 inputs
  accepts : R.Accepts src
  reads : R.Reads src
  history : ReadsTrace (R.setting src) (R.history src)
  stands : stmtAt fn.body pos = some s0
  statement : RootTypes.rowStmt fn pos s0 = pi.stmt ∨
    phase = 17 ∧ (stagedList? (R.params src) (R.source src) fn.name s0.stmt).isSome = true ∧ pi.stmt = s0.stmt
  kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt"
  each : ReleasesEach (R.params src)
  ends : EndsBy R src m prior s f st0 inputs strand
    (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel)
  apart : ReturnSlotsUnselected m strand.reach (Code.rowAt (R.code src) f.point f.act) f.readAct
    (slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos)
  off : ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos, ¬ HasRoot st0 x
  names : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], referentBinding x = none
  before : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], x ∈ rootsBefore fn pos
  paramNames : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
    sig.params.map (·.1) = fn.params
  inScope : ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], HasRoot st0 x
  stays : (atomicAround fn.body pos).isSome = false → ∀ done, OnEdge R src f st0 done → DescribeProof.Formed.Rootless done →
    ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], HasRoot (st0.applyAll done) x → ∀ next,
      R.stateAt src (SPt.of { fn := name, pos, phase := 4 }) = some next → (next.rootVer x).isSome = true
  params : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
    ∀ x ∈ sig.params.map (·.1), HasRoot st0 x
  outer : ∀ aside : List String, (∀ x ∈ aside, Kept pos x) → GivenApart R src m prior s f aside

theorem Returns.exit_eq (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0) :
    statementExit (R.params src) (R.stateParams src) (R.source src) fn pos (RootTypes.rowStmt fn pos s0) =
      statementExit (R.params src) (R.stateParams src) (R.source src) fn pos pi.stmt := by
  rcases h.statement with eq | ⟨_, listed, eq⟩
  · rw [eq]
  · rw [eq]
    exact staged_exit h.reads h.here.mem h.stands listed

/-- The acts of an evaluation leave the bindings of the scope in the state. -/
theorem Returns.scope (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    {done : List (Act (R.setting src))} (edge : OnEdge R src f st0 done)
    (rootless : DescribeProof.Formed.Rootless done) :
    ∀ x ∈ returnScope posInfo fn pi.stmt pos phase [], HasRoot (st0.applyAll done) x := by
  obtain ⟨after, there⟩ := edge
  exact fun x mem => acts_root row.laws done row.wellFormed (row.formed _ after there) (rootless_stays rootless)
    (h.inScope x mem)

theorem Returns.absent (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    {done : List (Act (R.setting src))} (rootless : DescribeProof.Formed.Rootless done) :
    ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos,
      ¬ HasRoot (st0.applyAll done) x := by
  intro x mem
  obtain ⟨y, rfl⟩ := kept_hidden mem
  exact hidden_off rootless (h.off _ mem)

/-- Acts that begin an edge a return takes stand on an edge of the point. -/
theorem returning_onEdge {done : List (Act (R.setting src))} {exit : Option SymExit}
    (listed : ∀ e ∈ returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done,
      EdgeListed R src f st0 e)
    (some_ : returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done ≠ [])
    (rootless : DescribeProof.Formed.Rootless done) : OnEdge R src f st0 done := by
  obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ some_
  have begins : ∃ more, e.acts = done ++ more := by
    unfold returningEdges at mem
    split at mem
    · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, rfl⟩
    · split at mem
      · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
        exact ⟨_, rfl⟩
      · split at mem
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
          exact ⟨[], (List.append_nil _).symm⟩
        · obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.1 mem
          exact ⟨_, List.append_assoc _ _ _⟩
  obtain ⟨more, acts⟩ := begins
  obtain ⟨acts', starts, _, there⟩ := listed e mem
  obtain ⟨after, eq⟩ := starts.1 done more acts rootless.plain
  exact ⟨after, eq ▸ there⟩

/-- `returning_does` under the parts of `Returns`, for a row whose store `t` may
differ from the arrival's at the bindings `aside`, those the statement keeps
its values in among them. -/
theorem Returns.does_wide (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) {done : List (Act (R.setting src))} {exit : Option SymExit}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel =
      returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done)
    (namesExit : (statementExit (R.params src) (R.stateParams src) (R.source src) fn pos pi.stmt).map (·.value) =
      exit.map (·.value))
    (rootless : DescribeProof.Formed.Rootless done) {hs : List Held}
    (along : Along R src m prior s f st0 inputs done a held) {t : Store}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc)
    {aside : List String}
    (wide : ∀ x ∈ slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos, x ∈ aside)
    (kept : ∀ x ∈ aside, Kept pos x) (absent : ∀ x ∈ aside, ¬ HasRoot (st0.applyAll done) x)
    (beside : Beside f.readAct aside a.store t)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a)
    (value : ∀ x, exit = some x → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc := by
  have edge : OnEdge R src f st0 done :=
    returning_onEdge (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_) rootless
  exact returning_does h.here row h.reads h.stands h.kind low h.each h.ends row.listed
    (by rw [h.exit_eq]; exact namesExit)
    (fun e mem => by rw [edges]; exact mem) (by rw [← edges]; exact row.some_)
    (.rootless row.laws row.wellFormed row.formed edge rootless along h.params)
    (fun x mem => wide x (List.mem_append_left _ mem)) h.apart
    (fun x mem => (List.mem_append.1 mem).elim (absent x) fun mem => absent x (wide x (List.mem_append_right _ mem)))
    (fun x mem => ((List.mem_append.1 mem).elim (kept x) fun mem =>
      kept x (wide x (List.mem_append_right _ mem))).reserved) (h.scope row edge rootless)
    (h.outer _ kept) h.names (fun outside => h.stays outside done edge rootless) along path beside valid entries value

/-- The same of a row whose store may lack what it took out of the slots of the
statement's earlier rows. -/
theorem Returns.does_beside (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) {done : List (Act (R.setting src))} {exit : Option SymExit}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel =
      returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done)
    (namesExit : (statementExit (R.params src) (R.stateParams src) (R.source src) fn pos pi.stmt).map (·.value) =
      exit.map (·.value))
    (rootless : DescribeProof.Formed.Rootless done) {hs : List Held}
    (along : Along R src m prior s f st0 inputs done a held) {t : Store}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc)
    (beside : Beside f.readAct (slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos)
      a.store t)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a)
    (value : ∀ x, exit = some x → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) t acc :=
  h.does_wide row low edges namesExit rootless along path (fun _ mem => mem) (fun _ mem => kept_own mem)
    (h.absent rootless) beside valid entries value

/-- The same of a row that stands with the arrival's store. -/
theorem Returns.does (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) {done : List (Act (R.setting src))} {exit : Option SymExit}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel =
      returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done)
    (namesExit : (statementExit (R.params src) (R.stateParams src) (R.source src) fn pos pi.stmt).map (·.value) =
      exit.map (·.value))
    (rootless : DescribeProof.Formed.Rootless done) {hs : List Held}
    (along : Along R src m prior s f st0 inputs done a held)
    (stood : Stood R src m s f st0 strand
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) acc done a)
    (value : ∀ x, exit = some x → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      ReturnContents (evalAll (R.setting src) v (st0.applyAll done)) ((st0.applyAll done).canon x.value) hs) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt hs) a.store acc :=
  h.does_beside row low edges namesExit rootless along stood.path (.refl _) stood.valid stood.entries value

/-- **A return of one expression that enters no function.** A self-tail call is
a transfer, which `transfer_step` takes. -/
theorem one_takes (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 0 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "return_stmt") {e : Tree} (one : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e)
    (tail : tailArgs (R.params src) (R.source src) fn e = none) (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (object : objectOf (R.params src) (R.source src) e = none) (value : borrowedOutright e = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, none⟩ f.readAct fn pi) a.store
      acc := by
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none => exact absurd (one_none kind one tail declared object gives) row.some_
  | some found =>
    obtain ⟨acts, x⟩ := found
    obtain ⟨info, edges⟩ := one_edges (fn := fn) (name := name) (caller := none) kind one declared object gives
    have rootless := expr_rootless gives
    have edge : OnEdge R src f st0 acts :=
      returning_onEdge (fun e mem => row.listed e (by rw [edges]; exact mem)) (by rw [← edges]; exact row.some_)
        rootless
    have stood := begun.stood
    rw [one_row kind one (no_tail gives fn) call object (no_instance gives name none), row.scope, row.fuels] at stood ⊢
    refine does_expr row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads inside origin gives begun.along edge stood
      (fun borrow => absurd value borrow) ?_
    intro w b out acc along _ stood says
    refine h.does row (.inl rfl) edges (by
      simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, one, declared, object, tail]
      rfl) rootless along stood fun y is v holds covers => ?_
    obtain rfl := Option.some.inj is
    have said := (says v holds covers).1
    rw [expr_named gives, zero_name] at said
    exact .single said

end FormsProof

end Kernel
