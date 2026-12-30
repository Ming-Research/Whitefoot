import Whitefoot.DescribeProof.Forms.ListArrival
import Whitefoot.DescribeProof.Forms.SecondRow
import Whitefoot.DescribeProof.Forms.RootsApart
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.DescribeProof.ListCallTypes
import Whitefoot.DescribeProof.Forms.Writing
import Whitefoot.DescribeProof.Forms.RowEnd
import Whitefoot.DescribeProof.InPlaceReturns
import Whitefoot.DescribeProof.EdgeBegins
import Whitefoot.DescribeProof.ResultDeclaration

/-!
# Starting the statement rules at a completed operation (#2192)

The operation leaves the argument arrival's placements in force.
Its result can feed the same branch rule as any other expression.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)} {inputs : SValuation → Prop}
  {a : ArrivalAt (R.setting src)}

/-- The local phase of an opening is zero even when its actual row
follows a partial move. Use the predecessor of the actual frame to
select the same restoration that supplied the row reading. -/
theorem opening_origin {strand : Strand SourcePt} {fn : SourceFn} {stmt item : Tree}
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} {gone : List String}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (here : Here R src m prior s f strand fn stmt st inputs)
    (row : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point stmt pi rd fuel written gone)
    (inside : RootTypes.Each (HeldOrigin.Contains pi.stmt) item) :
    RowOrigin R src f fn rd f.point.pos written item := by
  have source : HeldOrigin.FromRow (R.params src) (R.source src) fn f.point pi.stmt written item := by
    rcases row.either with ⟨_, _, id_, _⟩ | ⟨move, second, moves, _, back, same, _⟩
    · exact .inl id_
    · exact .inr ⟨(none, move), ListStage.second_held here accepts reads laws second moves,
        (by intro ph eq; cases eq), (here.listed accepts reads).2.2, back, same, inside⟩
  exact source.origin row.reads

/-- A target and an expression in the rewritten statement both supply
their own suffixes. A sibling's subscript cannot stand for this one. -/
theorem opening_place_origin {strand : Strand SourcePt} {fn : SourceFn} {stmt item : Tree}
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} {gone : List String}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (here : Here R src m prior s f strand fn stmt st inputs)
    (row : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point stmt pi rd fuel written gone)
    (mem : item ∈ ownNodes true (pi.stmt.size + 1) pi.stmt)
    (kind : item.prod = "place" ∨ item.prod = "expr") :
    RowOrigin R src f fn rd f.point.pos written item := by
  refine opening_origin accepts reads laws here row fun k below _ => ⟨item, mem, ?_, below⟩
  rcases kind with eq | eq <;> rw [eq] <;> decide

/-- The operation operand and the subsequent destination belong to
the same assignment row, including when its operands were held. -/
theorem opening_set_origins {strand : Strand SourcePt} {fn : SourceFn} {stmt p e : Tree}
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {written : Tree → Tree} {gone : List String}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (here : Here R src m prior s f strand fn stmt st inputs)
    (row : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point stmt pi rd fuel written gone)
    (kind : pi.stmt.prod = "set_stmt")
    (target : pi.stmt.kids.find? (·.prod == "place") = some p)
    (expr : pi.stmt.kids.find? (·.prod == "expr") = some e) :
    RowOrigin R src f fn rd f.point.pos written e ∧ RowOrigin R src f fn rd f.point.pos written p := by
  have live : Listed.erased true pi.stmt.prod = false := by rw [kind]; decide
  have place := RootTypes.found_prod target
  have value := RootTypes.found_prod expr
  constructor
  · exact opening_place_origin accepts reads laws here row
      (RootTypes.own_child (Nat.le_succ _) (Listed.own_self live) (List.mem_of_find?_eq_some expr)
        (by rw [value]; decide) (by simp [Listed.nestedIn, value])) (.inr value)
  · exact opening_place_origin accepts reads laws here row
      (RootTypes.own_child (Nat.le_succ _) (Listed.own_self live) (List.mem_of_find?_eq_some target)
        (by rw [place]; decide) (by simp [Listed.nestedIn, place])) (.inl place)

/-- A continuation starts with no further acts taken. -/
theorem after_call (edge : EdgeFrom R src m prior s f st a inputs)
    (place : a.place = (R.reading src m prior s f).place) :
    AlongFrom R src m prior s f st inputs (some a) [] a inputs :=
  ⟨edge, .nil _ _ _, fun _ _ _ r => .inl (congrFun place r)⟩

/-- The argument store and the operation's records are exactly the cut
before the statement consumes its result. The trace at this cut excludes
any subsequent writes by the statement. -/
theorem stood_after_call (reads : ReadsTrace (R.setting src) (R.history src))
    {strand : Strand SourcePt} (running : m.strand? s = some strand)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (named : (R.source src).fn? f.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e) {k : Held → Row SourcePt}
    (shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel e k)
    {callee : String} {targs : List String} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R src m s f callee targs a.store own r) :
    execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      execRow strand.reach (k (.owned r)) a.store own ∧
    Stood R src m s f st strand (k (.owned r)) own []
      { a with history := R.history src (m.afterRow s a.store own).trace } := by
  obtain ⟨_, _, _, _, _, _, _, found, named', read', item', _, _, walk⟩ := called
  cases running.symm.trans found
  cases named.symm.trans named'
  cases read.symm.trans read'
  cases item.symm.trans item'
  refine ⟨?_, ?_, fun root _ => ?_⟩
  · rw [shape, walk k [], List.nil_append]
  · rw [shape]
    obtain ⟨fin, ran, passes⟩ := ends_expr (P := SourcePt) (r := strand.reach)
      (R.params src) (R.source src) f.readAct scope fuel e m.store
    cases fin with
    | gives t events x =>
      obtain ⟨rfl, rfl, rfl⟩ := Walks.gives_same heldMark_names walk ran
      exact passes k
    | stops why =>
      have stop := ran (fun h => .finish (heldMark h)) []
      rw [walk (fun h => .finish (heldMark h)) [], execRow] at stop
      contradiction
  · rw [afterRow_events]
    exact (reads _ (.binding f.readAct root.1)).1

/-- Both outcomes of a test use the actual result in the continuation. -/
theorem after_test (edge : EdgeFrom R src m prior s f st a inputs)
    (place : a.place = (R.reading src m prior s f).place)
    {v site : String} {truth : Bool}
    (typed : st.tyOf (st.canon v) = some (R.setting src).truth)
    (value : ∀ w, inputs w → CoversUnder (R.setting src) st a w →
      contentIn (evalAll (R.setting src) w st) (st.canon v) = some (.owned (Owned.bool truth))) :
    AlongFrom R src m prior s f st inputs (some a) [.branch v truth site] a
      (FromAct st (.branch v truth site) a a inputs) :=
  branch_along (after_call edge place) (taken_branch (truth := truth) typed value)

variable {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {args : SValuation → Prop} {b : ArrivalAt (R.setting src)}
  {result : RootEntry (R.setting src).toRelSetting}

/-- The second transfer starts at the call's continuation. The frame still
names the original source point, even when the first transfer was nonempty. -/
theorem after_listed (at_ : ArgumentsAt R src m prior s f start before info after st inputs a args) :
    (SPt.of f.point, some (callContinuation (R.setting src) (st.applyAll before) info), after) ∈
      (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem at_.into fun e => by cases e
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of f.point) = some st := at_.state
  unfold SrcCode.transfers
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩))
  simp only [found, Option.map_some, List.mem_cons, true_or, or_true]

variable {tail : List (Act (R.setting src))}

/-- The transfer can include scope ends after the assignment. Only the
prefix through the write is needed to type and walk the target. -/
theorem after_prefix (accepts : R.Accepts src) (reads : R.Reads src)
    (at_ : ArgumentsAt R src m prior s f start before info (after ++ tail) st inputs a args) :
    (callContinuation (R.setting src) (st.applyAll before) info).actsFormed after = true := by
  have formed := transfers_formed R src accepts reads _ _ _ (after_listed at_)
  rw [actsFormed_append, Bool.and_eq_true] at formed
  exact formed.1

/-- An assignment evaluates its target in the state the operation left.
In particular, a subscript can read values changed by the operation. -/
theorem after_target {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)}
    {fuel : Nat} {written : Tree → Tree}
    (row : AtRow R src env entryStart m prior s f st strand fn pt pi rd fuel written)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (at_ : ArgumentsAt R src m prior s f start before info (after ++ tail) st inputs a args)
    (edge : EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info) b
      (FromCall (st.applyAll before) info a b result.held args))
    (places : b.place = a.place) (typed : ResultEntry (R.setting src) info result)
    {p : Tree} {tag : String} (sourceOrigin : RowOrigin R src f fn rd f.point.pos written p)
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place")
    (target : targetActs rd fuel tag info.result p = some after)
    {acc : List RowEvent} {k : KeyedPlace → Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} :
    let S := callContinuation (R.setting src) (st.applyAll before) info
    let out := FromCall (st.applyAll before) info a b result.held args
    let walk := withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k
    Stood R src m s f S strand walk acc [] b →
    (∀ q act done c held events, AlongFrom R src m prior s f S out (some b) done c held →
      Stood R src m s f S strand (k q) events done c → done ++ [act] = after →
      (c.store.placeExists q.place = true → ∀ w, held w → CoversUnder (R.setting src) (S.applyAll done) c w →
        WrittenAt (S.applyAll done) w c q.place (some result.held) act ∧ WriteStands (S.applyAll done) w c act) →
      Does strand.reach Post True (k q) c.store events) →
    Does strand.reach Post True walk b.store acc := by
  intro S out walk stood rest
  obtain ⟨_, _, wf, good, _⟩ := call_continues_of_reads accepts reads row.laws at_.into at_.state
  have formed := (call_transfer accepts reads at_.into at_.state).2.2
  have listed := after_listed at_
  have onEdge : FormsProof.OnEdge R src f S after := ⟨tail, listed⟩
  exact does_target (h := result.held) (k := k) row sourceOrigin inside place target (after_call edge (places.trans at_.place)) onEdge good
    (after_prefix accepts reads at_)
    (fun _ from_ _ => ResultDeclaration.result_value row.laws wf formed typed from_) stood rest

/-- The assignment equation relates the target to the declared result.
The continuation keeps the types of roots in scope, so the same target
typing rule applies as for an assignment of an ordinary expression. -/
theorem assignment_typed {strand : Strand SourcePt} {fn : SourceFn} {s0 p e : Tree}
    {reading : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st reading)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (at_ : ArgumentsAt R src m prior s f start before info (after ++ tail) st inputs a args)
    (kind : s0.stmt.prod = "set_stmt")
    (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {fuel : Nat} {tag resultName site : String} {nm : String → String}
    (built : callInfoOf (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      fuel dc nm resultName site = some (before, info))
    (writes : targetActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      fuel tag info.result p = some after) :
    Walked fn f.point.pos id p ∧ p.prod = "place" ∧
    SlotsApart (callContinuation (R.setting src) (st.applyAll before) info) ∧
    ∀ (done : List (Act (R.setting src))) (act : Act (R.setting src)), done ++ [act] = after →
      act.WritesTyped ((callContinuation (R.setting src) (st.applyAll before) info).applyAll done) := by
  obtain ⟨_, _, here⟩ := h.listed accepts reads
  obtain ⟨_, _, map⟩ := RootTypes.map_read reads h.mem
  obtain ⟨wf, typed⟩ := (RootTypes.coded R src accepts reads laws h.mem).rows f.point h.named st h.state h.caller
  obtain ⟨_, pre, call⟩ := call_transfer accepts reads at_.into at_.state
  have quiet : Formed.Rootless before := RootTypes.info_rootless (fun _ _ ⟨_, _⟩ h => Formed.atom_rootless h) built
  obtain ⟨well, kept⟩ := RootTypes.call_typed laws wf typed pre
    (RootTypes.silent_wanted (RootTypes.rootless_silent quiet)) call
  have rooted := RootTypes.scope_rooted reads h.mem map here well kept
  have whole := unguarded (grown_at reads h.mem h.stands) (.inl (by rw [kind]; decide))
  have live : Listed.erased true s0.stmt.prod = false := by rw [kind]; decide
  have place : p.prod = "place" := by simpa using List.find?_some target
  have value : e.prod = "expr" := by simpa using List.find?_some expr
  have pt := kid_place here h.stands whole (List.mem_of_find?_eq_some target) live place
  refine ⟨.inl pt, place, typed_slots_apart reads h.mem well kept, ?_⟩
  intro done act last
  have et := kid_typed here h.stands whole (List.mem_of_find?_eq_some expr) live value
  have declared := ListCalls.declared_expr_type reads h.mem et value decl
  have formed := after_prefix accepts reads at_
  have resultTy := RootTypes.callContinuation_value laws (RootTypes.applyAll_wf laws wf pre) call
  obtain ⟨more, eq, fits⟩ := RootTypes.assigned_value (pre := []) reads laws h.mem map well rooted
    place pt writes formed last (by
      intro ty given
      have expected := target_passed here h.stands reads.types h.mem kind target expr ty given
      rw [resultTy, (RootTypes.info_result built).2, ← declared, expected])
  rw [eq, List.nil_append]
  exact fits

/-- The target and the write share the ordinary assignment rules, including
the release of a displaced value. Only the final edge remains. -/
theorem after_assignment {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    {fn : SourceFn} {pi : PosInfo} {s0 p e : Tree}
    {w : Witness R} {permits : HostPermits} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {reading : SValuation → Prop}
    (here : Here R src m prior s f strand fn s0 st reading)
    (at_ : ArgumentsAt R src m prior s f start before info (after ++ tail) st inputs a args)
    (edge : EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info) b
      (FromCall (st.applyAll before) info a b result.held args))
    (places : b.place = a.place) (typed : ResultEntry (R.setting src) info result)
    (kind : s0.stmt.prod = "set_stmt")
    (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {fuel : Nat} {tag resultName site : String} {nm : String → String}
    (built : callInfoOf (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      fuel dc nm resultName site = some (before, info))
    (writes : targetActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      fuel tag info.result p = some after)
    (row : AtRow R src env entryStart m prior s f st strand fn f.point pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id)
    {acc : List RowEvent} {Post : Store → List RowEvent → Control SourcePt → Prop}
    (go : List (Place × (Owned → List ObjId)) → Row SourcePt) :
    let S := callContinuation (R.setting src) (st.applyAll before) info
    let out := FromCall (st.applyAll before) info a b result.held args
    let old := (R.params src).displaced (R.source src) f.point f.readAct
    let walk := withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos) fuel p fun q =>
      assignmentRow old f.readAct q.place result.held go
    Stood R src m s f S strand walk acc [] b →
    (∀ d vs es, AlongFrom R src m prior s f S out (some b) after d vs →
      ValidAs m s f.readAct es (S.applyAll after) d →
      Does strand.reach Post True (go []) d.store es) →
    (∀ release d vs t es, AlongFrom R src m prior s f S out (some b) after d vs →
      RowLeaves m s f.readAct es t (S.applyAll after) d [] [displacedName]
        (owedConsumes strand.reach [] [(Place.binding f.readAct displacedName, release)]) →
      Does strand.reach Post True (go [(Place.binding f.readAct displacedName, release)]) t es) →
    Does strand.reach Post True walk b.store acc := by
  intro S out old walk stood vacant occupied
  obtain ⟨inside, place, slots, fits⟩ :=
    assignment_typed here h.accepts h.reads h.laws at_ kind target expr decl built writes
  have spare : Spare R src m f strand := spare_of h.static (machine_plain h.static (fun u src before step => h.contexts.places u _ src before (free u before) step) reach)
  refine after_target (k := fun q => assignmentRow old f.readAct q.place result.held go)
    row h.accepts h.reads at_ edge places typed .plain inside place writes stood ?_
  intro q act done c held events along atWrite eq writtenAt
  have onEdge : FormsProof.OnEdge R src f S (done ++ [act]) := by
    rw [eq]
    exact ⟨tail, after_listed at_⟩
  refine does_assign (p := q.place) (h := result.held) row along onEdge (fits done act eq)
    writtenAt spare (by rw [eq]; exact Formed.target_rootless writes)
    (fun r mem => (slots r mem).1) old go atWrite ?_ ?_
  · intro d vs es more valid
    rw [eq] at more valid
    exact vacant d vs es more valid
  · intro release d vs t es more left
    rw [eq] at more left
    exact occupied release d vs t es more left

/-- The operation supplies the value for the same declaration and
write rules as a binding of an ordinary expression. -/
theorem after_binding {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (running : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {x ver : String} {pos : SPos}
    (at_ : ArgumentsAt R src m prior s f start before info
      ([.declare x (binderName x pos) info.result ver] ++ tail) st inputs a args)
    (edge : EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info) b
      (FromCall (st.applyAll before) info a b result.held args))
    (places : b.place = a.place) (typed : ResultEntry (R.setting src) info result)
    {acc : List RowEvent} {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop} :
    let S := callContinuation (R.setting src) (st.applyAll before) info
    let out := FromCall (st.applyAll before) info a b result.held args
    let root := binderName x pos
    let acts : List (Act (R.setting src)) := [.declare x root info.result ver]
    Stood R src m s f S strand (.write (Place.binding f.readAct root) result.held next) acc [] b →
    (∀ d vs es, AlongFrom R src m prior s f S out (some b) acts d vs →
      ValidAs m s f.readAct es (S.applyAll acts) d → d.place = b.place →
      Does strand.reach Post True next d.store es) →
    Does strand.reach Post True (.write (Place.binding f.readAct root) result.held next) b.store acc := by
  intro S out root acts stood rest
  obtain ⟨_, _, wf, _, _⟩ := call_continues_of_reads accepts reads laws at_.into at_.state
  have formed := (call_transfer accepts reads at_.into at_.state).2.2
  have along := after_call edge (places.trans at_.place)
  have listed : FormsProof.OnEdge R src f S acts := ⟨tail, after_listed at_⟩
  refine does_write (act := .declare x root info.result ver) writes ready running plain along listed trivial
    (fun _ => declares along (binder_own x pos) fun _ from_ _ =>
      ResultDeclaration.result_value laws wf formed typed from_) stood ?_
  intro d vs es more written _ kept
  exact rest d vs es more written.valid kept

end Kernel.DescribeProof.InPlaceCalls
