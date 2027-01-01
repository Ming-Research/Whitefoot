module

public import Whitefoot.DescribeProof.InPlaceStore
public import Whitefoot.DescribeProof.ResultTaken
public import Whitefoot.DescribeProof.Headers.Stays
public import Whitefoot.DescribeProof.InPlaceBranches

/-!
# The row assigning an operation result (#2192)

The machine evaluates the right side first. The target walk starts in
the store of that evaluation, and the assignment continues along the
ordinary edge with any release of the displaced value.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

def assignmentEdge (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId)
    (rel : List (Place × (Owned → List ObjId))) : Row SourcePt :=
  edge (fun q _ => q) prm posInfo fn act pt.pos 0 [] (followingWith fn.body pt.pos) rel

theorem assignment_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {fn : SourceFn} {pt : SourcePt} {s0 p e : Tree} {dc : DeclaredCall σ}
    (caller : pt.caller = none) (named : source.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    (kind : s0.stmt.prod = "set_stmt")
    (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    (decl : declaredCall? prm sp source fn.name e = some dc) (inside : dc.endsRow = false) (act : ActId) :
    let fuel := s0.stmt.tokens.length * 4 + 8
    (∃ pi, ReadAt prm sp source fn pt s0 pi (actReads prm sp source fn pt) fuel id) ∧
    statementRead prm source fn pt = some (s0.stmt, scopeAt fn pt.pos, fuel) ∧
    sourceRowOf prm source posInfo pt act =
      withExpr prm source act (scopeAt fn pt.pos) fuel e fun h =>
        withPlace prm source act (scopeAt fn pt.pos) fuel p fun q =>
          assignmentRow (prm.displaced source pt act) act q.place h (assignmentEdge prm fn pt act) := by
  dsimp only
  have listed : listStage? prm source pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  refine ⟨statement_row caller named stands listed moved, ?_, ?_⟩
  · simp [statementRead_plain info (fun two => absurd (phase.symm.trans two) (by decide)), stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  have update : updateOf prm source s0.stmt = none := by simp [updateOf, expr, call]
  have updated : targetUpdateOf? prm source pt.fn s0.stmt = none := by simp [targetUpdateOf?, expr, library]
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  simp only [stmtRow, early0, stmt, kind, target, expr, update, updated, call, object, library,
    next, scope, fuels, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- An operation in an assignment is evaluated before the target.
The symbolic edge records that target walk in the call continuation. -/
theorem assignment_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {name : String} {pos : SPos} {caller : Option SiteCaller}
    {stmt p e : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    (kind : stmt.prod = "set_stmt")
    (target : stmt.kids.find? (·.prod == "place") = some p)
    (expr : stmt.kids.find? (·.prod == "expr") = some e)
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (existsEdge : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel ≠ []) :
    let pt : SourcePt := ⟨name, pos, 0, caller⟩
    let nm := fun (tag : String) => s!"{pos}.{0} {tag}"
    ∃ (before : List (Act σ)) (info : CallInfo σ) (after : List (Act σ)),
      callInfoOf rd fuel dc nm s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" = some (before, info) ∧
      targetActs rd fuel (nm "written") info.result p = some after ∧
      stmtEdges prm sp src fn pt stmt rd fuel =
        mkEdge fn pt [] 0 (followingWith fn.body pos) before (some { info, after, applies := dc.applies }) [] := by
  intro pt nm
  obtain ⟨call, _, library⟩ := operation_path decl inside
  have update : updatedBy? prm src fn.name stmt = none := by
    simp [updatedBy?, updateOf, targetUpdateOf?, expr, call, library]
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  cases written : targetActs rd fuel s!"{pos}.{0} {"written"}" s!"{pos}.0 {"result"}" p with
  | none =>
    exact absurd (by simp only [stmtEdges, early0, test, Option.getD_none, kind, target, expr, decl, update,
      inside, Bool.false_eq_true, ↓reduceIte, written]) existsEdge
  | some after =>
    cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
    | none =>
      exact absurd (by simp only [stmtEdges, early0, test, Option.getD_none, kind, target, expr, decl, update,
        inside, Bool.false_eq_true, ↓reduceIte, written, built]) existsEdge
    | some pair =>
      obtain ⟨before, info⟩ := pair
      refine ⟨before, info, after, rfl, ?_, ?_⟩
      · rw [(RootTypes.info_result built).1]
        exact written
      · simp only [pt, stmtEdges, early0, test, Option.getD_none, kind, target, expr, decl, update,
          inside, Bool.false_eq_true, ↓reduceIte, written, built]

/-- Removing a call from an edge and starting at its result preserves
the destination and the exact sequence of scope ends. -/
theorem resumed_edge {σ : StateSetting} {fn : SourceFn} {pt : SourcePt} {names : List String}
    {k : Nat} {target : Option Arrival} {before : List (Act σ)} {c : SymCall σ}
    {owns : List (String × String)} {e : SymEdge σ}
    (mem : e ∈ mkEdge fn pt names k target before (some c) owns) :
    ∃ gone : List String, e.call = some { c with after := c.after ++ gone.map Act.leave } ∧
      ∃ d ∈ mkEdge fn pt names k target c.after none owns,
        d.dst = e.dst ∧ d.passed = e.passed ∧ d.acts = c.after ++ gone.map Act.leave ∧
        ∀ other ∈ mkEdge fn pt names k target c.after none owns, other = d := by
  unfold mkEdge at mem ⊢
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none => simp [h] at mem
  | some q =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := q
    rw [h] at mem
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at mem ⊢
    subst e
    exact ⟨leavingRootsBy posInfo fn pt.pos pt.phase pos phase names, rfl, _, rfl, rfl, rfl, rfl,
      fun _ eq => eq⟩

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st : State (R.setting src)} {inputs : SValuation → Prop}
  {a : ArrivalAt (R.setting src)}

variable {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {args : SValuation → Prop}
  {result : RootEntry (R.setting src).toRelSetting}


/-- The suffix selected at the call includes the writes and may leave
the final cleanup for the walk. Symbolic temporaries precede machine
scope ends in either ordering. -/
theorem split_call_leaves {σ : StateSetting} {e : SymEdge σ}
    {first : List (Act σ)} (within_ : Formed.Within first) (gone : List String) :
    ∃ taken late, Formed.walkLeaves e (first ++ gone.map Act.leave) = (late, first ++ taken) ∧
      taken ++ late = gone.map Act.leave := by
  refine walkLeaves_split (fun _ member root eq => within_.leaves (root := root) (eq ▸ member)) ?_
  intro act member
  obtain ⟨x, _, eq⟩ := List.mem_map.1 member
  exact ⟨x, eq.symm⟩

/-- The row that resumed after the operation took exactly the acts
before the scope ends of the original call edge. -/
theorem resumed_walk {fn : SourceFn} {pt : SourcePt} {names extra : List String} {first : List (Act (R.setting src))}
    {k : Nat} {target : Option Arrival}
    {r : StrandReach} {t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    {e : SymEdge (R.setting src)} {c actual : SymCall (R.setting src)}
    (mem : e ∈ mkEdge fn pt names k target before (some c) [])
    (called : e.call = some actual)
    (went : WentCut R src m prior s f st inputs (some a) r
      (mkEdge fn pt names k target c.after none []) first [] extra t events ctl)
    (only : ∀ x ∈ extra, ActsOnly x) :
    ∃ (d : SymEdge (R.setting src)) (roots : List String), ∃ aside b out,
      d.dst = e.dst ∧ d.passed = e.passed ∧
      actual.after = first ++ (extra ++ roots).map Act.leave ∧
      GoingCut R src m prior s f st inputs (some a) r d t events ctl first [] extra roots aside b out := by
  obtain ⟨gone, shape, d, _, dst, passed, acts, unique⟩ := resumed_edge mem
  obtain ⟨b, out, other, member, _, _, _, own, roots, aside, empty, ends, going⟩ := went
  obtain rfl := unique other member
  obtain rfl := empty rfl
  cases Option.some.inj (called.symm.trans shape)
  exact ⟨_, roots, aside, b, out, dst, passed, acts.symm.trans ends, ⟨going, ends, only⟩⟩

/-- Closed acts after a call keep the entry, root placements, joins and
constants, and the versions follow the store. A temporary can leave among
them if it is no parameter's referent. -/
theorem closed_keeps {env : Env} {entryStart : EntryStart} {d : ArrivalAt (R.setting src)}
    {out : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (wf : st.WellFormed = true) (admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st a v)
    (follow : ∀ v, inputs v → CoversUnder (R.setting src) st a v → versionsFollow (R.setting src) st v a = true)
    (along : AlongFrom R src m prior s f st inputs (some a) after d out)
    (edge : FormsProof.OnEdge R src f st after)
    (owned : ∀ pre root post, after = pre ++ .leave root :: post → (st.applyAll pre).formal? root = none)
    (closed : Opening.Closed after) (placed : a.place = (R.reading src m prior s f).place) :
    a.sameBut d ∧ ∀ v, out v → CoversUnder (R.setting src) (st.applyAll after) d v →
      versionsFollow (R.setting src) (st.applyAll after) v d = true := by
  have all := transfers_formed R src accepts reads (SPt.of f.point) st
  obtain ⟨rest, listed⟩ := edge
  have formed := all _ listed
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have covered := (acts_covered laws along.taken wf formed.1 admits).2
  obtain ⟨entry, took, place⟩ := FormsProof.acts_keep laws along.taken wf formed.1 admits
  have same : d.place = a.place := by
    funext root
    by_cases new : ∃ act ∈ after, FormsProof.placed act = some root
    · obtain ⟨act, mem, eq⟩ := new
      have own : referentBinding root = none := by
        have shut := closed act mem
        cases act with
        | declare =>
          cases Option.some.inj eq
          exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp shut)
        | atomic => cases shut
        | _ => cases eq
      have old := congrFun placed root
      obtain ⟨v, hv, cov⟩ := covered
      exact ((along.placed v hv cov root).resolve_right (fun h => h.1 own)).trans old.symm
    exact place root (fun act mem eq => new ⟨act, mem, eq⟩)
  refine ⟨⟨entry, same, took, Headers.acts_constants along.taken covered⟩, ?_⟩
  have effects : ∀ act ∈ after, Formed.writesEffect act = false := by
    intro act mem
    have shut := closed act mem
    cases act <;> first | rfl | exact shut
  refine after_follows laws writes ready wf all follow along ⟨rest, listed⟩ effects ?_ owned
  intro act mem cross
  have shut := closed act mem
  cases act with
  | leave root => exact ⟨root, rfl⟩
  | atomic => cases shut
  | _ => cases cross

/-- From the call result through a binding or assignment, the arrival
keeps the entry, root placements, joins and constants. The written
versions follow the store before the edge ends any scopes. -/
theorem write_keeps {env : Env} {entryStart : EntryStart} {d : ArrivalAt (R.setting src)}
    {out : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (wf : st.WellFormed = true) (admits : ∃ v, inputs v ∧ CoversUnder (R.setting src) st a v)
    (follow : ∀ v, inputs v → CoversUnder (R.setting src) st a v → versionsFollow (R.setting src) st v a = true)
    (along : AlongFrom R src m prior s f st inputs (some a) after d out)
    (edge : FormsProof.OnEdge R src f st after) (inside : Formed.Within after)
    (closed : Opening.Closed after) (placed : a.place = (R.reading src m prior s f).place) :
    a.sameBut d ∧ ∀ v, out v → CoversUnder (R.setting src) (st.applyAll after) d v →
      versionsFollow (R.setting src) (st.applyAll after) v d = true :=
  closed_keeps accepts reads laws writes ready wf admits follow along edge
    (fun _ root _ eq => (inside.leaves (root := root) (by rw [eq]; simp)).elim) closed placed

/-- Follow the target and its outgoing edge at the local statement point.
Both the original and the rewritten assignment run at phase zero. -/
theorem assignment_follow {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    {fn : SourceFn} {pi : PosInfo} {p : Tree} {pt : SourcePt}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {tag : String}
    {w : Witness R} {permits : HostPermits} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {tail : List (Act (R.setting src))}
    (at_ : ArgumentsAt R src m prior s f start before info (after ++ tail) st inputs a args)
    (typed : ResultEntry (R.setting src) info result)
    (writes : targetActs rd fuel tag info.result p = some after)
    (row : AtRow R src env entryStart m prior s f st strand fn pt pi rd fuel written)
    (zero : pt.phase = 0)
    (sourceOrigin : RowOrigin R src f fn rd f.point.pos written p)
    (insideTarget : Walked fn f.point.pos written p) (place : p.prod = "place")
    {own : List RowEvent} {store : Store} {events : List RowEvent} {ctl : Control SourcePt} :
    let b := { a with history := R.history src (m.afterRow s a.store own).trace }
    let S := callContinuation (R.setting src) (st.applyAll before) info
    let out := FromCall (st.applyAll before) info a b result.held args
    let go := assignmentEdge (R.params src) fn pt f.readAct
    let walk := withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun q =>
      assignmentRow ((R.params src).displaced (R.source src) pt f.readAct) f.readAct q.place result.held go
    SlotsApart S → (∀ done act, done ++ [act] = after → act.WritesTyped (S.applyAll done)) →
    EdgeFrom R src m prior s f S b out →
    (∃ v, out v ∧ CoversUnder (R.setting src) S b v) →
    Stood R src m s f S strand walk own [] b →
    execRow strand.reach walk a.store own = .ok store events ctl →
    WentCut R src m prior s f S out (some b) strand.reach
      (mkEdge fn pt [] 0 (followingWith fn.body pt.pos) after none []) after [] [] store events ctl := by
  intro b S out go walk slots fits edgeFrom admits stood ran
  have rootless := Formed.target_rootless writes
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := after_prefix h.accepts h.reads at_
  have places : ∀ d vs, AlongFrom R src m prior s f S out (some b) after d vs →
      ∀ x, d.place x = (R.reading src m prior s f).place x := by
    intro d vs along x
    exact ((FormsProof.acts_keep h.laws along.taken wf formed admits).2.2 x
      (FormsProof.unplaced rootless x)).trans (congrFun at_.place x)
  let post := WentCut R src m prior s f S out (some b) strand.reach
    (mkEdge fn pt [] 0 (followingWith fn.body pt.pos) after none []) after [] []
  refine (after_assignment (Post := post) h free reach at_ edgeFrom rfl typed writes
    row sourceOrigin insideTarget place slots fits go stood ?_ ?_).1 _ _ _ ran
  · intro d vs es more valid
    unfold go assignmentEdge
    rw [← zero]
    exact row.goesBy (k := 0) (owns := []) (target := followingWith fn.body pt.pos)
      (first := []) (fun _ h => by cases h) rootless.within (places d vs more) more (.same valid [])
  · intro release d vs t es more left
    unfold go assignmentEdge
    rw [← zero]
    refine row.goesBy (k := 0) (owns := []) (target := followingWith fn.body pt.pos)
      (fun x mem q ph n hn same => ?_) rootless.within (places d vs more) more left
    rw [List.mem_singleton.1 mem] at same
    exact (row.bindings q ph n hn).2 (Root.binding.inj same).2.symm

/-- Follow the assignment through the edge after the operation. If the
target was occupied, the edge also releases the displaced owner. -/
theorem assignment_walk {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 p e : Tree}
    {w : Witness R} {permits : HostPermits} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {reading : SValuation → Prop}
    (here : Here R src m prior s f strand fn s0 st reading)
    {edge : SymEdge (R.setting src)} {actual : SymCall (R.setting src)}
    (at_ : ArgumentsAt R src m prior s f start before info (Formed.walkLeaves edge actual.after).2 st inputs a args)
    (typed : ResultEntry (R.setting src) info result)
    (kind : s0.stmt.prod = "set_stmt")
    (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (phase : f.point.phase = 0) (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none)
    (inside : dc.endsRow = false)
    (expressions : ExpressionsTake R src env entryStart m prior)
    (writeActs : WritesTake R src env entryStart m prior)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    {own : List RowEvent} {r : Owned} {targs : List String}
    (called : CalledInPlace R src m s f info.callee targs a.store own r)
    (held : result.held = .owned r)
    {tag resultName site : String} {nm : String → String}
    (built : callInfoOf (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (s0.stmt.tokens.length * 4 + 8) dc nm resultName site = some (before, info))
    (writes : targetActs (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
      (s0.stmt.tokens.length * 4 + 8) tag info.result p = some after)
    (mem : edge ∈ mkEdge fn f.point [] 0 (followingWith fn.body f.point.pos) before
      (some { info, after, applies := dc.applies }) [])
    (call : edge.call = some actual) :
    let b := { a with history := R.history src (m.afterRow s a.store own).trace }
    let S := callContinuation (R.setting src) (st.applyAll before) info
    let out := FromCall (st.applyAll before) info a b result.held args
    EdgeFrom R src m prior s f S b out →
    (∃ v, out v ∧ CoversUnder (R.setting src) S b v) →
    (∀ v, out v → CoversUnder (R.setting src) S b v → versionsFollow (R.setting src) S v b = true) →
    ∃ (d : SymEdge (R.setting src)) (roots : List String) (taken late : List (Act (R.setting src))),
      ∃ aside last vs, d.dst = edge.dst ∧ d.passed = edge.passed ∧
        Formed.walkLeaves edge actual.after = (late, after ++ taken) ∧ taken ++ late = roots.map Act.leave ∧
        GoingCut R src m prior s f S out (some b) strand.reach d store events ctl after [] [] roots aside last vs ∧
        b.sameBut last ∧ ∀ v, vs v → CoversUnder (R.setting src) (S.applyAll after) last v →
          versionsFollow (R.setting src) (S.applyAll after) v last = true := by
  intro b S out edgeFrom admits follow
  have rootless := Formed.target_rootless writes
  obtain ⟨gone, shape, _⟩ := resumed_edge mem
  have suffix : actual.after = after ++ gone.map Act.leave :=
    congrArg SymCall.after (Option.some.inj (call.symm.trans shape))
  obtain ⟨taken, late, split, whole⟩ := split_call_leaves (e := edge) rootless.within gone
  rw [← suffix] at split
  rw [split] at at_
  change ArgumentsAt R src m prior s f start before info (after ++ taken) st inputs a args at at_
  obtain ⟨⟨pi, readAt⟩, read, shape⟩ :=
    assignment_row here.caller here.fn_ here.stands phase moved kind target expr decl inside f.readAct
  have sourceRow := (here.row ran ordinary).resolve_right (by simp [phase])
  have role := here.unprepared ran ordinary
  have startRow : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.readAct := by
    rw [here.own]
    exact sourceRow
  rw [← startRow] at shape
  have item : (rowExprs s0.stmt).head? = some e := by simp [rowExprs, kind, expr]
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ read item shape called
  rw [exec] at ran
  rw [← held] at ran stood
  have row := here.atRow role h.static expressions writeActs readAt
  obtain ⟨insideTarget, place, slots, fits⟩ :=
    assignment_typed here h.accepts h.reads h.laws at_ kind target expr decl built writes
  have went := assignment_follow (own := own) h free reach at_ typed writes row phase .plain
    insideTarget place slots fits edgeFrom admits stood ran
  obtain ⟨d, roots, aside, last, vs, dst, passed, ends, going⟩ := resumed_walk mem call went (fun _ no => nomatch no)
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have onEdge : FormsProof.OnEdge R src f S after := ⟨taken, after_listed at_⟩
  refine ⟨d, roots, taken, late, aside, last, vs, dst, passed, split, ?_, going, ?_⟩
  · exact whole.trans (List.append_cancel_left (suffix.symm.trans ends))
  · exact write_keeps h.accepts h.reads h.laws writeActs here.ready wf admits follow going.along onEdge
      rootless.within (Opening.closed_rootless rootless) at_.place

/-- Take the assignment from the operation result through any displaced
owner's release and the scope ends up to the next arrival. -/
theorem receives_assignment {env : Env} {entryStart : EntryStart} {strand : Strand SourcePt}
    {fn : SourceFn} {s0 p e : Tree} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {w : Witness R} {permits : HostPermits} {received : entryStart.Formed}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {reading : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st reading)
    (kept : OthersKeep R src env made earlier)
    {edge : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : edge ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : edge.call = some c)
    (at_ : ArgumentsAt R src made earlier s g edge.callPoint edge.acts c.info
      (Formed.walkLeaves edge c.after).2 st inputs a args)
    (kind : s0.stmt.prod = "set_stmt")
    (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (phase : g.point.phase = 0) (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (inside : dc.endsRow = false)
    (expressions : ExpressionsTake R src env entryStart made earlier)
    (writeActs : WritesTake R src env entryStart made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    {tag resultName site : String} {nm : String → String}
    (built : callInfoOf (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      (s0.stmt.tokens.length * 4 + 8) dc nm resultName site = some (edge.acts, c.info))
    (writes : targetActs (actReads (R.params src) (R.stateParams src) (R.source src) fn g.point)
      (s0.stmt.tokens.length * 4 + 8) tag c.info.result p = some after)
    (mem : edge ∈ mkEdge fn g.point [] 0 (followingWith fn.body g.point.pos) edge.acts
      (some { info := c.info, after, applies := dc.applies }) [])
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    Receives R src m prior s f made earlier g edge c st a args := by
  intro own r targs called b S vs T origin result typed held admits follow
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  unfold vs at origin admits follow
  rw [← held] at origin admits follow
  obtain ⟨d, roots, taken, late, aside, last, out, dst, _, split, whole, going, same, follows⟩ :=
    assignment_walk h free reach here at_ typed kind target expr decl phase moved inside expressions writeActs
      row.row ordinary called held built writes mem call origin admits follow
  have shape : edge.src = g.point ∧ edge.dst.caller = none := by
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact ⟨rfl, rfl⟩
  rw [held] at going
  exact operation_walk (extra := []) h free known ex ready arrives row here kept live shape.1 dst
    (by rw [dst, shape.2, here.caller]) call at_ split whole (SlotsAfterLeaves.empty empty) going
    (Opening.closed_rootless (Formed.target_rootless writes)) same follows

end Kernel.DescribeProof.InPlaceCalls
