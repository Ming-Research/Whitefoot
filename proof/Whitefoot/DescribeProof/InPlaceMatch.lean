module

public import Whitefoot.DescribeProof.Forms.ResumedMatch
public import Whitefoot.DescribeProof.Forms.ValueMatched
public import Whitefoot.DescribeProof.InPlacePropagation
public import Whitefoot.DescribeProof.Forms.AsideParts
public import Whitefoot.DescribeProof.Forms.ArmEdges
public import Whitefoot.DescribeProof.InPlaceTest

/-!
# The selected arm of an operation used as a scrutinee

The argument acts belong to the call. The arm fact, payload reads and
declarations belong to its continuation. Use the arm table from #2122
without assuming that evaluation of the scrutinee has no declared call.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {fn : SourceFn} {name : String} {pos : SPos} {caller : Option SiteCaller}
  {stmt cond : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

/-- Read the original scrutinee at the operation's declared result
type. No delivery to a resumed result slot is involved. -/
theorem operation_arm_table {bound : List (String × Owned)}
    (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (mem : fn ∈ src.fns) (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some stmt)
    (is : Matches stmt.stmt cond) (decl : declaredCall? prm sp src fn.name cond = some dc) :
    testKind? stmt.stmt = some "match_stmt" ∧
    ArmsRead σ prm src (armsOf stmt.stmt) dc.decl.resultTy ∧
    ∀ v, σ.typed v dc.decl.resultTy = true → SelectsArm σ prm src (armsOf stmt.stmt) dc.decl.resultTy v := by
  have inside := FormsProof.dispatched_typed here stands (grown_at reads mem stands) is
  rw [call_dispatched decl] at inside
  have ty := ListCalls.declared_expr_type reads mem inside is.prod decl
  have type : sp.exprTy fn pos (dispatchedExpr cond) = some dc.decl.resultTy := by
    rw [call_dispatched decl]
    exact ty
  exact ⟨is.testKind, arms_read reads mem stands is.self here is.expr type,
    arms_fit reads mem stands is.self here is.expr type laws⟩

def operationArms (prm : RowParams) (src : Source) (stmt : Tree) (pos : SPos) (v : String) :
    List (List (Act σ) × List String) :=
  armedSteps prm src stmt pos (fun tag => s!"{pos}.{0} {tag}") [] v (some (.value (binderName "%scrutinee" pos) v))

theorem match_call_edges (kind : testKind? stmt = some "match_stmt")
    (expr : ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (here : dc.endsRow = false)
    (existsEdge : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel ≠ []) :
    let pt : SourcePt := ⟨name, pos, 0, caller⟩
    ∃ (acts : List (Act σ)) (info : CallInfo σ), info.resultTy = dc.decl.resultTy ∧
      stmtEdges prm sp src fn pt stmt rd fuel =
        (operationArms (σ := σ) prm src stmt pos info.result).zipIdx.flatMap fun ((steps, established), k) =>
          mkEdge fn pt established k
            (testTarget posInfo fn pos 0 established stmt k (testEdge fn.body pos stmt (followingWith fn.body pos) k))
            acts (some { info, after := steps, applies := dc.applies }) [] := by
  intro pt
  cases found : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    apply False.elim
    apply existsEdge
    simp only [stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true, ↓reduceIte, found]
    apply List.flatMap_eq_nil_iff.2
    rintro ⟨⟨_, _⟩, _⟩ _
    rfl
  | some pair =>
    obtain ⟨acts, info⟩ := pair
    have names : info.result = s!"{pos}.0 {"result"}" ∧ info.resultTy = dc.decl.resultTy := by
      unfold callInfoOf callInfoBy at found
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 found
      cases eq
      exact ⟨rfl, rfl⟩
    refine ⟨acts, info, names.2, ?_⟩
    simp only [pt, stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true,
      ↓reduceIte, found, Nat.reduceBEq, List.append_nil, names.1] <;> rfl

/-- The selected ordinal supplies the entire ordered payload walk and
the roots established by that same arm. The target includes any phase
needed to leave scopes. -/
theorem selected_call_arm {pt : SourcePt} (phase : pt.phase = 0) (kind : testKind? stmt = some "match_stmt")
    (expr : ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (here : dc.endsRow = false)
    (self : stmt.stmt = stmt) (loops : stmt.prod ≠ "for_stmt") (holds : stmt.prod ≠ "atomic_stmt")
    (existsEdge : stmtEdges prm sp src fn pt stmt rd fuel ≠ [])
    {k : Nat} {w : Owned} (fits : SelectsArm σ prm src (armsOf stmt) dc.decl.resultTy w)
    (selected : selectArm prm src (armsOf stmt) w = .ok k) {q : Arrival}
    (stays : leavesAtomic fn.body pt.pos pt.pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase pt.pos (leavePhase k) ((boundIn stmt k (pt.pos ++ [k])).map (·.2)) = [])
    (chosen : testTarget posInfo fn pt.pos pt.phase ((boundIn stmt k (pt.pos ++ [k])).map (·.2)) stmt k
      (testEdge fn.body pt.pos stmt (followingWith fn.body pt.pos) k) = some q) :
    let established := (boundIn stmt k (pt.pos ++ [k])).map (·.2)
    ∃ (info : CallInfo σ), ∃ pats arm, ∃ (steps : List (Act σ)), ∃ hold drop zs,
      info.resultTy = dc.decl.resultTy ∧ (armsOf stmt).mapM (patternOf prm src) = some pats ∧
      (armsOf stmt)[k]? = some arm ∧
      ArmAdds stmt pt.pos (fun tag => s!"{pt.pos}.{0} {tag}") [] info.result
        (some (.value (binderName "%scrutinee" pt.pos) info.result)) pats arm k hold drop zs (steps, established) ∧
      ∃ e ∈ stmtEdges prm sp src fn pt stmt rd fuel,
        e.dst = { fn := pt.fn, pos := q.1.1, phase := q.1.2 } ∧
        e.call = some { info, after := steps, applies := dc.applies } ∧ e.exit = none ∧
        ∃ before, e ∈ mkEdge fn pt established k
          (testTarget posInfo fn pt.pos pt.phase established stmt k (testEdge fn.body pt.pos stmt (followingWith fn.body pt.pos) k))
          before (some { info, after := steps, applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  let pt : SourcePt := ⟨name, pos, 0, caller⟩
  intro established
  obtain ⟨acts, info, typed, table⟩ := match_call_edges kind expr decl here existsEdge
  have nonempty : operationArms (σ := σ) prm src stmt pos info.result ≠ [] := by
    intro empty
    rw [empty] at table
    exact existsEdge table
  unfold operationArms at nonempty
  obtain ⟨pats, patterns, allArms, details⟩ := armed_at self loops holds nonempty
  obtain ⟨arm, _, atArm, _⟩ := selected_says patterns fits selected
  obtain ⟨⟨steps, roots⟩, at_⟩ := allArms k arm atArm
  obtain ⟨a, hold, drop, zs, found, adds⟩ := details k _ at_
  have same := Option.some.inj (found.symm.trans atArm)
  subst a
  have eq : roots = established := adds.established
  subst roots
  obtain ⟨e, mem, dst, call, exit⟩ := test_edge (fn := fn) (pt := pt) (stmt := stmt) (k := k)
    (established := established) (target := testEdge fn.body pos stmt (followingWith fn.body pos) k)
    (acts := acts) (c := { info, after := steps, applies := dc.applies }) stays quiet chosen
  refine ⟨info, pats, arm, steps, hold, drop, zs, typed, patterns, atArm, adds, e, ?_, dst, call, exit, acts, mem⟩
  rw [table]
  exact List.mem_flatMap.2 ⟨((steps, established), k), List.mk_mem_zipIdx_iff_getElem?.2 at_, mem⟩

/-- The actual selection supplies the arm fact, including the negative
facts for the earlier patterns when the default arm is taken. -/
theorem selected_after_call {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting source)} {a : ArrivalAt (R.setting source)} {inputs : SValuation → Prop}
    {v site : String} {pats : List ArmPattern} {k : Nat} {w : Owned} {ty : (R.setting source).Ty}
    (along : AlongFrom R source m prior s f st inputs (some a) [] a inputs)
    (wf : st.WellFormed = true) (isVal : st.isVal (st.canon v) = true)
    (typed : st.tyOf (st.canon v) = some ty)
    (value : ∀ u, inputs u → CoversUnder (R.setting source) st a u →
      contentIn (evalAll (R.setting source) u st) (st.canon v) = some (.owned w))
    (patterns : (armsOf stmt).mapM (patternOf (R.params source) (R.source source)) = some pats)
    (fits : SelectsArm (R.setting source) (R.params source) (R.source source) (armsOf stmt) ty w)
    (selected : selectArm (R.params source) (R.source source) (armsOf stmt) w = .ok k) :
    AlongFrom R source m prior s f st inputs (some a) [.arm v pats k site] a
      (FromAct st (.arm v pats k site) a a inputs) := by
  obtain ⟨_, _, _, pattern, _, says, before, _⟩ := selected_says patterns fits selected
  have taken := taken_selected (site := site) wf pattern isVal typed value says before
  exact along.step taken fun _ => rfl

/-- Without binders the selected arm adds only the arm fact. This also
covers a default arm reached after rejecting earlier patterns. -/
theorem operation_arm_bare {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {S : State (R.setting source)} {b : ArrivalAt (R.setting source)} {vs : SValuation → Prop}
    {v site : String} {pats : List ArmPattern} {k : Nat} {w : Owned} {ty : (R.setting source).Ty}
    {strand : Strand SourcePt} {own : List RowEvent} {arm : Tree} {established : List String}
    {target : Option Arrival} {ph : Nat}
    (stays : leavesAtomic fn.body f.point.pos f.point.pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn f.point.pos ph f.point.pos (leavePhase k) established = [])
    (along : AlongFrom R source m prior s f S vs (some b) [] b vs)
    (places : b.place = (R.reading source m prior s f).place)
    (valid : ValidAs m s f.readAct own S b)
    (wf : S.WellFormed = true) (isVal : S.isVal (S.canon v) = true)
    (typed : S.tyOf (S.canon v) = some ty)
    (value : ∀ u, vs u → CoversUnder (R.setting source) S b u →
      contentIn (evalAll (R.setting source) u S) (S.canon v) = some (.owned w))
    (patterns : (armsOf stmt).mapM (patternOf (R.params source) (R.source source)) = some pats)
    (fits : SelectsArm (R.setting source) (R.params source) (R.source source) (armsOf stmt) ty w)
    (selected : selectArm (R.params source) (R.source source) (armsOf stmt) w = .ok k)
    (bare : armBinders arm = []) :
    let dest := testTarget posInfo fn f.point.pos ph established stmt k target
    let row := writeAll (armWrites (R.params source) (R.source source) f.readAct f.point.pos k (some arm) none w)
      (goOn { f.point with phase := ph } dest)
    let first : List (Act (R.setting source)) := [.arm v pats k site]
    let es := mkEdge fn { f.point with phase := ph } established k dest first none []
    Formed.Within first ∧ Opening.Closed first ∧
      Does strand.reach (WentCut R source m prior s f S vs (some b) strand.reach es first [] [])
        True row b.store own := by
  intro dest row first es
  have step := selected_after_call (site := site) along wf isVal typed value patterns fits selected
  have simple : Formed.Rootless first := Formed.rootless_one rfl
  have kept : ValidAs m s f.readAct own (S.applyAll first) b := by
    intro r mem
    obtain ⟨old, here, eq⟩ := rootless_roots simple S r mem
    rw [← eq]
    exact valid old here
  refine ⟨simple.within, Opening.closed_cons rfl Opening.closed_nil, ?_⟩
  unfold row
  rw [armWrites_bare bare]
  have finish := does_goOn_from (P := { f.point with phase := ph }) (stmt := stmt) (i := k) (k := k) (taken := [])
    (target := target) (owns := []) (es := es) (Site := True) (r := strand.reach)
    (extra := []) (aside := []) stays quiet simple.within (congrFun places) step
    (fun _ h => nomatch h) (fun _ h => nomatch h) (RowLeaves.same kept [])
    (fun e mem => by simp only [List.append_nil, List.map_nil] at mem; exact mem)
  rw [List.append_nil] at finish
  exact finish

def armPart (pos : SPos) (k : Nat) (variant : String) (fields : List String)
    (z : (String × String) × Act σ × Act σ) : PartTaken σ :=
  ⟨.payload variant z.1.1, (fields.findIdx? (· == z.1.1)).getD 0,
    armName pos k s!"payload {z.1.2}", z.2.1⟩

def armBinding (pos : SPos) (k : Nat) (fields : List String) (w : Owned)
    (z : (String × String) × Act σ × Act σ) : PartBinding :=
  ⟨z.1.2, binderName z.1.2 (pos ++ [k]), armName pos k s!"payload {z.1.2}",
    armName pos k s!"version {z.1.2}", .owned ((((partsOf w)[(fields.findIdx? (· == z.1.1)).getD 0]?).bind id).getD w)⟩

/-- Recover the exact read prefix and declaration suffix from the
selected edge. The row and the acts agree on the field table even
when the pattern lists fields out of order. -/
theorem operation_payloads {ty : σ.Ty} {w : Owned} {k : Nat} {arm : Tree}
    {pats : List ArmPattern} {v : String} {hold drop steps : List (Act σ)}
    {zs : List ((String × String) × Act σ × Act σ)} {roots : List String}
    (arms : ArmsRead σ prm src (armsOf stmt) ty)
    (patterns : (armsOf stmt).mapM (patternOf prm src) = some pats)
    (fits : SelectsArm σ prm src (armsOf stmt) ty w)
    (selected : selectArm prm src (armsOf stmt) w = .ok k)
    (atArm : (armsOf stmt)[k]? = some arm)
    (add : ArmAdds stmt pos (fun tag => s!"{pos}.{0} {tag}") [] v
      (some (.value (scrutineeName pos) v)) pats arm k hold drop zs (steps, roots))
    (bound : zs ≠ []) :
    ∃ (t : Tok), ∃ rest tag fields names heap parts, ∃ (xs : List (PartTaken σ)),
      arm.kids = .leaf t :: rest ∧ prm.arm src arm = some (tag, fields) ∧
      pats[k]? = some (.variant t.text) ∧ σ.variants ty = some names ∧
      indexIn t.text names = some tag ∧ VariantRead σ ty t.text tag fields ∧
      w = .agg heap tag parts ∧ xs = zs.map (armPart pos k t.text fields) ∧
      (∀ z ∈ zs, z.1.1 ∈ fields) ∧
      steps = [.arm v pats k s!"{pos}.{0} {s!"arm {k}"}"] ++
        [.declare (scrutineeName pos) (scrutineeName pos) v s!"{v} held"] ++ xs.map PartTaken.act ++
        zs.map (·.2.2) ++ [.leave (scrutineeName pos)] ∧
      (∀ y ∈ xs, ∃ field ∈ fields, y.step = .payload t.text field ∧
        y.index = (fields.findIdx? (· == field)).getD 0 ∧
        y.act = .read y.name (scrutineeName pos) [y.step]) ∧
      ∀ z ∈ zs, z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k]))
        (armName pos k s!"payload {z.1.2}") (armName pos k s!"version {z.1.2}") := by
  obtain ⟨a, _, found, atPat, patOf, says, _, known⟩ := selected_says patterns fits selected
  have eq := Option.some.inj (found.symm.trans atArm)
  subst a
  obtain ⟨matched, t, rest, n, fields, names, tag, same, kids, row, read, member,
    pattern, variants, index, tagged, holds, drops, each⟩ :=
    add.payloads arms atArm atPat patOf says known bound
  have value := Option.some.inj same
  subst matched
  have agrees := read.1
  rw [variants, Option.bind_some, index] at agrees
  have equal := Option.some.inj agrees
  subst n
  obtain ⟨heap, parts, rfl⟩ : ∃ heap parts, w = .agg heap tag parts := by
    cases w with
    | agg heap i parts => cases tagged; exact ⟨heap, parts, rfl⟩
    | _ => cases tagged
  let part := armPart (σ := σ) pos k t.text fields
  refine ⟨t, rest, tag, fields, names, heap, parts, zs.map part, kids, row, pattern, variants, index,
    read, rfl, rfl, member, ?_, ?_, fun z mem => (each z mem).2⟩
  · have walks := add.steps
    dsimp only at walks
    rw [walks, holds, drops, List.map_map]
    simp [Matched.value, part, armPart, Function.comp_def]
  · intro y mem
    obtain ⟨z, there, rfl⟩ := List.mem_map.1 mem
    exact ⟨z.1.1, member z there, rfl, rfl, (Option.some.inj (each z there).1).symm⟩

/-- The ordered reads before the first binder on a consuming arm.
The field index is looked up in the arm declaration even when the
source lists its binders in a different order. -/
theorem operation_arm_reads {R : Reader} {source : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {sid : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {initial : State (R.setting source)} {inputs args : SValuation → Prop}
    {a : ArrivalAt (R.setting source)} {q : SPt} {before tail : List (Act (R.setting source))}
    {info : CallInfo (R.setting source)} {entry : RootEntry (R.setting source).toRelSetting}
    {own : List RowEvent} {next : Row SourcePt} {pats : List ArmPattern} {site variant : String}
    {names fields : List String} {k tag n : Nat} {heap : Bool} {parts : Parts}
    (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    (xs : List (PartTaken (R.setting source)))
    (pattern : pats[k]? = some (.variant variant))
    (variants : (R.setting source).variants info.resultTy = some names)
    (index : indexIn variant names = some tag)
    (read : VariantRead (R.setting source) info.resultTy variant n fields)
    (each : ∀ y ∈ xs, ∃ field ∈ fields, y.step = .payload variant field ∧
      y.index = (fields.findIdx? (· == field)).getD 0 ∧
      y.act = .read y.name (scrutineeName f.point.pos) [y.step])
    (typed : ResultEntry (R.setting source) info entry) (held : entry.held = .owned (.agg heap tag parts)) :
    let o := scrutineeName f.point.pos
    let ver := s!"{info.result} held"
    let acts : List (Act (R.setting source)) :=
      [] ++ [.arm info.result pats k site] ++ [.declare o o info.result ver] ++ xs.map PartTaken.act
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned (.agg heap tag parts)) args
    ArgumentsAt R source m prior sid f q before info (acts ++ tail) initial inputs a args →
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand next own [] b →
    ∃ d last, AlongFrom R source m prior sid f S vs (some b) acts d last ∧
      d.place = b.place ∧
      d.store = b.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      Aside R source m sid f S own acts d o ver (.agg heap tag parts) info.resultTy ∧
      ∀ y ∈ xs, ∃ u, (partsOf (.agg heap tag parts))[y.index]? = some (some u) ∧
        ∀ v, last v → CoversUnder (R.setting source) (S.applyAll acts) d v →
          contentIn (evalAll (R.setting source) v (S.applyAll acts)) ((S.applyAll acts).canon y.name) =
            some (.owned u) ∧ ValueTyped (S.applyAll acts) v y.name := by
  intro o ver acts b S vs at_ origin stood
  have operands := (WaysKept.call_operands h.reads at_.into).operands
  obtain ⟨wf, along, ty, content, fits, loc, spare⟩ :=
    temporary_at_call (tmp := "%scrutinee") (by decide +kernel) h known plain here others at_
      operands typed held origin stood
  have edge : FormsProof.OnEdge R source f S acts := ⟨tail, after_listed at_⟩
  have aggregate : (R.setting source).typed (.agg heap tag parts) info.resultTy = true := by
    obtain ⟨_, _, _, same, ok⟩ := typed
    cases held.symm.trans same
    exact ok
  have full := value_full h.laws _ aggregate heap tag parts rfl
  refine outcome_parts_from (site := site) (ver := ver) (o := o) (done := [])
    (fun _ on => on.formed_prefix h.accepts h.reads) h.laws wf writes here.ready here.at_ h.validity
    xs edge along pattern ty variants index (fun v hv _ => content v hv) fits (binder_own _ _) loc spare
    stood.valid full ?_
  intro y mem
  obtain ⟨field, member, step, ordinal, act⟩ := each y mem
  refine ⟨⟨variant, field, step⟩, act, ?_⟩
  rw [step, ordinal]
  exact payload_step variants index read member

/-- Locate the cut before asking for ArgumentsAt on the resulting prefix. -/
theorem arm_payload_prefix {v site : String} {pats : List ArmPattern} {k : Nat}
    {zs : List ((String × String) × Act σ × Act σ)} {xs : List (PartTaken σ)}
    (declares : ∀ z ∈ zs, z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k]))
      (armName pos k s!"payload {z.1.2}") (armName pos k s!"version {z.1.2}"))
    (reads : ∀ y ∈ xs, y.act = .read y.name (scrutineeName pos) [y.step]) :
    let o := scrutineeName pos
    let first : List (Act σ) := [.arm v pats k site] ++ [.declare o o v s!"{v} held"] ++
      xs.map PartTaken.act ++ zs.map (·.2.2)
    Formed.Within first ∧ Opening.Closed first := by
  intro o first
  have shape : ∀ act ∈ first, Formed.crosses act = false ∧ Opening.opening act = false := by
    intro act mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with head | payload
      · rcases List.mem_append.1 head with said | held_
        · have eq := List.mem_singleton.1 (show act ∈ [.arm v pats k site] from said)
          rw [eq]
          exact ⟨rfl, rfl⟩
        · rw [List.mem_singleton.1 held_]
          exact ⟨rfl, Opening.opening_binder _ _ _ _ _⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 payload
        rw [reads y hy]
        exact ⟨rfl, rfl⟩
    · obtain ⟨z, hz, eq⟩ := List.mem_map.1 mem
      rw [← eq, declares z hz]
      exact ⟨rfl, Opening.opening_binder _ _ _ _ _⟩
  exact ⟨fun act mem => (shape act mem).1, fun act mem => (shape act mem).2⟩

/-- Execute the binder writes after the payload walk. Only the symbolic
scrutinee remains to leave when the row reaches its control. -/
theorem operation_arm_binds {R : Reader} {source : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {sid : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {initial : State (R.setting source)} {inputs args : SValuation → Prop}
    {a : ArrivalAt (R.setting source)} {q : SPt} {before tail : List (Act (R.setting source))}
    {info : CallInfo (R.setting source)} {entry : RootEntry (R.setting source).toRelSetting}
    {own : List RowEvent} {pats : List ArmPattern} {site : String}
    {names fields : List String} {k tag : Nat} {heap : Bool} {parts : Parts}
    (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {t : Tok} {arm : Tree} {rest : List Tree}
    {zs : List ((String × String) × Act (R.setting source) × Act (R.setting source))}
    {established : List String} {target : Option Arrival} {ph : Nat} {tree : Tree}
    (stays : leavesAtomic fn.body f.point.pos f.point.pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn f.point.pos ph f.point.pos (leavePhase k) established = [])
    (kids : arm.kids = .leaf t :: rest) (table : (R.params source).arm (R.source source) arm = some (tag, fields))
    (binders : armBinders arm = zs.map Prod.fst)
    (member : ∀ z ∈ zs, z.1.1 ∈ fields)
    (fresh : ∀ x ∈ armBinders arm, binderName x.2 (f.point.pos ++ [k]) ≠ scrutineeName f.point.pos)
    (declares : ∀ z ∈ zs, z.2.2 = .declare z.1.2 (binderName z.1.2 (f.point.pos ++ [k]))
      (armName f.point.pos k s!"payload {z.1.2}") (armName f.point.pos k s!"version {z.1.2}"))
    (pattern : pats[k]? = some (.variant t.text))
    (variants : (R.setting source).variants info.resultTy = some names)
    (index : indexIn t.text names = some tag)
    (read : VariantRead (R.setting source) info.resultTy t.text tag fields)
    (typed : ResultEntry (R.setting source) info entry) (held : entry.held = .owned (.agg heap tag parts)) :
    let pos := f.point.pos
    let o := scrutineeName pos
    let value := Owned.agg heap tag parts
    let xs := zs.map (armPart pos k t.text fields)
    let ds := zs.map (·.2.2)
    let acts : List (Act (R.setting source)) :=
      [] ++ [.arm info.result pats k site] ++ [.declare o o info.result s!"{info.result} held"] ++ xs.map PartTaken.act
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned value) args
    let dest := testTarget posInfo fn pos ph established tree k target
    let next := goOn { f.point with phase := ph } dest
    let row := writeAll (armWrites (R.params source) (R.source source) f.readAct pos k (some arm) none value) next
    (∀ y ∈ xs, ∃ field ∈ fields, y.step = .payload t.text field ∧
      y.index = (fields.findIdx? (· == field)).getD 0 ∧ y.act = .read y.name o [y.step]) →
    ArgumentsAt R source m prior sid f q before info ((acts ++ ds) ++ tail) initial inputs a args →
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand row own [] b →
    let first := acts ++ ds
    let es := mkEdge fn { f.point with phase := ph } established k dest (first ++ [.leave o]) none []
    Formed.Within first ∧ Opening.Closed first ∧
      Does strand.reach (WentCut R source m prior sid f S vs (some b) strand.reach es first [] [o])
        True row b.store own := by
  intro pos o value xs ds acts b S vs dest next row each at_ origin stood first es
  obtain ⟨within_, closed⟩ := arm_payload_prefix (v := info.result) (pats := pats) (site := site)
    (pos := pos) (k := k) declares (xs := xs) (fun y hy => by
      obtain ⟨_, _, _, _, read_⟩ := each y hy
      exact read_)
  refine ⟨within_, closed, ?_⟩
  let Post := WentCut R source m prior sid f S vs (some b) strand.reach es first [] [o]
  have finish : ∀ c out store events, AlongFrom R source m prior sid f S vs (some b) (acts ++ ds) c out →
      (∀ r, c.place r = (R.reading source m prior sid f).place r) →
      RowPrefix strand.reach (Code.rowAt (R.code source) f.point f.act) m.store next store events →
      RowLeaves m sid f.readAct events store (S.applyAll (acts ++ ds)) c [o] [o] [] →
      Does strand.reach Post True next store events := by
    intro c out store events along places _ left
    have step := does_goOn_from (P := { f.point with phase := ph }) (stmt := tree) (i := k) (k := k) (taken := [])
      (target := target) (owns := []) (es := es) (Site := True) (r := strand.reach)
      (extra := [o]) (aside := [o]) stays quiet within_ places along
      (fun x mem => ⟨pos, .inl (List.mem_singleton.1 mem)⟩)
      (fun x mem => by rw [List.mem_singleton.1 mem]; exact binder_own _ _) left
      (fun e mem => by rw [List.append_nil] at mem; exact mem)
    rw [List.append_nil] at step
    exact step
  have edge : FormsProof.OnEdge R source f S (acts ++ ds) := ⟨tail, after_listed at_⟩
  have suffix := at_
  rw [List.append_assoc acts ds tail] at suffix
  obtain ⟨d, last, along, placed, store, aside, values⟩ :=
    operation_arm_reads (site := site) h known plain here others writes xs pattern variants index read each
      typed held suffix origin stood
  let binder := armBinding (σ := R.setting source) pos k fields value
  have declarations : (zs.map binder).map PartBinding.act = ds := by
    rw [List.map_map]
    exact List.map_congr_left fun z mem => (declares z mem).symm
  obtain ⟨written, actual⟩ := payload_writes (act := f.readAct) (pos := pos) (k := k)
    (part := armPart pos k t.text fields) (binder := binder) kids table binders
    (fun z mem => ⟨member z mem, rfl, rfl, rfl, rfl⟩) values
  have path := stood.path
  unfold row at path ⊢
  rw [written] at path ⊢
  rw [← declarations] at edge finish
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  refine does_binds_beside_from (aside := [o]) (fun _ on => on.formed_prefix h.accepts h.reads)
    h.laws wf
    writes here.ready here.at_ here.reach_plain (zs.map binder) along edge
    (fun r => congrFun (placed.trans at_.place) r) ?_ actual path ?_ ?_ aside.valid ?_
  · intro y mem
    obtain ⟨z, there, rfl⟩ := List.mem_map.1 mem
    exact ⟨binder_own _ _, fun h => fresh z.1 (by rw [binders]; exact List.mem_map_of_mem there)
      (List.mem_singleton.1 h)⟩
  · rw [store]
    exact ⟨fun r off => (Store.root?_setRoot_other _ _ (off _ List.mem_cons_self)).symm,
      fun _ _ _ => by rw [FrameStep.setRoot_acts]⟩
  · intro z mem
    rw [List.mem_singleton.1 mem]
    refine .inr fun h got => ?_
    rw [aside.root] at got
    cases got
    rfl
  · intro c out u events more places path' beside valid kept
    refine finish c out u events more places path' ⟨by rw [List.append_nil]; exact valid, beside, ?_, ?_⟩
    · intro x mem
      rw [List.mem_singleton.1 mem]
      exact .inl ⟨⟨pos, .inl rfl⟩, List.mem_cons_self⟩
    · intro x mem _ h got
      rw [List.mem_singleton.1 mem, kept _ List.mem_cons_self, aside.root] at got
      cases got
      rfl

/-- Rejoin the selected call edge after dispatch. The arm bindings remain
in scope. The symbolic scrutinee leaves first, then the local scope
ends, then the temporary operands of a preceding partial move. -/
theorem operation_arm_walk {R : Reader} {source : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {initial : State (R.setting source)} {inputs args vs : SValuation → Prop}
    {a b : ArrivalAt (R.setting source)} {ed base : SymEdge (R.setting source)} {ph : Nat} {saved : List String}
    {localCall : SymCall (R.setting source)} {c : SymCall (R.setting source)}
    {established extra : List String} {k : Nat} {target next : Option Arrival}
    {arm : Tree} {value : Owned}
    {before first : List (Act (R.setting source))} {r : StrandReach}
    {own events : List RowEvent} {store : Store} {ctl : Control SourcePt}
    (h : DescribePremises w permits source env start received)
    (writes : WritesTake R source env start m prior) (ready : Ready m s f)
    (mem : base ∈ mkEdge fn { f.point with phase := ph } established k target before (some localCall) [])
    (called : base.call = some localCall) (dstEq : ed.dst = base.dst)
    (suffix : c.after = localCall.after ++ saved.map Act.leave)
    (steps : localCall.after = first ++ extra.map Act.leave) (only : ∀ x ∈ extra, ActsOnly x)
    (at_ : ArgumentsAt R source m prior s f ed.callPoint ed.acts c.info
      (Formed.walkLeaves ed c.after).2 initial inputs a args)
    (places : b.place = a.place)
    (sel : selectArm (R.params source) (R.source source) (armsOf stmt) value = .ok k)
    (atArm : (armsOf stmt)[k]? = some arm)
    (est : established = (boundIn stmt k (f.point.pos ++ [k])).map (·.2))
    (dest : target = testTarget posInfo fn f.point.pos ph established stmt k
      (testEdge fn.body f.point.pos stmt next k))
    (ran : execRow r (dispatched (R.params source) (R.source source) f.readAct fn { f.point with phase := ph } stmt [] next none
      (.owned value)) b.store own = .ok store events ctl) :
    let row := writeAll (armWrites (R.params source) (R.source source) f.readAct f.point.pos k (some arm) none value)
      (goOn { f.point with phase := ph } target)
    let S := callContinuation (R.setting source) (initial.applyAll ed.acts) c.info
    (∃ v, vs v ∧ CoversUnder (R.setting source) S b v) →
    (∀ v, vs v → CoversUnder (R.setting source) S b v → versionsFollow (R.setting source) S v b = true) →
    (Formed.Within first ∧ Opening.Closed first ∧
      Does r (WentCut R source m prior s f S vs (some b) r
        (mkEdge fn { f.point with phase := ph } established k target (first ++ extra.map Act.leave) none []) first [] extra)
        True row b.store own) →
    ∃ (d : SymEdge (R.setting source)), ∃ roots taken late aside last out,
      d.dst = ed.dst ∧
      Formed.walkLeaves ed c.after = (late, first ++ taken) ∧
      taken ++ late = (extra ++ roots ++ saved).map Act.leave ∧
      GoingCut R source m prior s f S vs (some b) r d store events ctl first [] extra roots aside last out ∧
      b.sameBut last ∧ ∀ v, out v → CoversUnder (R.setting source) (S.applyAll first) last v →
        versionsFollow (R.setting source) (S.applyAll first) v last = true := by
  intro row S admits follow walked
  rw [dispatched_arm (P := { f.point with phase := ph }) sel atArm est, List.append_nil, ← dest] at ran
  obtain ⟨within_, closed, does_⟩ := walked
  have went := does_.1 _ _ _ ran
  rw [← steps] at went
  obtain ⟨d, roots, aside, last, out, dst, _, ends, going⟩ := resumed_walk mem called went only
  obtain ⟨taken, late, split, whole⟩ := split_call_leaves (e := ed) within_ (extra ++ roots ++ saved)
  rw [List.map_append, ← List.append_assoc, ← ends, ← suffix] at split
  have arg := at_
  rw [split] at arg
  change ArgumentsAt R source m prior s f ed.callPoint ed.acts c.info (first ++ taken) initial inputs a args at arg
  have onEdge : FormsProof.OnEdge R source f S first := ⟨taken, after_listed arg⟩
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws arg.into arg.state
  exact ⟨d, roots, taken, late, aside, last, out, dst.trans dstEq.symm, split, whole, going,
    write_keeps h.accepts h.reads h.laws writes ready wf admits follow going.along onEdge
      within_ closed (places.trans at_.place)⟩

/-- Dispatch on the actual operation result. A bare arm contributes just
its fact. A consuming arm also reads and binds the selected payloads. -/
theorem arm_receives {R : Reader} {source : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m later : Machine SourcePt} {prior past : List (Machine SourcePt)} {sid : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {initial : State (R.setting source)}
    {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting source)}
    (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (free : RaceFreeRuns (R.started source start received) env)
    (ex : Execution (R.started source start received) env (later :: past))
    (ready : Ready later sid g) (arrives : Reader.Arrives (later :: past) sid g)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source past sid g.readAct m prior f strand store events ctl)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {expr arm tree : Tree} {ph : Nat} {scope : List (String × String)} {next : Option Arrival}
    (statement : statementRead (R.params source) (R.source source) fn f.point = some (tree, scope, fuel))
    (item : (rowExprs tree).head? = some expr)
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel expr
        (dispatched (R.params source) (R.source source) f.readAct fn { f.point with phase := ph } tree [] next none))
    {ed base : SymEdge (R.setting source)} {localCall : SymCall (R.setting source)} {c : SymCall (R.setting source)} {k : Nat}
    {established : List String} {before hold drop : List (Act (R.setting source))}
    {zs : List ((String × String) × Act (R.setting source) × Act (R.setting source))}
    {pats : List ArmPattern} {callee : String} {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R source m sid f callee ts u own r)
    (arms : ArmsRead (R.setting source) (R.params source) (R.source source) (armsOf tree) c.info.resultTy)
    (patterns : (armsOf tree).mapM (patternOf (R.params source) (R.source source)) = some pats)
    (fits : SelectsArm (R.setting source) (R.params source) (R.source source) (armsOf tree) c.info.resultTy r)
    (sel : selectArm (R.params source) (R.source source) (armsOf tree) r = .ok k)
    (atArm : (armsOf tree)[k]? = some arm)
    (add : ArmAdds tree f.point.pos (fun tag => s!"{f.point.pos}.{0} {tag}") [] c.info.result
      (some (.value (scrutineeName f.point.pos) c.info.result)) pats arm k hold drop zs (localCall.after, established))
    (fresh : ∀ x ∈ armBinders arm, binderName x.2 (f.point.pos ++ [k]) ≠ scrutineeName f.point.pos)
    (stays : leavesAtomic fn.body f.point.pos f.point.pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn f.point.pos ph f.point.pos (leavePhase k) established = [])
    (live : ed ∈ Formed.liveEdges (R.params source) (R.stateParams source) (R.source source) fn)
    (mem : base ∈ mkEdge fn { f.point with phase := ph } established k
      (testTarget posInfo fn f.point.pos ph established tree k
        (testEdge fn.body f.point.pos tree next k)) before (some localCall) [])
    (baseCall : base.call = some localCall) (from_ : ed.src = f.point) (dstEq : ed.dst = base.dst)
    (saved : List String)
    (spent : ∀ x ∈ saved, referentBinding x = none ∧
      Unselected (m.emit sid (events.map RowEvent.toEvKind)).trace (.binding f.readAct x))
    (suffix : c.after = localCall.after ++ saved.map Act.leave)
    (call : ed.call = some c)
    (at_ : ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info
      (Formed.walkLeaves ed c.after).2 initial inputs a args)
    (empty : hiddenSlots (R.params source) (R.stateParams source) (R.source source) (R.symbolic source)
      (Code.rowAt (R.code source) g.point g.act) g.point g.readAct = []) :
    Receives R source later past sid g m prior f ed c initial a args := by
  intro ev result targs called b S vs T origin entry typed held admits follow
  obtain ⟨_, _, _, same⟩ := called.same op
  subst result
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_
    statement item shape called
  have ran := row.row
  rw [exec] at ran
  let pos := f.point.pos
  let site := s!"{pos}.{0} {s!"arm {k}"}"
  let target := testEdge fn.body pos tree next k
  let dest := testTarget posInfo fn pos ph established tree k target
  let actual := writeAll (armWrites (R.params source) (R.source source) f.readAct pos k (some arm) none r)
    (goOn { f.point with phase := ph } dest)
  have est : established = (boundIn tree k (pos ++ [k])).map (·.2) := add.established
  rw [dispatched_arm (P := { f.point with phase := ph }) sel atArm est, List.append_nil] at stood
  suffices ∃ (first : List (Act (R.setting source))) (extra : List String),
      localCall.after = first ++ extra.map Act.leave ∧ (∀ x ∈ extra, ActsOnly x) ∧
      Formed.Within first ∧ Opening.Closed first ∧
      Does strand.reach (WentCut R source m prior sid f S vs (some b) strand.reach
        (mkEdge fn { f.point with phase := ph } established k dest (first ++ extra.map Act.leave) none []) first [] extra)
        True actual b.store ev by
    obtain ⟨first, extra, steps, only, walked⟩ := this
    obtain ⟨d, roots, taken, late, aside, last, out, dst, split, whole, going, kept, versions⟩ :=
      operation_arm_walk (b := b) (vs := vs) h writes here.ready mem baseCall dstEq suffix steps only at_ rfl
        sel atArm est rfl ran admits follow walked
    have caller : ed.dst.caller = none := by
      rw [dstEq]
      obtain ⟨⟨⟨p, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
      rw [← eq]
    exact operation_walk_with (extra := extra) h free known ex ready arrives row here others live
      from_ dst (by rw [dst, caller, here.caller]) call at_ saved spent split whole (SlotsAfterLeaves.empty empty)
      going walked.2.1 kept versions
  by_cases bare : zs = []
  · obtain ⟨noHold, noDrop⟩ := add.bare bare
    let first : List (Act (R.setting source)) := [.arm c.info.result pats k site]
    have steps : localCall.after = first ++ ([] : List String).map Act.leave := by
      have eq := add.steps
      dsimp only at eq
      rw [eq, noHold, noDrop, bare] <;> rfl
    refine ⟨first, [], steps, (fun _ no => nomatch no), ?_⟩
    have within_ : Formed.Within first := (show Formed.Rootless first from Formed.rootless_one rfl).within
    obtain ⟨taken, late, split, _⟩ := split_call_leaves (e := ed) within_ saved
    have full : c.after = first ++ saved.map Act.leave := by rw [suffix, steps, List.map_nil, List.append_nil]
    rw [← full] at split
    have arg := at_
    rw [split] at arg
    change ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info (first ++ taken) initial inputs a args at arg
    have edge : FormsProof.OnEdge R source f S first := ⟨taken, after_listed arg⟩
    have formed := edge.formed_prefix h.accepts h.reads
    have isVal : S.isVal (S.canon c.info.result) = true := by
      simp only [first, State.actsFormed, Act.formedIn, Bool.and_eq_true] at formed
      exact formed.1.1
    obtain ⟨_, _, wf, good, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
    obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf
      (call_transfer h.accepts h.reads at_.into at_.state).2.2
    exact operation_arm_bare (site := site) (target := target) (strand := strand) stays quiet
      (after_call origin at_.place) at_.place stood.valid good isVal (by unfold S; rw [canon, ty])
      (fun _ hv _ => by unfold S; rw [canon]; exact hv.2.1) patterns fits sel (by rw [add.binders, bare] <;> rfl)
  obtain ⟨t, rest, tag, fields, names, heap, parts, xs, kids, table, pattern, variants, index, read,
    value, xsEq, member, steps, each, declares⟩ := operation_payloads arms patterns fits sel atArm add bare
  subst r
  subst xs
  obtain ⟨within_, _⟩ := arm_payload_prefix (v := c.info.result) (pats := pats) (site := site)
    (pos := pos) (k := k) declares (xs := zs.map (armPart pos k t.text fields)) (fun y hy => by
      obtain ⟨_, _, _, _, read_⟩ := each y hy
      exact read_)
  obtain ⟨taken, late, split, _⟩ := split_call_leaves (e := ed) within_ ([scrutineeName pos] ++ saved)
  let o := scrutineeName pos
  let first : List (Act (R.setting source)) :=
    [.arm c.info.result pats k site] ++ [.declare o o c.info.result s!"{c.info.result} held"] ++
      (zs.map (armPart pos k t.text fields)).map PartTaken.act ++ zs.map (·.2.2)
  change localCall.after = first ++ [o].map Act.leave at steps
  rw [List.map_append, ← List.append_assoc, ← steps, ← suffix] at split
  have arg := at_
  rw [split] at arg
  change ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info (first ++ taken) initial inputs a args at arg
  refine ⟨first, [o], steps, fun x mem => ⟨pos, .inl (List.mem_singleton.1 mem)⟩, ?_⟩
  exact operation_arm_binds (tree := tree) (tail := taken) (site := site) (target := target) h known plain here others writes stays quiet
    kids table add.binders member fresh declares pattern variants index read typed held each arg origin stood

/-- At the first phase a match on an operation uses the ordinary
expression continuation, with no saved result or reference path. -/
theorem operation_match_row {pt : SourcePt} (caller : pt.caller = none) (named : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some stmt) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) stmt.stmt = none)
    (is : Matches stmt.stmt cond) (decl : declaredCall? prm sp src fn.name cond = some dc)
    (inside : dc.endsRow = false) (act : ActId) :
    ∃ rd fuel, symEdgesOf prm sp src fn pt = stmtEdges prm sp src fn pt stmt.stmt rd fuel ∧
      statementRead prm src fn pt = some (stmt.stmt, scopeAt fn pt.pos, fuel) ∧
      sourceRowOf prm src posInfo pt act =
        withExpr prm src act (scopeAt fn pt.pos) fuel cond
          (dispatched prm src act fn pt stmt.stmt [] (followingWith fn.body pt.pos) none) := by
  have notReturn : stmt.stmt.prod ≠ "return_stmt" := by
    rcases is with ⟨kind, _⟩ | ⟨kind, _⟩ <;> simp [kind]
  have listed : listStage? prm src pt.fn stmt.stmt pt.phase = none := by simp [listStage?, notReturn]
  obtain ⟨pi, same, read⟩ := statement_row_exact (sp := sp) caller named stands listed moved
  have edges := read.edges
  rw [same] at edges
  refine ⟨_, _, edges, ?_, ?_⟩
  · obtain ⟨p, info, at_, scope, fuels, _⟩ := position_info stands
    simp [statementRead_plain info (fun two => absurd (phase.symm.trans two) (by decide)), at_, scope, listed, moved, fuels]
  have name : fn.name = pt.fn := by simpa using List.find?_some named
  rw [name] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  have test : Matches pi.stmt cond := by rw [same]; exact is
  have scope : pi.scope = scopeAt fn pt.pos := read.scope
  rw [read.row]
  obtain ⟨n, p, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  rw [test.row (call_not_through decl) call object library, same, scope, read.fuels, read.next]

/-- The executed dispatch identifies both the selected arm and the
destination, even when several arms lead to the same successor. -/
theorem operation_match_target {pt : SourcePt} {act : ActId} {r : Owned}
    {reach : StrandReach} {u store : Store} {own events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (dispatched prm src act fn pt stmt [] (followingWith fn.body pt.pos) none (.owned r))
      u own = .ok store events ctl) :
    ∃ k q, selectArm prm src (armsOf stmt) r = .ok k ∧
      testTarget posInfo fn pt.pos pt.phase ((boundIn stmt k (pt.pos ++ [k])).map (·.2)) stmt k
        (testEdge fn.body pt.pos stmt (followingWith fn.body pt.pos) k) = some q ∧
      ctl = .goto { fn := pt.fn, pos := q.1.1, phase := q.1.2 } := by
  unfold dispatched at ran
  cases choice : selectArm prm src (armsOf stmt) r with
  | error why => simp [choice, execRow] at ran
  | ok k =>
    simp only [choice, List.append_nil] at ran
    cases target : testTarget posInfo fn pt.pos pt.phase ((boundIn stmt k (pt.pos ++ [k])).map (·.2)) stmt k
        (testEdge fn.body pt.pos stmt (followingWith fn.body pt.pos) k) with
    | none =>
      rw [target] at ran
      exact (own_execRow_finishes reach (Q := fun _ => False)
        (RowFinishes.of_writeAll (.outside whyNormalExit)) ran).elim
    | some q =>
      rw [target] at ran
      refine ⟨k, q, rfl, target, ?_⟩
      exact own_execRow_finishes reach (Q := fun c =>
        c = .goto { fn := pt.fn, pos := q.1.1, phase := q.1.2 })
        (RowFinishes.of_writeAll (.finish _ rfl)) ran

/-- A binder in the selected source arm cannot reuse the temporary
that holds the scrutinee, including when the operands were rewritten. -/
theorem operation_arm_fresh {bound : List (String × Owned)} {arm : Tree} {k : Nat}
    (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (stands : stmtAt fn.body pos = some stmt) (is : Matches stmt.stmt cond)
    (atArm : (armsOf stmt.stmt)[k]? = some arm) :
    ∀ x ∈ armBinders arm, binderName x.2 (pos ++ [k]) ≠ scrutineeName pos := by
  obtain ⟨loops, holds⟩ := is.kind
  intro x member eq
  have word : RootTypes.Word x.2 := by
    refine RootTypes.in_word reads hf stands (k := k) x.2 ?_
    have sameBinds : bindsIn stmt k = bindsIn stmt.stmt k := by
      unfold bindsIn armsOf
      simp only [is.self]
    rw [sameBinds, arm_binds is.self loops holds, atArm]
    exact List.mem_map.2 ⟨x, member, rfl⟩
  have name : x.2 = "%scrutinee" := RootTypes.binder_name eq
  exact word.2 (by rw [name]; decide)

/-- A match without a preceding part move continues by the selected
operation edge, including when the arm computes an initializer. -/
theorem match_returns {R : Reader} {source : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m later : Machine SourcePt} {prior past : List (Machine SourcePt)} {sid : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {initial : State (R.setting source)}
    {inputs : SValuation → Prop}
    (h : DescribePremises w permits source env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started source start received) env)
    (known : CodeKnown R source) (parts : ∀ p q, PartsFollow (R.symbolic source) (R.derives source) p q)
    (so : DescribedSoFar (R := R) source env start received later past)
    (reads : ReadsThere R source later past)
    (ready : Ready later sid g) (arrives : Reader.Arrives (later :: past) sid g)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source past sid g.readAct m prior f strand store events ctl)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (plain : m.Plain) (others : OthersKeep R source env m prior)
    (writes : WritesTake R source env start m prior)
    (phase : f.point.phase = 0) (moved : partMove? (scopeAt fn f.point.pos) stmt.stmt = none)
    (is : Matches stmt.stmt cond) (item : (rowExprs stmt.stmt).head? = some cond)
    (passed : propagated? stmt.stmt = none)
    {dc : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name cond = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R source m sid f dc.callee ts u own r)
    (typed : (R.setting source).typed r dc.decl.resultTy = true)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none) :
    OperationReturns R source later past sid g m prior f store events ctl := by
  obtain ⟨rd, depth, edges, statement, rowOf⟩ :=
    operation_match_row here.caller here.fn_ here.stands phase moved is decl inside f.readAct
  have startRow : Code.rowAt (R.code source) f.point f.act =
      sourceRowOf (R.params source) (R.source source) posInfo f.point f.readAct := by
    rw [here.own]
    exact (here.row row.row ordinary).resolve_right (by simp [phase])
  have actual := startRow.trans rowOf
  have ran := operation_continuation here.at_ row.row here.fn_ statement item actual op
  obtain ⟨k, q, sel, target, rfl⟩ := operation_match_target ran
  obtain ⟨listed, _, atPos⟩ := here.listed h.accepts h.reads
  rw [edges] at listed
  obtain ⟨kind, arms, fits⟩ := operation_arm_table h.reads h.laws here.mem atPos here.stands is decl
  obtain ⟨loops, holds⟩ := is.kind
  have ordinaryKind : stmt.stmt.prod ≠ "give_stmt" ∧ stmt.stmt.prod ≠ "return_stmt" := by
    rcases is with ⟨name, _⟩ | ⟨name, _⟩ <;> simp [name]
  have stays := Formed.own_stays here.stands (leavePhase k)
  have quiet := arm_quiet here.stands loops (choice_quiet here.stands loops ordinaryKind.1 k)
  rw [← phase] at quiet
  obtain ⟨info, pats, arm, steps, hold, drop, zs, ty, patterns, atArm, add,
    ed, mem, dst, call, exit, before, built⟩ :=
    selected_call_arm phase kind is.expr decl inside is.self loops holds listed (fits r typed) sel stays quiet target
  rw [← edges] at mem
  obtain ⟨hf, from_, live⟩ := Formed.edge_live h.accepts h.reads here.caller here.state here.fn_ mem exit
  have into := (Formed.call_route h.accepts h.reads hf live call).1
  rw [from_] at into
  have closed : (R.symbolic source).opens (PointReading.statement f.point) = [] := by
    rw [(SourcePt.reading_plain here.caller).2.1]
    apply Opening.opens_away h.reads hf here.named
    intro atomic _
    simp only [Formed.prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
    exact holds atomic
  have landed : Landed fn f.point ed := by
    rw [Landed, dst]
    exact ⟨rfl, rfl, target_lands here.stands phase target⟩
  have caller : ({ fn := f.point.fn, pos := q.1.1, phase := q.1.2 } : SourcePt).caller = f.point.caller :=
    here.caller.symm
  have frame := (ListCalls.goto_arrival h free so.execution ready arrives row caller).1
  have same : ed.dst = g.point := by rw [frame]; exact dst
  have empty := plain_slots h.reads hf here.fn_ here.stands
    (fun _ => ⟨ordinaryKind.2, passed, moved⟩) landed g.act
  have finalCaller := landed.2.1
  rw [same] at empty finalCaller
  have readAct : g.readAct = g.act := (SourcePt.reading_plain finalCaller).1 _
  have fresh := operation_arm_fresh h.reads hf here.stands is atArm
  refine ⟨rfl, _, _, _, _, into, ?_⟩
  intro state domain a args at_ versions slots given
  have stateIs := Option.some.inj (here.state.symm.trans at_.state)
  subst state
  have current := here_at_arguments h covered here at_ versions slots
  refine operation_goes_on h covered formed free known parts so reads ready arrives row
    (fun _ _ _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ _ _ _ _ _ eq => by cases eq)
    closed hf live from_ same call at_ versions given ?_
  refine arm_receives (ph := f.point.phase) (tree := stmt.stmt) h known plain free so.execution ready arrives row
    current others writes statement item actual
    op ?_ patterns ?_ sel atArm add fresh stays quiet live built call from_ rfl [] (fun _ h => nomatch h)
    (by rw [List.map_nil, List.append_nil]) call at_ (by rw [readAct]; exact empty)
  · change ArmsRead _ _ _ _ info.resultTy
    rw [ty]
    exact arms
  · change SelectsArm _ _ _ _ info.resultTy r
    rw [ty]
    exact fits r typed

end Kernel.DescribeProof.InPlaceCalls
