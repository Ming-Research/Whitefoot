import Whitefoot.DescribeProof.Forms.EdgeRoots
import Whitefoot.DescribeProof.Forms.Landing
import Whitefoot.DescribeProof.Forms.ObjectArgs
import Whitefoot.DescribeProof.Forms.ObjectEdge
import Whitefoot.DescribeProof.Forms.ObjectForms
import Whitefoot.DescribeProof.Forms.ObjectRows
import Whitefoot.DescribeProof.Forms.ReferencesHome

/-!
# A statement that makes an object took its edge (part L8, #2123)

The row of such a statement evaluates one atom and ends with the event that makes
the object or a further handle, and its one edge has the atom's acts, a value for
the handle and, in a `let` or a delivery, the declaration of the binding the handle
goes to (`Making`). The row's end gives the arrival after the atom's acts, whose
references are the last the trace put (`making_ran`). A handle that goes to a
binding is declared there (`bound_goes`); one that goes to the statement's hidden
slot is the content of the value its edge names (`kept_goes`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

/-! ## The edge -/

section Edge

variable {σ : StateSetting} {fn : SourceFn} {pt : SourcePt} {q : Arrival} {acts : List (Act σ)}

/-- The edge of a statement that makes an object, to the arrival `q`. -/
def handleEdge (pt : SourcePt) (q : Arrival) (acts : List (Act σ)) (owns : List (String × String))
    (object : Option (List (Act σ) × String)) : SymEdge σ :=
  { src := pt, k := 0, dst := { fn := pt.fn, pos := q.1.1, phase := q.1.2 }, passed := q.2, acts, owns, object }

/-- It is the only one, where it leaves no atomic statement and no scope. -/
theorem handle_edges (stays : throughCompletion fn.body pt.pos pt.phase q = q)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase q.1.1 q.1.2 [] = []) {owns : List (String × String)}
    {object : Option (List (Act σ) × String)} :
    (mkEdge fn pt [] 0 (some q) acts none owns).map ({ · with object }) = [handleEdge pt q acts owns object] := by
  obtain ⟨⟨pos, phase⟩, passed⟩ := q
  dsimp only at quiet
  unfold mkEdge handleEdge
  simp only [Option.map_some, stays, Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

end Edge

section Goes

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {t : Store} {events : List RowEvent}
  {c : Control SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {ak : List Tree} {op : ObjectOp} {tag x name : String} {acts : List (Act (R.setting src))}
  {ty : (R.setting src).Ty} {d : Place} {q : Arrival} {after : List (Act (R.setting src))}
  {owns : List (String × String)}

/-- A reference that a root of the state holds, in the whole of the root's own
binding, is the last one the trace put there, where the trace records each
reference the store holds. -/
theorem refs_last {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {act : ActId}
    (logged : ExitHistory.Logged a.store (m.afterRow s a.store events).trace)
    (whole : ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → ∀ held, a.store.get? p = some held →
      held.targets.isNone = false → p = .binding act r.1) :
    RefsLast st act (m.emit s (events.map RowEvent.toEvKind)).trace a := by
  intro r mem p at_ held there refers
  obtain rfl := whole r mem p at_ held there refers
  refine ⟨rfl, fun _ => ?_⟩
  have look : a.store.root? (.binding act r.1) = some held := by simpa [Store.get?, Place.binding] using there
  cases targets : held.targets with
  | none =>
    rw [targets] at refers
    cases refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := logged _ held ts look targets
    rw [afterRow_events] at last
    exact ⟨i, last⟩

variable (R src m prior s f st0 inputs strand fn s0 pi rd fuel written ak op tag x name acts ty d q after owns) in
/-- A statement whose row makes an object from the value of the atom `ak`, or a
further handle of the one it refers to, and puts the handle at `d`. Its edge goes
to `q` with the atom's acts, the handle as the value `name` and the acts `after`. -/
structure Making : Prop where
  source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act
  read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written
  steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.readAct fn pi =
    withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun h =>
      op.apply h d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
  inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn
  gives : atomActs rd tag fuel (.node "atom" ak) = some (acts, x)
  typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true
  edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn f.point pi.stmt rd fuel =
    [handleEdge f.point q (acts ++ [.own name ty] ++ after) owns (some (acts, x))]
  plain : Plain after

variable (making : Making R src f fn s0 pi rd fuel written ak op tag x name acts ty d q after owns)
include making

theorem Making.mem : handleEdge f.point q (acts ++ [.own name ty] ++ after) owns (some (acts, x)) ∈
    symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
  rw [making.read.edges, making.edges]
  exact List.mem_singleton.2 rfl

theorem Making.quiet : Plain (acts ++ [.own name ty] ++ after) :=
  plain_append (plain_append (atom_rootless making.gives).plain (plain_cons rfl plain_nil)) making.plain

variable {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
  (H : Here R src m prior s f strand fn s0 st0 inputs)
include h H

/-- The code has a transfer that begins with the edge's acts. -/
theorem Making.onEdge : OnEdge R src f st0 (acts ++ [.own name ty] ++ after) := by
  obtain ⟨acts', begins, transfer⟩ := (H.listed h.accepts h.reads).2.1 _ making.mem
  obtain ⟨more, eq⟩ := begins.1 _ [] (List.append_nil _).symm making.quiet
  obtain rfl : acts' = (acts ++ [.own name ty] ++ after) ++ more := eq
  exact ⟨more, transfer⟩

theorem Making.formed : (Act.own name ty).formedIn (st0.applyAll acts) = true := by
  obtain ⟨more, transfer⟩ := (making.onEdge h H).before
  have all := H.formed _ transfer
  rw [actsFormed_append, actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  have one := all.1.2
  simp only [State.actsFormed, Bool.and_true] at one
  exact one

/-- The row's end, before its event. -/
theorem making_ran (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a out, Along R src m prior s f st0 inputs acts a out ∧ a.store = t ∧
      ValidAs m s f.readAct events (st0.applyAll acts) a ∧
      RefsLast (st0.applyAll acts) f.readAct (m.emit s (events.map RowEvent.toEvKind)).trace a ∧
      (∀ r, a.place r = (R.reading src m prior s f).place r) ∧
      ((∃ walk v, c = .create .shared walk v d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }) ∨
        ∃ o, c = .share o d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }) := by
  have row := H.atRow h expressions writes making.read
  have begun := H.begun h.validity making.source making.read
  have edge := (making.onEdge h H).before.before
  have stood := begun.stood
  rw [making.steps] at stood
  have does := does_object row making.inside making.gives begun.along edge op d _ stood
  have ran' := ran
  rw [making.source, making.read.row, ← H.own, making.steps] at ran'
  obtain ⟨a, out, along, rfl, valid, control⟩ := does.ok ran'
  have rootless := atom_rootless making.gives
  have logged := row_logged h free reach H.ready H.at_ ran
  have before : st0.actsFormed acts = true := by
    obtain ⟨more, transfer⟩ := edge
    have all := H.formed _ transfer
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  refine ⟨a, out, along, rfl, valid,
    refs_last logged (references_home H others h.laws along (atom_eats making.gives) before),
    row.places along edge rootless, ?_⟩
  rcases control with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
  · have hfrom := step_from h free reach H.at_ step
    obtain ⟨run, _⟩ := ready_running reach H.ready H.at_
    obtain rfl := WaitingCreate.created_shared (R := w.realized src env entryStart received) hfrom.1 run ran
    exact .inl ⟨walk, v, rfl⟩
  · exact .inr ⟨o, rfl⟩

omit making in
/-- The edge of a row whose acts lead to the machine after the step was taken. -/
theorem taken_goes (making : Making R src f fn s0 pi rd fuel written ak op tag x name acts ty d q after owns)
    (writes : WritesTake R src env entryStart m prior) {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (each : Within after)
    (taken : ObjectTaken R src m prior s f st0 inputs m1 { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
      (acts ++ [.own name ty] ++ after) a out)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (quiet : ∀ entry args dest next rel, c ≠ .start entry args dest next rel)
    (slots : ∀ v, out v → slotsAgree (R.setting src) (st0.applyAll (acts ++ [.own name ty] ++ after)) v
      { a with store := m1.store } f.readAct
      (hiddenSlots (R.params src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
        { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct) = true)
    (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  have within : Within (acts ++ [.own name ty] ++ after) :=
    within_append (within_append (atom_rootless making.gives).within (within_one rfl)) each
  refine object_edge (e := handleEdge f.point q (acts ++ [.own name ty] ++ after) owns (some (acts, x))) taken
    (no_start H.at_ ran quiet _) H.fn_ making.mem rfl rfl
    (within.opens (roots := []) (List.append_nil _).symm) H.started
    (fun root mem => ?_) ?_ rfl (((SourcePt.reading_plain rfl).1 f.act).trans H.own.symm)
    (by simpa only [handleEdge] using slots) found on
  · exact nomatch making.quiet _ mem
  · refine along_follows h.laws writes H.ready H.wellFormed H.formed H.follows taken.along (making.onEdge h H)
      (fun act mem crossed => ?_) fun pre root post eq => nomatch making.quiet (.leave root) (by
        have eq : acts ++ [.own name ty] ++ after = pre ++ .leave root :: post := eq
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self)
    rw [within act mem] at crossed
    cases crossed

omit making in
/-- A statement that binds the handle took its edge. -/
theorem bound_goes {y root ver : String}
    (making : Making R src f fn s0 pi rd fuel written ak op tag x name acts ty (Place.binding f.readAct root) q
      [.declare y root name ver] owns)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (own : referentBinding root = none)
    (slots : hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct = [])
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨a, out, along, rfl, valid, refs, places, control⟩ :=
    making_ran making h H free reach others expressions writes ran step
  have rootless := atom_rootless making.gives
  have formed := making.formed h H
  have edge := making.onEdge h H
  rw [List.append_assoc] at edge
  have place : a.place root = some (Place.binding f.readAct root) := (places root).trans (reading_place own)
  have goes : ∀ a1 out1, ObjectTaken R src m prior s f st0 inputs m1
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
      (acts ++ ([.own name ty] ++ [.declare y root name ver])) a1 out1 →
      (∀ entry args dest next rel, c ≠ .start entry args dest next rel) →
      R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
    intro a1 out1 taken quiet
    rw [← List.append_assoc] at taken
    refine taken_goes h H making writes (within_one rfl) taken ran quiet (fun v _ => ?_) found on
    rw [slots]
    rfl
  rcases control with ⟨walk, v, rfl⟩ | ⟨o, rfl⟩
  · obtain ⟨a1, out1, taken⟩ := created_taken h free reach others writes h.validity H.ready H.at_ along edge rootless
      places formed making.typed valid refs place ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes a1 out1 taken fun _ _ _ _ _ is => nomatch is⟩
  · obtain ⟨a1, out1, taken⟩ := shared_taken h free reach writes h.validity H.ready H.at_ along edge places formed
      making.typed valid refs place ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes a1 out1 taken fun _ _ _ _ _ is => nomatch is⟩

omit making in
/-- A statement that keeps the handle in its hidden slot took its edge. -/
theorem kept_goes {pos : SPos}
    (making : Making R src f fn s0 pi rd fuel written ak op tag x name acts ty
      (Place.binding f.readAct (hiddenName "result" pos)) q [] owns)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (plain : m.Plain) (unnamed : SlotsApart st0)
    (slots : ∀ y ∈ hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct, y = (hiddenName "result" pos, name, none))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨a, out, along, rfl, valid, refs, places, control⟩ :=
    making_ran making h H free reach others expressions writes ran step
  have rootless := atom_rootless making.gives
  have formed := making.formed h H
  have home_ : OwnPlaces f.act (st0.applyAll acts) a := by
    rw [← H.own]
    obtain ⟨more, transfer⟩ := (making.onEdge h H).before.before
    have all := H.formed _ transfer
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact end_places H others h.laws (Opening.closed_rootless rootless) all.1 places
  have apart := slot_apart (s := s) h plain ran rootless unnamed home_ pos
  have goes : ∀ o out1, ObjectTaken R src m prior s f st0 inputs m1
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } (acts ++ [.own name ty]) a out1 →
      (∀ v, out1 v → contentIn (evalAll (R.setting src) v (st0.applyAll (acts ++ [.own name ty])))
        ((st0.applyAll (acts ++ [.own name ty])).canon name) = some (.owned (.handle o))) →
      m1.store.root? (.binding f.act (hiddenName "result" pos)) = some (.owned (.handle o)) →
      (∀ entry args dest next rel, c ≠ .start entry args dest next rel) →
      R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
    intro o out1 taken content there quiet
    refine taken_goes h H making writes within_nil (by rw [List.append_nil]; exact taken) ran quiet
      (fun v holds => ?_) found on
    rw [List.append_nil]
    unfold slotsAgree
    refine List.all_eq_true.2 fun y mem => ?_
    rw [slots y mem]
    have there : m1.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some (.owned (.handle o)) := by
      rw [H.own]
      simpa [Store.get?, Place.binding] using there
    dsimp only
    rw [there]
    dsimp only
    rw [content v holds]
    exact held_itself _
  have known : ∀ o v, FromKnown (st0.applyAll acts) (.own name ty) a a out name (.owned (.handle o)) v →
      contentIn (evalAll (R.setting src) v (st0.applyAll (acts ++ [.own name ty])))
        ((st0.applyAll (acts ++ [.own name ty])).canon name) = some (.owned (.handle o)) := fun o v from_ => by
    rw [State.applyAll_append]
    exact own_known formed from_
  have mine : Place.binding f.readAct (hiddenName "result" pos) = Place.binding f.act (hiddenName "result" pos) := by
    rw [H.own]
  rcases control with ⟨walk, v, rfl⟩ | ⟨o, rfl⟩
  · rw [mine] at ran
    obtain ⟨o, taken, there⟩ := created_kept h free reach others H.ready H.at_ along rootless places formed making.typed
      valid apart ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes o _ taken (known o) there fun _ _ _ _ _ is => nomatch is⟩
  · rw [mine] at ran
    obtain ⟨taken, there⟩ := shared_kept h free reach H.ready H.at_ along places formed making.typed valid apart ran
      step
    exact ⟨fun _ _ _ is => (nomatch is), goes o _ taken (known o) there fun _ _ _ _ _ is => nomatch is⟩

end Goes

/-! ## The slots at the next point -/

theorem result_name (pos : SPos) : s!"{pos}.0 {"result"}" = s!"{pos}.0 result" := by
  show _ ++ ".0 " ++ "result" = _ ++ ".0 result"
  rw [String.append_assoc]
  congr 1

/-- The first row after one that keeps a value in the statement's slot, and the row
that releases it, take that slot alone. -/
theorem slots_one {σ : StateSetting} {prm : RowParams} {src : Source} {code : SrcCode σ} {row : Row SourcePt}
    {name : String} {pos : SPos} {phase : Nat} {act : ActId} (at_ : phase = 1 ∨ phase = 15) :
    ∀ y ∈ hiddenSlots prm src code row { fn := name, pos, phase } act,
      y = (hiddenName "result" pos, s!"{pos}.0 {"result"}", none) := by
  rw [result_name]
  intro y mem
  have taken : ∀ p : Place, y ∈ (if p = Place.binding act (hiddenName "result" pos) then
      [(hiddenName "result" pos, s!"{pos}.0 result", (none : Option Nat))] else []) →
      y = (hiddenName "result" pos, s!"{pos}.0 result", none) := fun p mem => by
    split at mem
    · exact List.mem_singleton.1 mem
    · cases mem
  unfold hiddenSlots at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · split at mem
      · exact taken _ mem
      · exact taken _ mem
      · cases mem
    · rcases at_ with rfl | rfl <;> simp at mem
  · split at mem
    · split at mem
      · rcases at_ with rfl | rfl <;> simp at mem
      · cases mem
    · cases mem

/-- A row that takes no value a statement kept asks for none there, where the
statement does not return. -/
theorem slots_unread {σ : StateSetting} {prm : RowParams} {src : Source} {code : SrcCode σ} {row : Row SourcePt}
    (unread : Unread row) {fn : SourceFn} {s0 : Tree} {name : String} {pos : SPos} {act : ActId}
    (fn_ : src.fn? name = some fn) (stands : stmtAt fn.body pos = some s0) (ret : s0.stmt.prod ≠ "return_stmt") :
    hiddenSlots prm src code row { fn := name, pos, phase := 1 } act = [] := by
  have other : (s0.stmt.prod == "return_stmt") = false := beq_eq_false_iff_ne.2 ret
  unfold hiddenSlots
  cases row <;> first
    | exact unread.elim
    | simp [fn_, stands, other]

/-! ## The premises of a form -/

section Forms

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}

/-- A type each handle is of ranges over no integers and has no variants. -/
theorem handle_typed {σ : StateSetting} (laws : StateLaws σ) {ty : σ.Ty} (typed : ∀ o, σ.typed (.handle o) ty = true)
    (o : ObjId) : typedHeld σ (.owned (.handle o)) ty = true := by
  have plain : inTypeRange σ (.owned (.handle o)) ty = true := by
    unfold inTypeRange
    split
    · next lo hi range =>
      obtain ⟨_, _, _, is, _⟩ := laws.ranges _ _ _ _ (typed o) range
      cases is
    · next variants =>
      obtain ⟨_, _, _, is, _⟩ := laws.variants _ _ _ (typed o) variants
      cases is
    · rfl
  unfold typedHeld
  rw [plain, Bool.true_and]
  exact typed o

/-- No root leaves scope on the way from a statement's first row to its second. -/
theorem first_quiet {fn : SourceFn} {pos : SPos} : leavingRootsBy posInfo fn pos 0 pos 1 [] = [] := by
  unfold leavingRootsBy
  simp

/-- Nor on the way to its continuation. -/
theorem continuation_quiet {fn : SourceFn} {pos : SPos} (target : Arrival) :
    leavingRootsBy posInfo fn pos 0 (stmtContinuation posInfo fn pos target).1.1
      (stmtContinuation posInfo fn pos target).1.2 [] = [] := by
  unfold stmtContinuation
  split
  · next empty => exact List.isEmpty_iff.1 empty
  · exact first_quiet

/-- A form that makes an object has all its row and its edge ask for. -/
theorem making_of {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs) {pi : PosInfo} {fuel : Nat}
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id)
    {e : Tree} {op : ObjectOp} {as : List Tree} {target : Option Arrival} {name root : String}
    {after : List (Act (R.setting src))}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn f.point pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel e op target name root after)
    (mem : e ∈ rowExprs s0.stmt) (object : objectOf (R.params src) (R.source src) e = some (op, as))
    (named : s0.stmt.prod ≠ "") (free : s0.stmt.prod ∉ RootTypes.guardNames) (plain : Plain after)
    (goes : ∀ q, target = some q → throughCompletion fn.body f.point.pos f.point.phase q = q ∧
      leavingRootsBy posInfo fn f.point.pos f.point.phase q.1.1 q.1.2 [] = []) :
    ∃ ak acts x ty q, target = some q ∧
      Making R src f fn s0 pi (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id ak op
        s!"{f.point.pos}.{f.point.phase} {"argument"}" x name acts ty (Place.binding f.readAct root) q after
        [(name, root)] := by
  obtain ⟨some_, _, here⟩ := H.listed h.accepts h.reads
  rw [read.edges, makes.edges] at some_
  obtain ⟨a, acts, x, ty, q, rfl, gives, typed, there, edges⟩ := objectEdges_some object some_
  obtain ⟨inside, operands⟩ := object_argument h.reads H.mem here H.stands named free mem object
  obtain ⟨⟨ak, rfl⟩, argued⟩ := operands a List.mem_cons_self
  obtain ⟨stays, quiet⟩ := goes q there
  refine ⟨ak, acts, x, ty, q, there, source, read, ?_, argued, gives, handle_typed h.laws ?_, ?_, plain⟩
  · rw [makes.row _ _ q object there, read.scope, read.fuels]
  · exact (h.reads.types.objects fn H.mem _ inside op _ ty object typed).1
  · rw [makes.edges, edges]
    exact handle_edges stays quiet

/-- A statement's second row, where the statement moves no part. -/
theorem second_row (H : Here R src m prior s f strand fn s0 st0 inputs)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) (act : ActId)
    (jumps : ∀ pi, pi.stmt = s0.stmt → pi.next = followingWith fn.body f.point.pos →
      Unread (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
        { fn := f.point.fn, pos := f.point.pos, phase := 1 } act fn pi)) :
    Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } act) := by
  refine unread_coded rfl ?_
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info H.stands
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt 1 = none := by simp [listStage?]
  have row : sourceRowOf (R.params src) (R.source src) posInfo
      { fn := f.point.fn, pos := f.point.pos, phase := 1 } act =
      stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo { fn := f.point.fn, pos := f.point.pos, phase := 1 }
        act fn pi := by
    unfold sourceRowOf sourceRowWith
    simp only [H.fn_, info, stmt, scope, listed, moved]
  rw [row]
  exact jumps pi stmt next

/-- The continuation of a statement that binds the handle asks for no slot. -/
theorem continuation_slots (h : R.Reads src) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (ret : s0.stmt.prod ≠ "return_stmt") (passed : propagated? s0.stmt = none)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none) {t : Arrival} (came : SiteTargets.Came fn.body t.1)
    (unread : Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } f.act)) :
    hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src)
        { fn := f.point.fn
          pos := (stmtContinuation posInfo fn f.point.pos t).1.1
          phase := (stmtContinuation posInfo fn f.point.pos t).1.2 } f.act)
      { fn := f.point.fn
        pos := (stmtContinuation posInfo fn f.point.pos t).1.1
        phase := (stmtContinuation posInfo fn f.point.pos t).1.2 } f.readAct = [] := by
  rw [H.own]
  unfold stmtContinuation
  split
  · exact plain_slots h H.mem H.fn_ H.stands (fun _ => ⟨ret, passed, moved⟩)
      (e := handleEdge f.point t [] [] none) ⟨rfl, rfl, .inl came⟩ f.act
  · exact slots_unread unread H.fn_ H.stands ret

variable {w : Witness R} {permits : HostPermits} {m1 : Machine SourcePt} {st1 : Strand SourcePt} {g : Frame SourcePt}
  {t : Store} {events : List RowEvent} {c : Control SourcePt} {pi : PosInfo} {fuel : Nat} {e : Tree} {op : ObjectOp}
  {as : List Tree}

/-- A binding statement or a delivery that makes an object took its edge. -/
theorem binding_goes (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (first : f.point.phase = 0)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id)
    {at_ : SPos} {x name ver : String}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn f.point pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel e op
      ((followingWith fn.body at_).map (stmtContinuation posInfo fn f.point.pos)) name (binderName x at_)
      [.declare x (binderName x at_) name ver])
    (mem : e ∈ rowExprs s0.stmt) (object : objectOf (R.params src) (R.source src) e = some (op, as))
    (named : s0.stmt.prod ≠ "") (other : s0.stmt.prod ∉ RootTypes.guardNames) (ret : s0.stmt.prod ≠ "return_stmt")
    (passed : propagated? s0.stmt = none) (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = none)
    (unread : Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } f.act))
    (stays : ∀ q, followingWith fn.body at_ = some q →
      throughCompletion fn.body f.point.pos 0 (stmtContinuation posInfo fn f.point.pos q) =
        stmtContinuation posInfo fn f.point.pos q)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨ak, acts, v, ty, q, there, making⟩ := making_of h H source read makes mem object named other
    (plain_cons rfl plain_nil) fun q there => by
      obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 there
      rw [first]
      exact ⟨stays t on, continuation_quiet t⟩
  obtain ⟨t, on', rfl⟩ := Option.map_eq_some_iff.1 there
  exact bound_goes h H making free reach others expressions writes (binder_own _ _)
    (continuation_slots h.reads H ret passed moved (following_came on') unread) ran step found on

/-- A statement that keeps the handle for a later row of its own took its edge. -/
theorem keeping_goes (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (first : f.point.phase = 0)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel id) {phase : Nat}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn f.point pi
      (actReads (R.params src) (R.stateParams src) (R.source src) fn f.point) fuel e op
      (some ((f.point.pos, phase), [])) s!"{f.point.pos}.0 {"result"}" (hiddenName "result" f.point.pos) [])
    (mem : e ∈ rowExprs s0.stmt) (object : objectOf (R.params src) (R.source src) e = some (op, as))
    (named : s0.stmt.prod ≠ "") (other : s0.stmt.prod ∉ RootTypes.guardNames) (late : phase = 1 ∨ phase = 15)
    (quiet : leavingRootsBy posInfo fn f.point.pos 0 f.point.pos phase [] = []) (plain : m.Plain)
    (unnamed : SlotsApart st0) (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨ak, acts, v, ty, q, there, making⟩ := making_of h H source read makes mem object named other
    plain_nil fun q there => by
      obtain rfl := Option.some.inj there
      rw [first]
      exact ⟨Formed.stays_here H.stands, quiet⟩
  obtain rfl := Option.some.inj there
  exact kept_goes h H making free reach others expressions writes plain unnamed (slots_one late) ran step found on

end Forms

end FormsProof

end Kernel
