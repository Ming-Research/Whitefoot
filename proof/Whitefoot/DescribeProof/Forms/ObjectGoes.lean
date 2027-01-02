module

public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.Forms.ObjectArgs
public import Whitefoot.DescribeProof.Forms.ObjectEdge
public import Whitefoot.DescribeProof.Forms.ObjectForms
public import Whitefoot.DescribeProof.Forms.ObjectRows
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.Forms.SecondRow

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

@[expose] public section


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

/-- The edge of a statement without an object to make is the only one, where it
leaves no atomic statement and no scope. -/
theorem entering_edge {owns : List (String × String)} (stays : throughCompletion fn.body pt.pos pt.phase q = q)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase q.1.1 q.1.2 [] = []) :
    mkEdge fn pt [] 0 (some q) acts none owns = [handleEdge pt q acts owns none] := by
  obtain ⟨⟨pos, phase⟩, passed⟩ := q
  dsimp only at quiet
  unfold mkEdge handleEdge
  simp only [Option.map_some, stays, Option.toList_some, List.map_cons, List.map_nil, quiet, List.append_nil]

/-- With an object to make, it is the only one as well. -/
theorem handle_edges (stays : throughCompletion fn.body pt.pos pt.phase q = q)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase q.1.1 q.1.2 [] = []) {owns : List (String × String)}
    {object : Option (List (Act σ) × String)} :
    (mkEdge fn pt [] 0 (some q) acts none owns).map ({ · with object }) = [handleEdge pt q acts owns object] := by
  rw [entering_edge stays quiet]
  rfl

end Edge

section Goes

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f g : Frame SourcePt} {st0 : State (R.setting src)} {inputs : SValuation → Prop}
  {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {t : Store} {events : List RowEvent}
  {c : Control SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {ak : List Tree} {op : ObjectOp} {tag x name : String} {acts : List (Act (R.setting src))}
  {ty : (R.setting src).Ty} {d : Place} {q : Arrival} {after : List (Act (R.setting src))}
  {owns : List (String × String)} {gone : List String}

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

variable (R src m prior s f st0 inputs strand fn pi rd fuel written ak op tag x name acts ty d q after owns gone) in
/-- A statement whose row makes an object from the value of the atom `ak`, or a
further handle of the one it refers to, and puts the handle at `d`. Its edge goes
to `q` with the atom's acts, the handle as the value `name` and the acts `after`,
and then the bindings `gone` leave scope. -/
structure Making : Prop where
  ordinary : (R.code src).preparationNames f.point = none
  reads : (pi.stmt, rd, fuel, f.point.pos, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point
  steps : Code.rowAt (R.code src) f.point f.act =
    withAtom (R.params src) (R.source src) f.readAct rd.names fuel (.node "atom" ak) fun h =>
      op.apply h d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
  inside : (f.point.pos, written (atomExpr (.node "atom" ak))) ∈ typedExprs fn
  origin : RowOrigin R src f fn rd f.point.pos written (atomExpr (.node "atom" ak))
  gives : atomActs rd tag fuel (.node "atom" ak) = some (acts, x)
  typed : ∀ o, typedHeld (R.setting src) (.owned (.handle o)) ty = true
  edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
    [leaving f.point gone (handleEdge (opening f.point) q (acts ++ [.own name ty] ++ after) owns (some (acts, x)))]
  plain : Plain after
  spent : Spent R src f strand gone

variable (making : Making R src f strand fn pi rd fuel written ak op tag x name acts ty d q after owns gone)
include making

theorem Making.mem :
    leaving f.point gone (handleEdge (opening f.point) q (acts ++ [.own name ty] ++ after) owns (some (acts, x))) ∈
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
  rw [making.edges]
  exact List.mem_singleton.2 rfl

theorem Making.quiet : Plain (acts ++ [.own name ty] ++ after) :=
  plain_append (plain_append (atom_rootless making.gives).plain (plain_cons rfl plain_nil)) making.plain

variable {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
  (H : Here R src m prior s f strand fn s0 st0 inputs)
include h H

/-- The code has a transfer that begins with the edge's acts. -/
theorem Making.onEdge : OnEdge R src f st0 (acts ++ [.own name ty] ++ after) := by
  obtain ⟨acts', begins, _, transfer⟩ := (H.listed h.accepts h.reads).2.1 _ making.mem
  obtain ⟨more, eq⟩ := begins.1 _ (gone.map .leave) rfl making.quiet
  obtain rfl : acts' = (acts ++ [.own name ty] ++ after) ++ more := eq
  exact ⟨more, transfer⟩

theorem Making.whole : st0.actsFormed (acts ++ [.own name ty] ++ after) = true := by
  obtain ⟨more, transfer⟩ := making.onEdge h H
  have all := H.formed _ transfer
  rw [actsFormed_append, Bool.and_eq_true] at all
  exact all.1

theorem Making.formed : (Act.own name ty).formedIn (st0.applyAll acts) = true := by
  obtain ⟨more, transfer⟩ := (making.onEdge h H).before
  have all := H.formed _ transfer
  rw [actsFormed_append, actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at all
  have one := all.1.2
  simp only [State.actsFormed, Bool.and_true] at one
  exact one

/-- Evaluating the operand can reach a site even where there is no next step.
A successful evaluation finishes with the object's control. -/
theorem Making.evaluated (expressions : ExpressionsTake R src env entryStart m prior) :
    Does strand.reach (ObjectRow R src m prior s f st0 inputs acts d
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }) (R.SiteReached src)
      (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  have row := H.evaluates making.ordinary h.laws expressions making.reads
  have edge := (making.onEdge h H).before.before
  have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) h.validity
  rw [making.steps] at stood ⊢
  exact does_object row H.reach_plain making.inside making.origin making.gives H.along edge op d _ stood

/-- A creation or share returns no result from the activation and leaves no scope
at this step. When it goes on, its event gives the edge's handle. -/
theorem Making.sharing (expressions : ExpressionsTake R src env entryStart m prior)
    (goes : ∀ {t events c m1 st1 g},
      execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c →
      stepBy (R.started src entryStart received) env m s = some m1 → m1.strand? s = some st1 →
      st1.goesOn = some g →
      (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view []) :
    SharingRow R src env m prior s f strand := by
  have does := making.evaluated h H expressions
  refine ⟨fun t events c ran _ => ⟨?_, ?_⟩, does.2⟩
  · obtain ⟨_, _, _, _, _, control⟩ := does.ok ran
    rcases control with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ eq => nomatch eq
  · intro m1 st1 g step found on
    obtain ⟨off, taken⟩ := goes ran ((stepBy_started (R.started src entryStart received) env m s).trans step) found on
    cases c <;> first | exact taken | exact absurd rfl (off _ _ _)

/-- The row's end, before its event. -/
theorem making_ran (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    : ∃ a out, Along R src m prior s f st0 inputs acts a out ∧ a.store = t ∧
      ValidAs m s f.readAct events (st0.applyAll acts) a ∧
      RefsLast (st0.applyAll acts) f.readAct (m.emit s (events.map RowEvent.toEvKind)).trace a ∧
      (∀ r, a.place r = (R.reading src m prior s f).place r) ∧
      ((∃ kind walk v, c = .create kind walk v d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }) ∨
        ∃ o, c = .share o d { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }) := by
  have row := H.evaluates making.ordinary h.laws expressions making.reads
  have edge := (making.onEdge h H).before.before
  obtain ⟨a, out, along, rfl, valid, control⟩ := (making.evaluated h H expressions).ok ran
  have rootless := atom_rootless making.gives
  have logged := row_logged (h.runsAt free reach) H.ready H.at_ ran
  have before : st0.actsFormed acts = true := by
    obtain ⟨more, transfer⟩ := edge
    have all := H.formed _ transfer
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  refine ⟨a, out, along, rfl, valid,
    refs_last logged (references_home H others h.laws along (atom_operands making.gives) before),
    row.places along edge rootless, control⟩

omit making in
/-- The edge of a row whose acts lead to the machine after the step was taken. -/
theorem taken_goes
    (making : Making R src f strand fn pi rd fuel written ak op tag x name acts ty d q after owns gone)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (writes : WritesTake R src env entryStart m prior) {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (each : Within after) (closed : Opening.Closed after)
    (taken : ObjectTaken R src m prior s f st0 inputs m1 { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
      (acts ++ [.own name ty] ++ after) a out)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (ends : EndsQuiet m m1 s events) (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (refs : RefsLast (st0.applyAll (acts ++ [.own name ty] ++ after)) f.readAct m1.trace a)
    (quiet : ∀ entry args dest next rel, c ≠ .start entry args dest next rel)
    (slots : ∀ v, out v → slotsAgree (R.setting src) (st0.applyAll (acts ++ [.own name ty] ++ after)) v
      { a with store := m1.store } f.readAct
      (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
        { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct) = true)
    (found : m1.strand? s = some st1) (on : st1.goesOn = some g) :
    R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  let made := acts ++ [Act.own (σ := R.setting src) name ty] ++ after
  have within : Within made :=
    within_append (within_append (atom_rootless making.gives).within (within_one rfl)) each
  have shut : Opening.Closed made := Opening.closed_append
    (Opening.closed_append (Opening.closed_rootless (atom_rootless making.gives))
      (Opening.closed_cons rfl Opening.closed_nil)) closed
  refine object_edge (made := made) (gone := gone)
    (e := leaving f.point gone (handleEdge (opening f.point) q made owns (some (acts, x))))
    rfl taken (fun _ => refs) (spent_left h H making.spent free reach ran ends (making.whole h H) places) h.validity
    (no_start H.at_ ran quiet _) H.fn_ making.mem rfl rfl (within.opens (roots := gone) rfl) H.started
    (fun root mem => ?_) ?_ rfl (((SourcePt.reading_plain rfl).1 f.act).trans H.own.symm) (fun v h _ => slots v h) found on
  · exact nomatch making.quiet _ mem
  · refine along_follows h.laws writes H.ready H.wellFormed H.formed H.follows taken.along (making.onEdge h H)
      (fun act mem => closed_no_effect (shut act mem))
      (fun act mem crossed => ?_) fun pre root post eq => nomatch making.quiet (.leave root) (by
        have eq : acts ++ [.own name ty] ++ after = pre ++ .leave root :: post := eq
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self)
    rw [within act mem] at crossed
    cases crossed

omit making in
/-- A statement that binds the handle took its edge. -/
theorem bound_goes {y root ver : String}
    (making : Making R src f strand fn pi rd fuel written ak op tag x name acts ty (Place.binding f.readAct root) q
      [.declare y root name ver] owns gone)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (own : referentBinding root = none)
    (slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct = [])
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨a, out, along, rfl, valid, refs, places, control⟩ :=
    making_ran making h H free reach others expressions ran
  have rootless := atom_rootless making.gives
  have formed := making.formed h H
  have edge := making.onEdge h H
  rw [List.append_assoc] at edge
  have place : a.place root = some (Place.binding f.readAct root) := (places root).trans (reading_place own)
  have goes : ∀ a1 out1, ObjectTaken R src m prior s f st0 inputs m1
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 }
      (acts ++ ([.own name ty] ++ [.declare y root name ver])) a1 out1 → a1.place = a.place →
      (∃ o, a.store.put (Place.binding f.readAct root) (some (.owned (.handle o))) = some a1.store) →
      EndsQuiet m m1 s events → (∀ entry args dest next rel, c ≠ .start entry args dest next rel) →
      R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
    intro a1 out1 taken same put ends quiet
    obtain ⟨o, put⟩ := put
    have last : RefsLast (st0.applyAll (acts ++ ([.own name ty] ++ [.declare y root name ver]))) f.readAct m1.trace
        a1 := by
      refine ends.last (refs.put same put (fun r mem => ?_) place)
      rw [State.applyAll_append] at mem
      exact declared_roots r mem
    rw [← List.append_assoc] at taken last
    refine taken_goes h H making free reach writes (within_one rfl)
      (Opening.closed_cons (by simp [Opening.opening, own]) Opening.closed_nil) taken ran ends
      (fun r => by rw [same]; exact places r) last quiet (fun v _ => ?_) found on
    rw [slots]
    rfl
  rcases control with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
  · obtain ⟨a1, out1, taken, same, put, ends⟩ := created_taken h free reach within others writes h.validity H.ready H.at_ along
      edge rootless places formed making.typed valid refs own place ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes a1 out1 taken same put ends fun _ _ _ _ _ is => nomatch is⟩
  · obtain ⟨a1, out1, taken, same, put, ends⟩ := shared_taken h free reach writes h.validity H.ready H.at_ along edge
      places formed making.typed valid refs own place ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes a1 out1 taken same put ends fun _ _ _ _ _ is => nomatch is⟩

omit making in
/-- A statement that keeps the handle in its hidden slot took its edge. -/
theorem kept_goes {slot : String}
    (making : Making R src f strand fn pi rd fuel written ak op tag x name acts ty
      (Place.binding f.readAct slot) q [] owns gone)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior)
    (plain : m.Plain) (reserved : ¬ OpenName slot) (unnamed : ∀ r ∈ st0.roots, r.1 ≠ slot)
    (slots : ∀ y ∈ hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.act)
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } f.readAct, y = (slot, name, none))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (step : stepBy (R.started src entryStart received) env m s = some m1) (found : m1.strand? s = some st1)
    (on : st1.goesOn = some g) :
    (∀ names rel n, c ≠ .scopeExit names rel n) ∧ R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
  obtain ⟨a, out, along, rfl, valid, refs, places, control⟩ :=
    making_ran making h H free reach others expressions ran
  have rootless := atom_rootless making.gives
  have formed := making.formed h H
  have home_ : OwnPlaces f.act (st0.applyAll acts) a := by
    rw [← H.own]
    obtain ⟨more, transfer⟩ := (making.onEdge h H).before.before
    have all := H.formed _ transfer
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact end_places H others (closed_roots h.laws (Opening.closed_rootless rootless) H.wellFormed all.1) places
  have apart := slot_apart (s := s) h plain ran rootless reserved unnamed home_
  have goes : ∀ o out1, ObjectTaken R src m prior s f st0 inputs m1
      { fn := f.point.fn, pos := q.1.1, phase := q.1.2 } (acts ++ [.own name ty]) a out1 →
      (∀ v, out1 v → contentIn (evalAll (R.setting src) v (st0.applyAll (acts ++ [.own name ty])))
        ((st0.applyAll (acts ++ [.own name ty])).canon name) = some (.owned (.handle o))) →
      m1.store.root? (.binding f.act slot) = some (.owned (.handle o)) →
      EndsQuiet m m1 s events → (∀ entry args dest next rel, c ≠ .start entry args dest next rel) →
      R.EdgeTaken src m prior s f g m1 st1 m1.view [] := by
    intro o out1 taken content there ends quiet
    have last : RefsLast (st0.applyAll (acts ++ [.own name ty])) f.readAct m1.trace a :=
      ends.last fun r mem => refs r (by rw [slot_roots] at mem; exact mem)
    refine taken_goes h H making free reach writes within_nil Opening.closed_nil
      (by rw [List.append_nil]; exact taken) ran ends places
      (by rw [List.append_nil]; exact last) quiet (fun v holds => ?_) found on
    rw [List.append_nil]
    unfold slotsAgree
    refine List.all_eq_true.2 fun y mem => ?_
    rw [slots y mem]
    have there : m1.store.get? (Place.binding f.readAct slot) = some (.owned (.handle o)) := by
      rw [H.own]
      simpa [Store.get?, Place.binding] using there
    dsimp only
    rw [there]
    dsimp only
    rw [slotContent, content v holds]
    exact held_itself _
  have known : ∀ o v, FromKnown (st0.applyAll acts) (.own name ty) a a out name (.owned (.handle o)) v →
      contentIn (evalAll (R.setting src) v (st0.applyAll (acts ++ [.own name ty])))
        ((st0.applyAll (acts ++ [.own name ty])).canon name) = some (.owned (.handle o)) := fun o v from_ => by
    rw [State.applyAll_append]
    exact own_known formed from_
  have mine : Place.binding f.readAct slot = Place.binding f.act slot := by
    rw [H.own]
  rcases control with ⟨kind, walk, v, rfl⟩ | ⟨o, rfl⟩
  · rw [mine] at ran
    obtain ⟨o, taken, there, ends⟩ := created_kept h free reach within others H.ready H.at_ along rootless places formed
      making.typed valid apart ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes o _ taken (known o) there ends fun _ _ _ _ _ is => nomatch is⟩
  · rw [mine] at ran
    obtain ⟨taken, there, ends⟩ := shared_kept h free reach H.ready H.at_ along places formed making.typed valid
      apart ran step
    exact ⟨fun _ _ _ is => (nomatch is), goes o _ taken (known o) there ends fun _ _ _ _ _ is => nomatch is⟩

end Goes

/-! ## The slots at the next point -/

theorem result_name (pos : SPos) : s!"{pos}.0 {"result"}" = s!"{pos}.0 result" := by
  show _ ++ ".0 " ++ "result" = _ ++ ".0 result"
  rw [String.append_assoc]
  congr 1

/-- The first row after one that keeps a value in the statement's slot, and the row
that releases it, take that slot alone. -/
theorem slots_one {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {code : SrcCode σ} {row : Row SourcePt}
    {name : String} {pos : SPos} {phase : Nat} {act : ActId} (at_ : phase = 1 ∨ phase = 15) :
    ∀ y ∈ hiddenSlots prm sp src code row { fn := name, pos, phase } act,
      y = (hiddenName "result" pos, s!"{pos}.0 {"result"}", none) := by
  rw [result_name]
  intro y mem
  have taken : ∀ p : Place, y ∈ (if p = Place.binding act (hiddenName "result" pos) then
      [(hiddenName "result" pos, s!"{pos}.0 result", (none : Option (Nat × Nat)))] else []) →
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
theorem slots_unread {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {code : SrcCode σ} {row : Row SourcePt}
    (unread : Unread row) {fn : SourceFn} {s0 : Tree} {name : String} {pos : SPos} {act : ActId}
    (fn_ : src.fn? name = some fn) (stands : stmtAt fn.body pos = some s0) (ret : s0.stmt.prod ≠ "return_stmt") :
    hiddenSlots prm sp src code row { fn := name, pos, phase := 1 } act = [] := by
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

/-- The statement after another is not at the row that waits for its join. -/
theorem following_unjoined {body : List Tree} {pos : SPos} {q : Arrival} (on : followingWith body pos = some q) :
    q.1.2 ≠ 16 := by
  have low := (RootTypes.resume_between _ _ _ _ _ _ on).1.1
  omega

/-- Nor is the continuation of a statement that goes on to such a point. -/
theorem continuation_unjoined {fn : SourceFn} {pos : SPos} {target : Arrival} (off : target.1.2 ≠ 16) :
    (stmtContinuation posInfo fn pos target).1.2 ≠ 16 := by
  unfold stmtContinuation
  split
  · exact off
  · exact (by decide : (1 : Nat) ≠ 16)

/-- The point a statement is read at, written out. -/
theorem opening_at (H : Here R src m prior s f strand fn s0 st0 inputs) :
    opening f.point = { fn := f.point.fn, pos := f.point.pos, phase := 0 } := by
  have caller := H.caller
  unfold opening
  generalize f.point = pt at caller ⊢
  cases pt with
  | mk name pos phase from_ =>
    obtain rfl : from_ = none := caller
    rfl

variable {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {gone : List String}

/-- A form that makes an object has all its row and its edge ask for. -/
theorem making_of {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {e e' : Tree} {op : ObjectOp} {as : List Tree} {target : Option Arrival} {name root : String}
    {after : List (Act (R.setting src))}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn (opening f.point) pi rd fuel e' op target name
      root after)
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt)
    (object : objectOf (R.params src) (R.source src) e' = some (op, as)) (plain : Plain after)
    (goes : ∀ q, target = some q → throughCompletion fn.body f.point.pos 0 q = q ∧
      leavingRootsBy posInfo fn f.point.pos 0 q.1.1 q.1.2 [] = [] ∧ q.1.2 ≠ 16) :
    ∃ ak acts x ty q, target = some q ∧
      Making R src f strand fn pi rd fuel written ak op s!"{f.point.pos}.{0} {"argument"}" x name acts ty
        (Place.binding f.readAct root) q after [(name, root)] gone := by
  have some_ := open_.some_ (H.listed h.accepts h.reads).1
  rw [makes.edges] at some_
  obtain ⟨a, acts, x, ty, q, rfl, gives, typed, there, edges⟩ := objectEdges_some object some_
  obtain ⟨⟨ak, rfl⟩, argued, origin, handles, held⟩ := (object_restated h H open_ kids mem object).2 a rfl
  obtain ⟨stays, quiet, off⟩ := goes q there
  have steps := makes.row f.readAct _ q object there
  rw [open_.scope, open_.fuels] at steps
  refine ⟨ak, acts, x, ty, q, there, ordinary, open_.reads, ?_, argued, origin, gives, handle_typed h.laws (handles ty typed), ?_,
    plain, fun y mem => ?_, fun y mem => ?_⟩
  · rw [source, open_.row, ← H.own]
    exact steps
  · refine open_.edges _ (makes.edges.trans (edges.trans (handle_edges (pt := opening f.point) stays quiet)))
      fun e mem => ?_
    rw [List.mem_singleton.1 mem]
    exact ⟨rfl, fun _ => off⟩
  · obtain ⟨z, rfl, _⟩ := held y mem
    exact binder_own _ _
  · obtain ⟨z, _, found, moves⟩ := held y mem
    rw [source, open_.row, ← H.own, steps, moves]
    refine spends_move H.reach_plain found fun v => ?_
    cases op with
    | create _ _ =>
      cases v with
      | owned _ => exact quiet_finish _
      | ref _ _ => exact quiet_outside _
      | range _ _ _ => exact quiet_outside _
    | share =>
      cases v with
      | owned _ => exact quiet_outside _
      | range _ _ _ => exact quiet_outside _
      | ref q _ =>
        show Quiet strand.reach (Row.read q _)
        refine quiet_operands.read (l := fun _ => .outside "") q fun v => ?_
        split
        · exact quiet_finish _
        · exact quiet_outside _

/-- The row after a statement's own, of the statement that own row executes. -/
theorem second_row (H : Here R src m prior s f strand fn s0 st0 inputs)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    (other : s0.stmt.prod ≠ "return_stmt") (act : ActId)
    (jumps : ∀ pi', pi'.stmt = pi.stmt → Unread (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
      { fn := f.point.fn, pos := f.point.pos, phase := 1 } act fn pi')) :
    Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } act) := by
  refine unread_coded rfl (by simp [runLeavePhase, loopLaunchPhase]) ?_
  obtain ⟨pi0, info, stmt, scope, fuels, next⟩ := position_info H.stands
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt 1 = none := by simp [listStage?]
  have ordinary : statementMove? (R.params src) (R.source src) f.point.fn (scopeAt fn f.point.pos) s0.stmt =
      partMove? (scopeAt fn f.point.pos) s0.stmt := by simp [statementMove?, stagedList?, other]
  rcases open_.either with ⟨_, _, _, same, moved⟩ | ⟨mv, _, moved, _, _, same, _⟩
  · have row : sourceRowOf (R.params src) (R.source src) posInfo
        { fn := f.point.fn, pos := f.point.pos, phase := 1 } act =
        stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
          { fn := f.point.fn, pos := f.point.pos, phase := 1 } act fn pi0 := by
      unfold sourceRowOf sourceRowWith
      simp only [H.fn_, info, stmt, scope, listed, ordinary, moved]
    rw [row]
    exact jumps pi0 (stmt.trans same.symm)
  · have row : sourceRowOf (R.params src) (R.source src) posInfo
        { fn := f.point.fn, pos := f.point.pos, phase := 1 } act =
        stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
          { fn := f.point.fn, pos := f.point.pos, phase := 1 } act fn
          { pi0 with stmt := mv.stmt, scope := mv.names f.point.pos ++ scopeAt fn f.point.pos } := by
      unfold sourceRowOf sourceRowWith
      simp only [H.fn_, info, stmt, scope, listed, ordinary, moved]
      rw [ite_eq_right (show 1 ≠ 0 by decide), ite_eq_right (show 1 ≠ afterPartMove by decide)]
    rw [row]
    exact jumps _ same.symm

/-- The continuation of a statement that binds the handle asks for no slot. -/
theorem continuation_slots (h : R.Reads src) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (ret : s0.stmt.prod ≠ "return_stmt")
    (first : f.point.phase = 0 → propagated? s0.stmt = none ∧ partMove? (scopeAt fn f.point.pos) s0.stmt = none)
    {t : Arrival} (came : SiteTargets.Came fn.body t.1)
    (unread : Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } f.act)) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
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
  · exact plain_slots h H.mem H.fn_ H.stands (fun zero => ⟨ret, first zero⟩)
      (e := handleEdge f.point t [] [] none) ⟨rfl, rfl, .inl came⟩ f.act
  · exact slots_unread unread H.fn_ H.stands ret

variable {w : Witness R} {permits : HostPermits} {e e' : Tree} {op : ObjectOp} {as : List Tree}

/-- A binding statement or a delivery that makes an object took its edge. -/
theorem binding_goes (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {at_ : SPos} {x name ver : String}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn (opening f.point) pi rd fuel e' op
      ((followingWith fn.body at_).map (stmtContinuation posInfo fn f.point.pos)) name (binderName x at_)
      [.declare x (binderName x at_) name ver])
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt)
    (object : objectOf (R.params src) (R.source src) e' = some (op, as)) (ret : pi.stmt.prod ≠ "return_stmt")
    (passed : propagated? pi.stmt = none)
    (unread : Unread (Code.rowAt (R.code src) { fn := f.point.fn, pos := f.point.pos, phase := 1 } f.act))
    (stays : ∀ q, followingWith fn.body at_ = some q →
      throughCompletion fn.body f.point.pos 0 (stmtContinuation posInfo fn f.point.pos q) =
        stmtContinuation posInfo fn f.point.pos q)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) :
    SharingRow R src env m prior s f strand := by
  obtain ⟨ak, acts, v, ty, q, there, making⟩ := making_of h H ordinary source open_ makes kids mem object
    (plain_cons rfl plain_nil) fun q there => by
      obtain ⟨t, on, rfl⟩ := Option.map_eq_some_iff.1 there
      exact ⟨stays t on, continuation_quiet t, continuation_unjoined (following_unjoined on)⟩
  obtain ⟨t, on', rfl⟩ := Option.map_eq_some_iff.1 there
  refine making.sharing h H expressions ?_
  intro t events c m1 st1 g ran step found on
  refine bound_goes h H making free reach within others expressions writes (binder_own _ _)
    (continuation_slots h.reads H (by rw [← open_.kind]; exact ret) (fun zero => ?_) (following_came on') unread)
    ran step found on
  obtain ⟨stmt, moved⟩ := open_.first zero
  exact ⟨by rw [← stmt]; exact passed, moved⟩

/-- A statement that keeps the handle for a later row of its own took its edge. -/
theorem keeping_goes (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs)
    (ordinary : (R.code src).preparationNames f.point = none)
    (source : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {phase : Nat}
    (makes : Makes (R.params src) (R.stateParams src) (R.source src) fn (opening f.point) pi rd fuel e' op
      (some ((f.point.pos, phase), [])) s!"{f.point.pos}.0 {"result"}" (hiddenName "result" f.point.pos) [])
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt)
    (object : objectOf (R.params src) (R.source src) e' = some (op, as)) (late : phase = 1 ∨ phase = 15)
    (quiet : leavingRootsBy posInfo fn f.point.pos 0 f.point.pos phase [] = []) (plain : m.Plain)
    (unnamed : SlotsApart st0) (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (within : ∀ n ∈ m :: prior, Arrivals.HoldsWithin n.store)
    (others : OthersKeep R src env m prior) (expressions : ExpressionsTake R src env entryStart m prior)
    (writes : WritesTake R src env entryStart m prior) :
    SharingRow R src env m prior s f strand := by
  obtain ⟨ak, acts, v, ty, q, there, making⟩ := making_of h H ordinary source open_ makes kids mem object plain_nil
    fun q there => by
      obtain rfl := Option.some.inj there
      exact ⟨Formed.stays_here H.stands, quiet, show phase ≠ 16 by omega⟩
  obtain rfl := Option.some.inj there
  refine making.sharing h H expressions ?_
  intro t events c m1 st1 g ran step found on
  exact kept_goes h H making free reach within others expressions writes plain (slot_reserved _)
    (fun r mem => (unnamed r mem).2 _) (slots_one late) ran step found on

end Forms

end FormsProof

end Kernel
