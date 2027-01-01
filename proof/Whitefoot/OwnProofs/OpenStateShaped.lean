module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.ExitHolding
public import Whitefoot.OwnProofs.ExitSeparate
public import Whitefoot.OwnProofs.OpenStateRootTyped
public import Whitefoot.OwnProofs.RowShape
public import Whitefoot.OwnProofs.StateRuns
public import Whitefoot.OwnProofs.Suspended

/-!
# The state of an open statement on entry to a row

An object a strand holds has a state of the type its open statement's binding
declares, every part filled but the places the frames called from inside the
statement write on their return (`OpenFit`). It holds of every machine of an
agreed run (`SeqRun.AgreedRun`), since every step keeps it (`steps_fit`; the
steps of a host call are `HostSteps`'s):

* a guard takes effect on a state of that type (`ContentsFit.guardFit`);
* the row of the frame the statement is open in leaves such a state, but at the
  place its call returns to (`openStateFit`);
* the row of a frame called from inside the statement keeps the shape of a
  place that is in no root of its own activation (`RowEdits.kept_fit`), with
  the agreement of the frames that wait below it (`suspendedFramesAgree`);
* a return fills the place its frame was called for (`CallFill.fill`);
* no other step writes the state of an object a strand holds.

The same induction keeps that a strand is read-only only inside a statement on
a read-only handle (`HeaderFit`), where the header a guard takes effect with is
its statement's (`HeadersReadOnly`): the guard sets both, the end of
the statement clears the flag, and no other step changes the flag or opens a
statement.

On entry to a row of the frame the statement is open in no frame is above it,
so no place is left out: `openStateShapedOnEntry`. With it the first boundary
of every row is shaped (`rowShapeStart`).
-/

@[expose] public section


namespace Kernel
namespace OpenStates

open ExitFacts BinderSet Pr Strands ControlSame Hold
open SeqRun (OpenIn StackStatesFit HeaderFit OpenFit)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The shape of the states a stack holds -/

/-- Another frame for the head, inside a statement only where the head was. -/
theorem headerFit_head {f f' : Frame P} {callers : List (Frame P)} {ro : Bool}
    (back : ∀ b x, OpenIn R f' b x → OpenIn R f b x) (h : HeaderFit R (f :: callers) ro) :
    HeaderFit R (f' :: callers) ro := by
  intro headers set g mem b x opened
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h headers set f List.mem_cons_self b x (back b x opened)
  · exact h headers set g (List.mem_cons_of_mem _ mem) b x opened

/-- A new frame that is inside no statement. -/
theorem headerFit_push {c : Frame P} {frames : List (Frame P)} {ro : Bool}
    (closed : ∀ b x, ¬ OpenIn R c b x) (h : HeaderFit R frames ro) : HeaderFit R (c :: frames) ro := by
  intro headers set g mem b x opened
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (closed b x opened).elim
  · exact h headers set g mem b x opened

theorem headerFit_nil {ro : Bool} : HeaderFit R [] ro := fun _ _ _ mem => by cases mem

omit [DecidableEq Ty] in
theorem fit_same {tc : TypeCells Ty} {s s' : Store} {t : Ty} {r : Root} {L : List Place}
    (same : RootKept.Same r s s') (h : holdsFitExcept tc s t ⟨r, []⟩ L = true) :
    holdsFitExcept tc s' t ⟨r, []⟩ L = true := by
  have read : s'.get? ⟨r, []⟩ = s.get? ⟨r, []⟩ := StateProof.get?_of_same_root _ same
  unfold holdsFitExcept at h ⊢
  rw [read]
  exact h

/-- A root of a declared type is a place of that type. -/
theorem typed_root {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {r : Root}
    (type : rt r = some t) : typedAt tc s rt t ⟨r, []⟩ = true := by
  cases r <;> simp [typedAt, typeUnder, Place.covers, type]

omit [DecidableEq Ty] in
/-- Places at other roots leave nothing of a root's value out. -/
theorem fit_drop {tc : TypeCells Ty} {s : Store} {t : Ty} {r : Root} {E L : List Place}
    (off : ∀ q ∈ E, q.root ≠ r) (h : holdsFitExcept tc s t ⟨r, []⟩ (E ++ L) = true) :
    holdsFitExcept tc s t ⟨r, []⟩ L = true := by
  have away : exemptUnder ⟨r, []⟩ E = [] := RowShape.exempt_none off
  have eq : exemptUnder ⟨r, []⟩ (E ++ L) = exemptUnder ⟨r, []⟩ L := by
    have split : exemptUnder ⟨r, []⟩ (E ++ L) =
        exemptUnder ⟨r, []⟩ E ++ exemptUnder ⟨r, []⟩ L := List.filterMap_append
    rw [split, away, List.nil_append]
  unfold holdsFitExcept at h ⊢
  rw [eq] at h
  exact h

variable {types : ObjId → Ty → Prop}

omit [Code C P] [DecidableEq Ty] in
theorem statesFit_none {s : Store} {frames : List (Frame P)} {holes : List Place} :
    StackStatesFit R types s frames [] holes := fun _ _ _ _ _ _ ho => by cases ho

omit [Code C P] [DecidableEq Ty] in
theorem statesFit_same {s s' : Store} {frames : List (Frame P)} {objects : List ObjId} {holes : List Place}
    (same : ∀ o ∈ objects, RootKept.Same (.state o) s s') (h : StackStatesFit R types s frames objects holes) :
    StackStatesFit R types s' frames objects holes := fun younger g older eq opened o ho => by
  obtain ⟨t, typed, fit⟩ := h younger g older eq opened o ho
  exact ⟨t, typed, fit_same (same o ho) fit⟩

omit [Code C P] [DecidableEq Ty] in
theorem statesFit_drop {s : Store} {frames : List (Frame P)} {objects : List ObjId} {holes : List Place}
    (off : ∀ q ∈ holes, ∀ o, q.root ≠ .state o) (h : StackStatesFit R types s frames objects holes) :
    StackStatesFit R types s frames objects [] := fun younger g older eq opened o ho => by
  obtain ⟨t, typed, fit⟩ := h younger g older eq opened o ho
  exact ⟨t, typed, fit_drop (fun q hq => off q hq o) fit⟩

omit [Code C P] [DecidableEq Ty] in
/-- Another frame for the head, of the same saved places and inside a
statement only where the head was. -/
theorem statesFit_head {s : Store} {f f' : Frame P} {callers : List (Frame P)} {objects : List ObjId}
    {holes : List Place} (dests : f'.dests = f.dests) (back : ∀ b x, OpenIn R f' b x → OpenIn R f b x)
    (h : StackStatesFit R types s (f :: callers) objects holes) :
    StackStatesFit R types s (f' :: callers) objects holes := by
  intro younger g older eq opened o ho
  cases younger with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain ⟨b, x, opened⟩ := opened
    exact h [] f _ rfl ⟨b, x, back b x opened⟩ o ho
  | cons y younger =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have fit := h (f :: younger) g older rfl opened o ho
    simpa only [List.flatMap_cons, dests] using fit

omit [Code C P] [DecidableEq Ty] in
/-- A new frame at the first node of its function is inside no statement: the
places its call left out are now the ones it writes on its return. -/
theorem statesFit_push {s : Store} {c : Frame P} {frames : List (Frame P)} {objects : List ObjId}
    (closed : ∀ b x, ¬ OpenIn R c b x) (h : StackStatesFit R types s frames objects c.dests) :
    StackStatesFit R types s (c :: frames) objects [] := by
  intro younger g older eq opened o ho
  cases younger with
  | nil =>
    obtain ⟨rfl, _⟩ := List.cons.inj eq
    obtain ⟨b, x, opened⟩ := opened
    exact (closed b x opened).elim
  | cons y younger =>
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    have fit := h younger g older tail opened o ho
    simpa only [List.flatMap_cons, List.nil_append] using fit

omit [Code C P] [DecidableEq Ty] in
theorem openIn_back {f f' : Frame P} {fn j k : Nat} {b : Body Ty}
    (h1 : R.nodeOf f.point = some (fn, j)) (h1' : R.nodeOf f'.point = some (fn, k))
    (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id) (b' : Body Ty)
    (x : String) (h : OpenIn R f' b' x) : OpenIn R f b' x := by
  obtain ⟨fn', j', point, body, atomic, label⟩ := h
  rw [h1'] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [hb] at body
  obtain rfl := Option.some.inj body
  exact ⟨fn, j, h1, hb, atomic, (hlab atomic).symm.trans label⟩

omit [Code C P] [DecidableEq Ty] in
theorem not_openIn_zero {c : Frame P} {fn : Nat} {b : Body Ty} (hc : R.nodeOf c.point = some (fn, 0))
    (hb : R.prog[fn]? = some b) (b' : Body Ty) (x : String) : ¬ OpenIn R c b' x :=
  fun ⟨fn', j', point, body, atomic, label⟩ =>
    not_open_zero hc hb (x := x) ⟨fn', j', b', point, body, atomic, x, label, b'.target_binder x⟩

omit [Code C P] [DecidableEq Ty] in
theorem _root_.Kernel.SeqRun.StateNamed.names {o : ObjId} {t : Ty} (h : R.StateNamed m o t) :
    StatementBindings.BinderNames R m o (some (t, .ref)) := by
  obtain ⟨y, hy, g, hg, fn, j, b, x, point, body, binder, saved, decl⟩ := h
  exact ⟨g, b, x, ⟨y, hy, hg, fn, j, point, body, binder⟩, ⟨[], saved⟩, decl⟩

/-- A statement binding that names an object is declared a reference to the
type any other one gives it. -/
theorem named_decl (reach : R.Reached m) {o : ObjId} {t : Ty} (named : R.StateNamed m o t) {st : Strand P}
    (mem : st ∈ m.strands) {g : Frame P} (hg : g ∈ st.frames) {fn j : Nat} {b : Body Ty} {x : String}
    (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) (binder : x ∈ b.atomicBinders)
    (saved : m.store.root? (.binding g.act x) = some (.ref ⟨.state o, []⟩)) : b.decl? x = some (t, .ref) :=
  (StatementBindings.bindersTyped_reached reach).agree o _ _
    ⟨g, b, x, ⟨st, mem, hg, fn, j, point, body, binder⟩, ⟨[], saved⟩, rfl⟩ named.names

/-- A stack that has the frame a held object's statement is open in gives the
object's state the type the statement bindings that name it declare. -/
theorem state_type (reach : R.Reached m) {st : Strand P} (mem : st ∈ m.strands)
    (holds : stackHolding R m.store st.frames st.holding) {gs younger older : List (Frame P)} {g : Frame P}
    (sub : ∀ k ∈ gs, k ∈ st.frames) (here : g ∈ gs) (split : st.frames = younger ++ g :: older)
    (opened : ∃ b x, OpenIn R g b x) {o : ObjId} (ho : o ∈ st.holding) {t : Ty} (named : R.StateNamed m o t) :
    R.rootTy gs m.store (.state o) = some t := by
  obtain ⟨b, x, fn, j, point, body, _, label⟩ := opened
  rw [split] at holds
  obtain ⟨y, hy, saved⟩ := (holding_split younger holds point body label).1.all o ho
  have binder : y ∈ b.atomicBinders :=
    Body.statementBinders_atomic (BinderSet.label_binder j (Pr.label_lt label) x label) hy
  cases found : R.rootTy gs m.store (.state o) with
  | some u =>
    have eq := (StatementBindings.bindersTyped_reached reach).agree o _ _
      (WaitingKept.named_binder mem sub found) named.names
    exact congrArg some (Prod.mk.inj (Option.some.inj eq)).1
  | none =>
    exfalso
    simp only [SeqRun.rootTy, stackRootTy] at found
    have gives := List.findSome?_eq_none_iff.mp found g here
    simp only [point, body, Option.bind_some] at gives
    cases hf : b.atomicBinders.find?
        (fun y => m.store.root? (.binding g.act y) == some (.ref ⟨.state o, []⟩)) with
    | none =>
      have off := List.find?_eq_none.mp hf y binder
      simp [saved] at off
    | some z =>
      have bound : m.store.root? (.binding g.act z) = some (.ref ⟨.state o, []⟩) := by
        simpa using List.find?_some hf
      have eq := named_decl reach named mem (sub g here) point body (List.mem_of_find?_eq_some hf) bound
      simp [hf, eq] at gives

/-- The states strands hold in `m₂` have their types under `types`, as
`OpenFit` says of a machine and the types its own bindings give. A step is
judged by the types of the machine it starts from. -/
def FitsAs (R : SeqRun C P Ty) (types : ObjId → Ty → Prop) (m₂ : Machine P) : Prop :=
  ∀ y ∈ m₂.strands, StackStatesFit R types m₂.store y.frames y.holding y.awaited ∧ HeaderFit R y.frames y.readOnly

/-- A step keeps the types of the objects strands hold. -/
theorem fits_named (reach : R.Reached m) {m' : Machine P} (after : R.Arrived m')
    (back : StatementBindings.Back R m m') (h : FitsAs R (R.StateNamed m) m') : OpenFit R m' := by
  refine fun y hy => ⟨fun younger g older split opened o ho => ?_, (h y hy).2⟩
  obtain ⟨t, named, fit⟩ := (h y hy).1 younger g older split opened o ho
  refine ⟨t, ?_, fit⟩
  obtain ⟨b, x, fn, j, point, body, _, label⟩ := opened
  have holds := (hold_inv after).sh y hy
  have hg : g ∈ y.frames := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  rw [split] at holds
  obtain ⟨z, hz, saved⟩ := (holding_split younger holds point body label).1.all o ho
  have binder : z ∈ b.atomicBinders :=
    Body.statementBinders_atomic (BinderSet.label_binder j (Pr.label_lt label) x label) hz
  obtain ⟨u, decl⟩ := Guards.binder_ref after.1.2.2.2.1 body binder
  have now : R.StateNamed m' o u := ⟨y, hy, g, hg, fn, j, b, z, point, body, binder, saved, decl⟩
  have eq := back.same (StatementBindings.bindersTyped_reached reach) named.names now.names
  rw [(Prod.mk.inj (Option.some.inj eq)).1] at now
  exact now

/-- Each frame of a stack whose frames wait in agreement has a result type
for the places it writes on its return, and they are ready for it. -/
theorem pending_of_suspended {x : Machine P} {frames : List (Frame P)} :
    ∀ (callers : List (Frame P)) (holes : List Place) (top : Frame P),
      R.SuspendedAgree x frames holes top callers →
      ∀ (younger : List (Frame P)) (above g : Frame P) (rest : List (Frame P)),
        top :: callers = younger ++ above :: g :: rest → ∀ q ∈ above.dests,
        ∃ fa b t, R.nodeOf.functionAt above.point = some fa ∧ R.prog[fa]? = some b ∧ t ∈ b.results ∧
          pendingPosition R.tc x.store (R.rootTy (g :: rest) x.store) t q = true
  | [], _, _, _, younger, above, g, rest, eq, _, _ => by
    have len := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at len
    omega
  | c :: callers, holes, top, agree, younger, above, g, rest, eq, q, hq => by
    simp only [SeqRun.SuspendedAgree] at agree
    cases younger with
    | nil =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      exact agree.2.2.1.ready q hq
    | cons y younger =>
      obtain ⟨_, tail⟩ := List.cons.inj eq
      exact pending_of_suspended callers _ c agree.2.2.2 younger above g rest tail q hq

/-! ## A row -/

section Row

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- The strand's frames agree where it runs a row. -/
theorem running_agrees (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) :
    R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
  have all := run.agree.2 running.2.1 s st running.2.2.1
  rw [Strand.awaited_run running.2.2.2.2.1, running.2.2.2.1, stack] at all
  rw [stack]
  exact all

/-- The frames of a strand below its running one belong to other activations. -/
theorem lower_act (reach : R.Reached m) (mem : st ∈ m.strands) (stack : st.frames = f :: callers)
    {k : Frame P} (hk : k ∈ callers) : k.act ≠ f.act := by
  have order := StackOrder.activationOrder reach mem
  rw [stack] at order
  intro same
  have lt := ((List.pairwise_cons.mp order).1 k hk).2
  rw [same] at lt
  exact Nat.lt_irrefl _ lt

/-- A row keeps the shape of the value of a root outside its activation: every
part is filled but the places its control writes later and those the frames
above a frame of its stack write on their return. -/
theorem row_root (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {younger older : List (Frame P)} {g : Frame P}
    (split : st.frames = younger ++ g :: older) {r : Root} {t : Ty}
    (outside : ∀ d : RowDone C P Ty, d.R = R → d.m = m → d.st = st → d.f = f → RowEdits.Outside d r)
    (type : R.rootTy st.frames m.store r = some t)
    (before : holdsFitExcept R.tc m.store t ⟨r, []⟩ (younger.flatMap (·.dests)) = true) :
    holdsFitExcept R.tc store t ⟨r, []⟩ (ctl.pendingDest ++ younger.flatMap (·.dests)) = true := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have exec := res
  unfold Realized.result at exec
  obtain ⟨agrees, waiting⟩ := running_agrees run running stack
  obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
  rw [rf.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [rf.body] at body
  obtain rfl := Option.some.inj body
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
      atNode := rf.hn, state
      out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
      agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
      history := run }
  have typed : typedAt R.tc m.store (R.rootTy st.frames m.store) t ⟨r, []⟩ = true :=
    typed_root type
  have after := suspendedFramesAgree C P Ty R m s st f callers store evs ctl reach running stack
    ⟨fn, j, b, a, rf.point, rf.body, state, agree⟩ waiting run res
  refine RowEdits.kept_fit (d := d) (k := WaitingKept.limits d) (WaitingKept.respects d) (fun _ h => h)
    (WaitingKept.whole_kept (outside d rfl rfl rfl rfl)) typed before ?_
  intro q hq
  obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨top, bottom, cut⟩ := List.append_of_mem hk
  obtain ⟨g', rest, below⟩ : ∃ g' rest, bottom ++ g :: older = g' :: rest := by
    cases bottom with
    | nil => exact ⟨_, _, rfl⟩
    | cons z zs => exact ⟨_, _, rfl⟩
  have whole : f :: callers = top ++ k :: g' :: rest := by
    rw [← stack, split, cut, List.append_assoc, List.cons_append, below]
  have lower : ∀ z ∈ g' :: rest, z ∈ callers := by
    intro z hz
    cases top with
    | nil =>
      obtain ⟨_, same⟩ := List.cons.inj whole
      rw [same]
      exact hz
    | cons w top =>
      obtain ⟨_, same⟩ := List.cons.inj whole
      rw [same]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
  have suffix : (g' :: rest) <:+ st.frames := ⟨top ++ [k], by
    rw [stack, whole, List.append_assoc]
    rfl⟩
  obtain ⟨_, _, _, _, _, _, startAt⟩ := pending_of_suspended callers [] f waiting top k g' rest whole q hq
  obtain ⟨_, _, u, _, _, _, endAt⟩ := pending_of_suspended (R := R.valuedAt m) callers _ f after top k g'
    rest whole q hq
  rw [Machine.afterRow_store] at endAt
  have typedStart := (Bool.and_eq_true_iff.mp startAt).1
  have typedEnd : typedAt R.tc store (R.rootTy (g' :: rest) store) u q = true :=
    (Bool.and_eq_true_iff.mp endAt).1
  have types := WaitingKept.types_kept reach running res rf.point rf.body rf.hn (gs := g' :: rest)
    (fun z hz => by rw [stack]; exact List.mem_cons_of_mem _ (lower z hz))
    fun z hz same => (lower_act reach mem stack (lower z hz) same).elim
  have root := WaitingKept.suffix_root reach mem suffix typedStart
  refine ⟨u, ?_⟩
  show typedAt R.tc store (R.rootTy st.frames m.store) u q = true
  rw [EntriesTyped.typedAt_root (root.trans (congrFun types q.root).symm)]
  exact typedEnd

/-- After a row the states its strand holds have their statement's type, but
at the places the row's control writes later and those the frames called from
inside the statement write on their return. -/
theorem row_fit (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) :
    StackStatesFit R (R.StateNamed m) store st.frames st.holding ctl.pendingDest := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have holds := (hold_inv reach).sh st mem
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have agrees := (running_agrees run running stack).1
  intro younger g older split opened o ho
  obtain ⟨t, named, before⟩ := (old st mem).1 younger g older split opened o ho
  refine ⟨t, named, ?_⟩
  rw [Strand.awaited_run running.2.2.2.2.1] at before
  cases younger with
  | nil =>
    obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
    rw [rf.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [rf.body] at body
    obtain rfl := Option.some.inj body
    have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
    let d : RowDone C P Ty := StepRowContext.done
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
        atNode := rf.hn, state
        out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
        agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
        history := run }
    rw [stack] at split
    obtain ⟨rfl, _⟩ := List.cons.inj split
    obtain ⟨b', x, fn', j', point, body, atomic, label⟩ := opened
    rw [rf.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [rf.body] at body
    obtain rfl := Option.some.inj body
    rw [stack] at holds
    obtain ⟨y, hy, saved⟩ := (holding_split [] holds rf.point rf.body label).1.all o ho
    have decl := named_decl reach named mem (by rw [stack]; exact List.mem_cons_self) rf.point rf.body
      (Body.statementBinders_atomic (BinderSet.label_binder j (Pr.label_lt label) x label) hy) saved
    have ofit : openStateFit (ctxAt R.tc (R.pr fn) b j) m.store store f.act node ctl = true :=
      d.open_state reach
    have binder : b.openBinder j = some x := by
      show ((b.opensOnEntry[j]?).bind id).join = some x
      rw [label]
      rfl
    have bound : boundState m.store f.act y = some ⟨.state o, []⟩ := by simp [boundState, saved]
    unfold openStateFit at ofit
    simp only [ctxAt, binder] at ofit
    have ofit := List.all_eq_true.mp ofit y hy
    simp only [decl, bound] at ofit
    refine holdsFit_mono (fun z hz => List.mem_append_left _ ?_) ofit
    split at hz <;> first
      | (simp only [Control.pendingDest]; exact RowShape.mem_of_guard hz)
      | (rename_i control; rw [control]; exact RowShape.mem_of_guard hz)
      | cases hz
  | cons y younger =>
    have eq := stack.symm.trans split
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    have low : g ∈ callers := by
      rw [tail]
      exact List.mem_append_right _ List.mem_cons_self
    have here : g ∈ st.frames := by
      rw [stack]
      exact List.mem_cons_of_mem _ low
    have foot : WaitingWrites.Foot R callers (.state o) := by
      obtain ⟨b', x, fn', j', point, body, _, label⟩ := opened
      exact ⟨g, low, fn', j', b', x, point, body, label⟩
    refine row_root reach run running stack res split ?_
      (state_type reach mem holds (fun _ hk => hk) here split opened ho named) before
    rintro d rfl rfl rfl rfl
    exact WaitingWrites.foot_outside d stack foot

/-- A row writes no root another strand's frames can read. -/
theorem row_other (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {y : Strand P} (hy : y ∈ m.strands) (ne : y.id ≠ st.id)
    {r : Root} (read : StrandLocal.Readable R.order.home y.id y.holding r) : RootKept.Same r m.store store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have id : st.id = s := ExitOthers.strand_id running.2.2.1
  have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have fid : R.order.home f.act.1 = s := (ExitHistory.frame_ids reach running.2.1 mem f top).trans id
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  have away : y.id ≠ s := by rw [← id]; exact ne
  have held := holdingsDisjoint reach away running.2.2.1 (strand?_of_nodup nd hy)
  have apart : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read →
      ¬ StrandLocal.Readable R.order.home y.id y.holding a.place.root := by
    rcases running_cases reach.1 running with _ | library
    · exact ExitSeparate.exit_writes_apart reach running res (running_agrees run running stack).1 fid within away held
    · exact ExitSeparate.library_writes_apart reach library res fid within away held
  have exec := res
  unfold Realized.result at exec
  refine RootKept.execRow_same _ _ exec r fun a ha write root => apart a ha write ?_
  rw [root]
  exact read

/-- Every control but a call and a host call, which may send a value to an
update's target, writes, of the places it writes after its row, only bindings
of the running activation. -/
theorem dest_own (reach : R.Reached m) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (other : ctl.sends = false) :
    ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y := by
  rcases running_cases reach.1 running with ⟨fn, j, point, hz⟩ | library
  case inr => exact library.dests res
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have hc := acts.2
  have whole := hc
  unfold controlMatches at hc
  generalize nodeReleases c a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  intro q hq
  cases ctl with
  | call => simp [Control.sends] at other
  | host => simp [Control.sends] at other
  | input dest n =>
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨x, _, _, place, _⟩ := controlMatches_input whole
    exact ⟨x, place⟩
  | endExecution name args status dest =>
    obtain ⟨_, _, _, d, _, _, eq⟩ := controlMatches_end whole
    have hq : q ∈ dest.toList := hq
    rw [eq] at hq
    obtain ⟨x, _, same⟩ := List.mem_map.mp hq
    exact ⟨x, same.symm⟩
  | create k w v dest n =>
    obtain rfl := List.mem_singleton.mp hq
    dsimp only at hc
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1.2⟩
    · contradiction
  | share o dest n =>
    obtain rfl := List.mem_singleton.mp hq
    dsimp only at hc
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1.1⟩
    · contradiction
  | joinOne dest n =>
    obtain rfl := List.mem_singleton.mp hq
    dsimp only at hc
    have h := (Bool.and_eq_true_iff.mp hc).2
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.1⟩
    · contradiction
  | _ => simp [Control.pendingDest] at hq

end Row

/-! ## The control of a row -/

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- The control of a row that calls no host function writes the state of an
object some strand holds only as a return to a place in it. -/
theorem control_apart (reach : R.Reached m) (S : Hold.RowRan R m st f callers u ctl M1)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    (noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n)
    {o : ObjId} {y : Strand P} (hy : y ∈ m.strands) (ho : o ∈ y.holding)
    (ret : ∀ r, ctl = .ret r → ∀ d ∈ f.dests, d.root ≠ .state o) :
    RootKept.Same (.state o) u m₂.store := by
  have away : ∀ (a : ActId) (x : String), Root.state o ≠ .binding a x := fun _ _ h => nomatch h
  have off : ∀ q ∈ ctl.pendingDest, ctl.sends = false →
      q.root ≠ .state o := by
    intro q hq other root
    obtain ⟨x, rfl⟩ := own other q hq
    cases root
  rw [← S.hM1]
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o' hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume => exact call_same hss (away _)
  | tail entry args rel => exact ControlSame.tail_same hss (away _)
  | start entry args dest n walk => exact start_same hss (away _)
  | ret r => exact ret_same hss S.hred (away _) fun d hd => .other (ret r rfl d hd)
  | input dest n => exact input_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
  | share o' dest n =>
    exact share_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | close handle dest n =>
    obtain ⟨x, place⟩ := S.closes _ _ _ rfl
    exact close_ctl_same hss S.hred (.other (by rw [place]; exact (away _ x).symm))
  | create kind w v dest n =>
    refine create_ctl_same hss ?_ S.hred (.other (off dest List.mem_cons_self rfl))
    intro same
    cases kind with
    | frozen => cases same
    | word => cases same
    | shared =>
    have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
    have fresh := Hold.unheld reach (strand?_of_nodup nd hy) f.origin
    have eq : o = (f.origin, (M1.counts f.origin).creations) := Root.state.inj same
    rw [S.hM1c] at eq
    exact fresh (eq ▸ ho)
  | _ => exact (Bool.false_ne_true S.admitted).elim

/-- Replacing a strand, and perhaps adding strands that hold nothing and are
inside no statement, where no state another strand holds is written, keeps the
fit of the held states if the strand's own fit. -/
theorem set_awaiting {st' : Strand P} {extra : List (Strand P)} (old : OpenFit R m)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id)
    (empty : ∀ y ∈ extra, y.holding = [] ∧ ∀ g ∈ y.frames, ∀ b x, ¬ OpenIn R g b x)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store)
    (own : StackStatesFit R (R.StateNamed m) m₂.store st'.frames st'.holding st'.awaited ∧ HeaderFit R st'.frames st'.readOnly) :
    FitsAs R (R.StateNamed m) m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact ⟨statesFit_same (others y h (by rw [← id]; exact ne)) (old y h).1, (old y h).2⟩
    · obtain ⟨none_, closed⟩ := empty y h
      rw [none_]
      exact ⟨statesFit_none, fun _ _ g hg b x opened => (closed g hg b x opened).elim⟩

/-- The same of a strand that waits for no outcome of the host. -/
theorem set_fit {st' : Strand P} {extra : List (Strand P)} (old : OpenFit R m)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id) (awaits : st'.awaited = [])
    (empty : ∀ y ∈ extra, y.holding = [] ∧ ∀ g ∈ y.frames, ∀ b x, ¬ OpenIn R g b x)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store)
    (own : StackStatesFit R (R.StateNamed m) m₂.store st'.frames st'.holding [] ∧ HeaderFit R st'.frames st'.readOnly) : FitsAs R (R.StateNamed m) m₂ :=
  set_awaiting old hs id empty others (by rw [awaits]; exact own)

theorem set_fit_one {st' : Strand P} (old : OpenFit R m) (hs : m₂.strands = setL m.strands st')
    (id : st'.id = st.id) (awaits : st'.awaited = [])
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store)
    (own : StackStatesFit R (R.StateNamed m) m₂.store st'.frames st'.holding [] ∧ HeaderFit R st'.frames st'.readOnly) : FitsAs R (R.StateNamed m) m₂ :=
  set_fit (extra := []) old (by rw [List.append_nil]; exact hs) id awaits (fun _ h => by cases h) others own

omit [Code C P] in
/-- The writes of a return fill each place of a root's value that they
reach: the places are at distinct roots and each is ready for its value. -/
theorem writes_fill {rt : Root → Option Ty} {t : Ty} {x : Root} {L : List Place} (plain : ∀ c, x ≠ .constant c)
    (type : rt x = some t) {sid : StrandId} {held : List ObjId} : ∀ (ds : List Place) (vs : List Owned) {M M' : Machine P},
      writePairs M sid held (ds.zip (vs.map Held.owned)) = .ok M' → vs.length = ds.length →
      ds.Pairwise (fun p q => p.root ≠ q.root) →
      (∀ w ∈ ds.zip vs, ∃ t', pendingPosition R.tc M.store rt t' w.1 = true ∧ fitsTy R.tc t' w.2 = true) →
      holdsFitExcept R.tc M.store t ⟨x, []⟩ (ds ++ L) = true →
      holdsFitExcept R.tc M'.store t ⟨x, []⟩ L = true
  | [], _, _, _, wrote, _, _, _, fits => by
    simp only [List.zip_nil_left, writePairs] at wrote
    cases wrote
    exact fits
  | _ :: _, [], _, _, _, length, _, _, _ => by simp at length
  | d :: ds, v :: vs, M, M', wrote, length, distinct, ready, fits => by
    simp only [List.map_cons, List.zip_cons_cons, writePairs] at wrote
    split at wrote
    · rename_i N written
      have put := StoreSame.lifecycleWrite_put written
      obtain ⟨first, later⟩ := List.pairwise_cons.mp distinct
      obtain ⟨t', position, value⟩ := ready (d, v) List.mem_cons_self
      refine writes_fill plain type ds vs wrote (by simpa using length) later (fun w hw => ?_) ?_
      · obtain ⟨u, there, fit⟩ := ready w (List.mem_cons_of_mem _ hw)
        have same := RootKept.put_same (r := w.1.root) put (first w.1 (List.of_mem_zip hw).1)
        exact ⟨u, (CallFill.position_root (tc := R.tc) (rt := rt) (t := u) same).2.trans there, fit⟩
      · by_cases root : d.root = x
        · have nc : ∀ c, d.root ≠ .constant c := fun c h => plain c (root.symm.trans h)
          have here : typedAt R.tc M.store rt t ⟨x, []⟩ = true := typed_root type
          exact CallFill.fill (.inr ⟨_, put⟩) nc position (StateProof.get?_put_self put) value here
            (fun _ _ => CallFill.address_of_typed (q := ⟨x, []⟩) plain (by rw [type]; rfl) here)
            (fun cover => by
              have short := List.prefix_nil.mp (ov_covers_iff.mp cover).2
              obtain ⟨droot, dpath⟩ := d
              have root : droot = x := root
              have short : dpath = [] := short
              rw [root, short])
            fits
        · have rest_ := fit_drop (E := [d]) (L := ds ++ L)
            (fun q hq => by rw [List.mem_singleton.mp hq]; exact root) fits
          exact fit_same (RootKept.put_same put root) rest_
    · cases wrote

/-- A return to a caller fills the places the frame was called for in the value
of a root outside the frame. -/
theorem return_root {m' : Machine P} {g : Frame P} {rest : List (Frame P)} {r : List Owned}
    (reach : R.Reached m) (run : R.AgreedRun m) (from_ : R.StepFrom m s st m')
    (running : R.Running m s st f)
    (stack : st.frames = f :: g :: rest) (res : R.result m st f = .ok u evs (.ret r))
    (S : Hold.RowStep R m st f (g :: rest) u (.ret r) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1 } f (g :: rest) (.ret r)
      accs eff = .next m₂ e)
    {x : Root} {t : Ty} {L : List Place} (away : ∀ y, x ≠ .binding f.act y) (plain : ∀ c, x ≠ .constant c)
    (type : R.rootTy (g :: rest) m.store x = some t)
    (prior : holdsFitExcept R.tc u t ⟨x, []⟩ (f.dests ++ L) = true) :
    holdsFitExcept R.tc m₂.store t ⟨x, []⟩ L = true := by
  obtain ⟨y, wrote, rfl, _, length⟩ := applyControl_ret_cons hss
  have dropped : (((M1.emit st.id (activationEnd M1 f.act)).dropActivation f.act).store) =
      u.dropActivation f.act := by rw [Machine.dropActivation_store, Machine.emit_store, S.hM1]
  have ended : RootKept.Same x u (u.dropActivation f.act) := RootKept.dropActivation_same _ _ away
  rw [setStrand_store]
  cases hd : f.dests with
  | nil =>
    simp only [hd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at wrote
    cases wrote
    refine fit_same ?_ (by simpa only [hd, List.nil_append] using prior)
    rw [dropped]
    exact ended
  | cons d ds =>
    have some_ : f.dests ≠ [] := by
      rw [hd]
      exact List.cons_ne_nil _ _
    obtain ⟨agrees, waiting⟩ := running_agrees run running stack
    have after := suspendedFramesAgree C P Ty R m s st f (g :: rest) u evs _ reach running stack agrees waiting
      run res
    simp only [SeqRun.SuspendedAgree] at after
    obtain ⟨_, ready, distinct⟩ := after.2.2.1
    obtain ⟨fa, ba, _, point, body, result₀, _⟩ := ready 0 d (by rw [hd]; rfl)
    have declared : ba.results ≠ [] := fun none_ => by
      rw [none_] at result₀
      cases result₀
    have point : R.nodeOf.functionAt f.point = some fa := point
    have same := point
    simp only [NodeMap.functionAt, S.rf.point] at same
    obtain rfl := Option.some.inj same
    obtain ⟨_, value⟩ := from_.returnValues S.hpend0 S.hmode stack res S.rf.point body declared
    have low : ∀ z ∈ g :: rest, z ∈ st.frames := fun z hz => by
      rw [stack]
      exact List.mem_cons_of_mem _ hz
    have still := (S.rf.plain S.rf.edge.1).1
    have types := WaitingKept.types_kept reach running res S.rf.point S.rf.body S.rf.hn low
      fun _ _ _ y p q begins => still _ begins y p q rfl
    have type : R.rootTy (g :: rest) u x = some t := by
      rw [types]
      exact type
    rw [ite_eq_left (by rw [hd]; rfl), show f.dests.map
      ({ st with frames := f :: g :: rest, steps := st.steps + 1 } : Strand P).reached = f.dests from
        (List.map_congr_left fun q _ => Strand.reached_nil
          (st := { st with frames := f :: g :: rest, steps := st.steps + 1 }) S.hred q).trans (List.map_id _)] at wrote
    refine writes_fill (rt := R.rootTy (g :: rest) u) plain type f.dests r wrote (length some_) distinct (fun w hw => ?_) ?_
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
      obtain ⟨hd', hv⟩ := List.getElem?_zip_eq_some.mp hi
      obtain ⟨fa', ba', t', point', body', result, position⟩ := ready i w.1 hd'
      have point' : R.nodeOf.functionAt f.point = some fa' := point'
      obtain rfl := Option.some.inj (point.symm.trans point')
      obtain rfl := Option.some.inj (body.symm.trans body')
      rw [Machine.afterRow_store] at position
      have position : pendingPosition R.tc u (R.rootTy (g :: rest) u) t' w.1 = true := position
      refine ⟨t', ?_, value (w.2, t') (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hv, result⟩))⟩
      have same : (u.dropActivation f.act).root? w.1.root = u.root? w.1.root := by
        have typed := (Bool.and_eq_true_iff.mp position).1
        refine RootKept.dropActivation_same _ _ fun y eq => ?_
        have none_ : R.rootTy (g :: rest) u (.binding f.act y) = none := by
          simp only [SeqRun.rootTy, stackRootTy]
          split
          · rename_i z found
            exact absurd (by simpa using List.find?_some found)
              (lower_act reach S.hmem stack (List.mem_of_find?_eq_some found))
          · exact StackOrder.callerTy_none reach S.hmem (by rw [stack]; exact List.mem_cons_self) y
        simp [typedAt, eq, none_] at typed
      rw [dropped]
      exact (CallFill.position_root (tc := R.tc) (rt := R.rootTy (g :: rest) u) (t := t') same).2.trans position
    · rw [dropped]
      exact fit_same ended (by simpa only [List.nil_append] using prior)

/-- A return to a caller fills the places the frame was called for. -/
theorem return_fit {m' : Machine P} {g : Frame P} {rest : List (Frame P)} {r : List Owned}
    (reach : R.Reached m) (run : R.AgreedRun m) (from_ : R.StepFrom m s st m')
    (running : R.Running m s st f)
    (stack : st.frames = f :: g :: rest) (res : R.result m st f = .ok u evs (.ret r))
    (S : Hold.RowStep R m st f (g :: rest) u (.ret r) M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: g :: rest, steps := st.steps + 1 } f (g :: rest) (.ret r)
      accs eff = .next m₂ e)
    (base : StackStatesFit R (R.StateNamed m) u (f :: g :: rest) st.holding []) :
    StackStatesFit R (R.StateNamed m) m₂.store (g :: rest) st.holding [] := by
  have holds := (hold_inv reach).sh st S.hmem
  intro younger k older split opened o ho
  obtain ⟨t, named, prior⟩ := base (f :: younger) k older (by rw [split]; rfl) opened o ho
  refine ⟨t, named, ?_⟩
  have low : ∀ z ∈ g :: rest, z ∈ st.frames := fun z hz => by
    rw [stack]
    exact List.mem_cons_of_mem _ hz
  have here : k ∈ g :: rest := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  refine return_root reach run from_ running stack res S hss (fun _ h => nomatch h) (fun _ h => nomatch h)
    (state_type reach S.hmem holds low here (younger := f :: younger) (by rw [stack, split]; rfl) opened ho named) ?_
  exact prior

/-- A row and its control keep the fit of the states strands hold, if a host
call does. -/
theorem control_fit {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m)
    (from_ : R.StepFrom m s st m') (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl
      accs eff = .next m₂ e)
    (host : ∀ name args waits d ws n, ctl = .host name args waits d ws n → FitsAs R (R.StateNamed m) m₂) : FitsAs R (R.StateNamed m) m₂ := by
  by_cases calls : ∃ name args waits d ws n, ctl = .host name args waits d ws n
  · obtain ⟨name, args, waits, d, ws, n, eq⟩ := calls
    exact host name args waits d ws n eq
  have noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n :=
    fun name args waits d ws n eq => calls ⟨name, args, waits, d, ws, n, eq⟩
  have hinv := hold_inv reach
  have base := row_fit reach run old running stack res
  rw [stack] at base
  have header := (old st S.hmem).2
  rw [stack] at header
  have own := dest_own (ctl := ctl) reach running res
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  -- the states other strands hold
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → ∀ o ∈ y.holding,
      RootKept.Same (.state o) m.store m₂.store := by
    intro y hy ne o ho
    refine (row_other (r := .state o) reach run running stack res hy ne ho).trans (control_apart reach S.toRowRan hss own noHost hy ho ?_)
    intro r _ d hd root
    have held := (stateRootsHeld C P Ty R m s st reach running.2.1 running.2.2.1 f top).1 d hd
    rw [root] at held
    have nd := (reached_inv1 reach.1 reach.2.2.1).1.1
    exact holdingsDisjoint reach ne (strand?_of_nodup nd S.hmem) (strand?_of_nodup nd hy) o held ho
  -- the states of this strand, where the control returns nothing
  have kept : (∀ r, ctl ≠ .ret r) → ∀ o ∈ st.holding, RootKept.Same (.state o) u m₂.store :=
    fun other o ho => control_apart reach S.toRowRan hss own noHost S.hmem ho fun r eq => (other r eq).elim
  have moved : (∀ r, ctl ≠ .ret r) → ctl.sends = false →
      ∀ f' : Frame P, f'.dests = f.dests → (∀ b x, OpenIn R f' b x → OpenIn R f b x) →
      StackStatesFit R (R.StateNamed m) m₂.store (f' :: callers) st.holding [] ∧ HeaderFit R (f' :: callers) st.readOnly := by
    intro noRet noCall f' dests back
    refine ⟨statesFit_head dests back (statesFit_same (kept noRet) (statesFit_drop ?_ base)),
      headerFit_head back header⟩
    intro q hq o root
    obtain ⟨x, rfl⟩ := own noCall q hq
    cases root
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | create kind w v dest n =>
    have h2 := ctlCreate_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl rfl others ?_
    exact moved (fun _ h => nomatch h) rfl { f with children := [] } rfl
      (openIn_back S.rf.point S.rf.point S.rf.body fun _ => rfl)
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl rfl others ?_
    exact moved (fun _ h => nomatch h) rfl
      { f with children := f.children.filter (· != i) } rfl
      (openIn_back S.rf.point S.rf.point S.rf.body fun _ => rfl)
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl rfl others ?_
    exact moved (fun _ h => nomatch h) rfl f rfl fun _ _ h => h
  | atomicEnd n =>
    obtain ⟨_, _, h2⟩ := atomicEnd_out hss
    rw [S.hM1s] at h2
    exact set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      ⟨statesFit_none, fun _ set => by cases set⟩
  | input dest n =>
    have h2 := ctlInput_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨lp, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl { f with point := n } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest =>
    have h2 := ctlEnd_strands hss
    rw [S.hM1s] at h2
    intro y hy
    rw [h2] at hy
    by_cases same : y.id = st.id
    · rw [strand_eq_of_id reach hy S.hmem same, stack, Strand.awaited_run S.hmode]
      exact moved (fun _ h => nomatch h) rfl f rfl fun _ _ h => h
    · exact ⟨statesFit_same (others y hy same) (old y hy).1, (old y hy).2⟩
  | start entry args dest n walk =>
    obtain ⟨started, h2, _, frames, _, _, empty⟩ := start_out hss
    rw [S.hM1s] at h2
    obtain ⟨_, cb, hentry, hcb⟩ := S.rf.start entry args dest n walk rfl
    refine set_fit (st := st) (extra := [started]) old h2 rfl (Strand.awaited_run S.hmode) (fun y hy => ?_) others ?_
    · rw [List.mem_singleton.mp hy, frames]
      refine ⟨empty, fun g hg => ?_⟩
      rw [List.mem_singleton.mp hg]
      exact not_openIn_zero hentry hcb
    obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
    exact moved (fun _ h => nomatch h) rfl
      { f with point := n, children := f.children ++ [started.id] } rfl
      (openIn_back S.rf.point hk S.rf.body (lab_edge hinv S.hmem stack S.rf lp hedge))
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    obtain ⟨fn', cb, hentry, hcb⟩ := S.rf.call entry args dests resume rfl
    obtain ⟨lp, _, k, hk, hedge⟩ := S.rf.edge
    have back := openIn_back (f' := { f with point := resume }) S.rf.point hk S.rf.body
      (lab_edge hinv S.hmem stack S.rf lp hedge)
    let c : Frame P :=
      { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := dests, origin := f.origin }
    exact ⟨statesFit_push (c := c) (not_openIn_zero hentry hcb)
      (statesFit_head (f := f) (f' := { f with point := resume }) rfl back
        (statesFit_same (kept fun _ h => nomatch h) base)),
      headerFit_push (c := c) (not_openIn_zero hentry hcb) (headerFit_head back header)⟩
  | ret r =>
    obtain ⟨_, s0, r0, last⟩ := S.rf.edge
    have closed : ∀ x, ¬ OpenAt R f x := by
      intro x opened
      obtain ⟨_, t, label, _⟩ := openAt_node S.rf.point S.rf.body opened
      exact (S.rf.quiet t label (Ev.ret s0 r0) (Ev.mem_of_getLast? last)).2 s0 r0 rfl
    cases callers with
    | nil =>
      have holds := hinv.sh st S.hmem
      rw [stack] at holds
      have none_ : st.holding = [] := sh_pop holds closed
      rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, eq, _⟩
      · rw [S.hM1s] at h2
        intro y hy
        rw [h2] at hy
        by_cases same : y.id = st.id
        · refine ⟨?_, (old y hy).2⟩
          rw [strand_eq_of_id reach hy S.hmem same, none_]
          exact statesFit_none
        · exact ⟨statesFit_same (others y hy same) (old y hy).1, (old y hy).2⟩
      · rw [S.hM1s] at h2
        refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
        rw [none_]
        exact ⟨statesFit_none, headerFit_nil⟩
      · rw [S.hM1s] at h2
        refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
        rw [none_]
        exact ⟨statesFit_none, headerFit_nil⟩
      · cases eq
    | cons g rest =>
      obtain ⟨y, wrote, eq, _⟩ := applyControl_ret_cons hss
      have h2 := congrArg Machine.strands eq
      rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        S.hM1s] at h2
      exact set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
        ⟨return_fit (st := st) reach run from_ running stack res S hss base,
          fun headers set k hk => header headers set k (List.mem_cons_of_mem _ hk)⟩
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    refine set_fit_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ?_
    exact moved (fun _ h => nomatch h) rfl
      { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := f.dests, origin := f.origin } rfl
      fun b' x opened => (not_openIn_zero S.rf.edge.2 S.rf.body b' x opened).elim
  | _ => exact False.elim S.rf.edge

end Controls

/-! ## The other steps of a strand -/

section Waits

variable {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}

/-- A step that writes no state a strand holds and leaves the stepping strand
its frames and what it holds keeps the fit. -/
theorem still_fit {st' : Strand P} (old : OpenFit R m) (mem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id) (frames : st'.frames = st.frames)
    (holding : st'.holding = st.holding) (awaits : st'.awaited = st.awaited) (readOnly : st'.readOnly = st.readOnly)
    (same : ∀ y ∈ m.strands, ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store) : FitsAs R (R.StateNamed m) m₂ := by
  refine set_awaiting (extra := []) old (by rw [List.append_nil]; exact hs) id (fun _ h => by cases h)
    (fun y hy _ => same y hy) ?_
  rw [frames, holding, awaits, readOnly]
  exact ⟨statesFit_same (same st mem) (old st mem).1, (old st mem).2⟩

/-- A step a strand owes leaves its frames and what it holds, and writes no
state a strand holds: an object whose end of life released its state is live no
longer. -/
theorem pending_states (reach : R.Reached m) (live : m.ended = none)
    {p : Pending} {rest : List Pending} (hs : m.strand? s = some st) (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    (later : m₂.statementsLive) :
    (∃ st' : Strand P, m₂.strands = setL m.strands st' ∧ st'.id = st.id ∧ st'.frames = st.frames ∧
      st'.holding = st.holding ∧ st'.mode = st.mode ∧ st'.readOnly = st.readOnly) ∧
    ∀ y ∈ m.strands, ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [release_strands hr] at h2
      refine ⟨⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro y hy o ho
      show RootKept.Same (.state o) m.store m₃.store
      refine StoreSame.release_same hr (.other fun root => ?_)
      rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, _, x, bound, _⟩ | ⟨a, _, _, rfl, _⟩ | ⟨_, x, _, _, bound, _⟩
      · cases k with
        | shared =>
          obtain rfl : o' = o := Root.state.inj root
          obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
            (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (by rw [hp]; exact List.mem_cons_self) rfl
          obtain ⟨ob', found', alive⟩ :=
            reach.statementsLive y hy o' (.inl ho)
          rw [found] at found'
          obtain rfl := Option.some.inj found'
          rw [dead] at alive
          cases alive
        | frozen => cases root
        | word => cases root
      · rw [bound] at root
        cases root
      · cases root
      · rw [bound] at root
        cases root
  | endOfLife o recv =>
    have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
      rw [endOfLife_strands hr] at h2
      refine ⟨⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro y hy o' held
      show RootKept.Same (.state o') m.store m₃.store
      refine StoreSame.endOfLife_same hr fun d to => ?_
      subst to
      obtain ⟨f, callers, x, _, rfl⟩ := due.root
      refine ⟨fun root => ?_, by simp, by simp, by simp [Place.binding]⟩
      -- the object has no handle left, so no strand holds it
      obtain rfl := Root.state.inj root
      refine ConsumeKeeps.life_unheld later hr rfl h2 (fun same => ?_) hy held
      obtain rfl := strand_eq_of_id reach hy mem same
      exact ⟨rfl, rfl⟩
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      have h2 := setStrand_strands ((m.emit st.id (activationEnd m act)).dropActivation act)
        { st with steps := st.steps + 1, pending := rest,
                  completed := st.completed || (st.frames.isEmpty && rest.isEmpty) }
      rw [Machine.dropActivation_strands, Machine.emit_strands] at h2
      refine ⟨⟨_, h2, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro _ _ o _
      rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
      exact RootKept.dropActivation_same _ _ fun _ h => nomatch h

/-- A step a strand owes keeps the fit of the states strands hold. -/
theorem pending_fit (reach : R.Reached m) (old : OpenFit R m) (live : m.ended = none)
    {p : Pending} {rest : List Pending} (hs : m.strand? s = some st) (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    (later : m₂.statementsLive) : FitsAs R (R.StateNamed m) m₂ := by
  obtain ⟨⟨_, strands, id, frames, holding, mode, readOnly⟩, same⟩ := pending_states reach live hs hp hss later
  exact still_fit (st := st) old (List.mem_of_find?_eq_some hs) strands id frames holding
    (Strand.awaited_mode mode) readOnly same

/-- A join writes the joined strands' results to bindings, so no state. -/
theorem joining_states (reach : R.Reached m) {ids : List StrandId} {next : P} {g : Frame P}
    (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) (o : ObjId) :
    RootKept.Same (.state o) m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have red : st.redirect = [] := (shape.2.2 st mem).redirect
  obtain ⟨fn, j, b, node, hn1, hb, hnode, _, results, _⟩ := hj
  refine joining_same hend hs hc hx hp hm red ?_ (fun _ _ _ h => nomatch h) h
  intro i hi x hx' hxi d hd
  refine .other fun root => ?_
  have hsa : strandAt m.strands i = some x := by
    rw [← hxi]
    exact strand?_of_nodup shape.1 hx'
  rcases results with ⟨_, none_⟩ | ⟨name, i0, y, _, hids, hy, hres⟩
  · have hn := none_ i hi
    rw [hsa] at hn
    simp [hd] at hn
  · obtain rfl : i = i0 := by
      rw [hids] at hi
      exact List.mem_singleton.mp hi
    obtain rfl := Option.some.inj (hsa.symm.trans hy)
    rw [hres] at hd
    rw [← Option.some.inj hd] at root
    cases root

/-- A join keeps the fit of the states strands hold. -/
theorem joining_fit (reach : R.Reached m) (old : OpenFit R m) {ids : List StrandId} {next : P} {g : Frame P}
    {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : FitsAs R (R.StateNamed m) m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  have same := joining_states reach hend hs hc hx hp hm hj h
  obtain ⟨st', hstr, hid, _, hhold, hrun, hfr', readOnly⟩ := joining_out hend hs hc hx hp hm hfr h
  obtain ⟨fn, j, b, node, hn1, hb, hnode, ⟨k, hn2, _⟩, _⟩ := hj
  refine set_fit_one old hstr hid (Strand.awaited_run hrun) (fun _ _ _ o _ => same o) ?_
  rw [hfr', hhold, readOnly]
  have own := statesFit_same (fun o _ => same o) (old st mem).1
  have header := (old st mem).2
  rw [hfr, show st.awaited = [] by simp [Strand.awaited, hm]] at own
  rw [hfr] at header
  have back := openIn_back (f' := { g with point := next }) hn1 hn2 hb
    ((hinv.wl st mem).1 ids next g rest hm hfr fn j k b hn1 hn2 hb)
  exact ⟨statesFit_head (f := g) rfl back own, headerFit_head back header⟩

/-- A strand whose guard takes effect is read-only as the header is, which is
the handle of its statement, and no frame below is inside a statement: the
strand held no object. -/
theorem atomic_header (reach : R.Reached m) (run : R.AgreedRun m) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none)
    (calm : R.Calm m) (hs : m.strand? s = some st) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (hfr : st.frames = g :: rest) (hh0 : st.holding = []) (hwait : AtomicWait R.prog R.nodeOf g next)
    (words : hd.words[seen.length]? = none)
    (free : (hd.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false) :
    HeaderFit R ({ g with point := next } :: rest) hd.readOnly := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  intro headers set k hk b x opened
  obtain ⟨fn', j', point, body, atomic, label⟩ := opened
  rcases List.mem_cons.mp hk with rfl | hk
  · obtain ⟨fn, j, b', node, hn1, hb, hnode, ⟨n, hn2, _⟩, x', hh', gd, last⟩ := hwait
    have begins : BeginTarget R g x' := ⟨fn, j, b', node, hn1, hb, hnode, hh', gd, last⟩
    have label' := ((hinv.wl st mem).2 o hd seen next g rest hm hfr fn j n b' x' hn1 hn2 hb
      (hasAtomic_of_begin hnode last) begins).2
    have point' : R.nodeOf next = some (fn', j') := point
    rw [hn2] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [hb] at body
    obtain rfl := Option.some.inj body
    obtain rfl : x' = x := Option.some.inj (Option.some.inj (label'.symm.trans label))
    have all := run.agree.2 hend s st hs
    rw [hp, hfr] at all
    obtain ⟨⟨fn'', j'', b'', a, here, body', state, _⟩, _⟩ := all
    rw [hn1] at here
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj here)
    rw [hb] at body'
    obtain rfl := Option.some.inj body'
    have only := StepShares.single_of (StepShares.out_of reach hb hnode state).2 last rfl
    have lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b' j, a, node) := by
      simp [nodeAt?, hb, Realized.ins_of_stateAt hb state, hnode, ctxAt]
    have same := headers m s st g rest o hd seen next fn j _ a node reach.2.2.1 calm hend hs hp hm words
      free hfr hn1 lookup
    rw [set] at same
    simp only [readOnlyStatement, only] at same
    refine List.any_eq_true.mpr ⟨node, List.mem_of_getElem? hnode, List.any_eq_true.mpr
      ⟨.atomicBegin x' hh' gd, by rw [only]; exact List.mem_singleton_self _, ?_⟩⟩
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, same.symm⟩))
  · exfalso
    obtain ⟨younger, older, split⟩ := List.append_of_mem hk
    have holds := hinv.sh st mem
    rw [hfr, hh0, split] at holds
    obtain ⟨_, no, _⟩ := HoldingChanges.holds_target (holding_split (g :: younger) holds point body label).1
    cases no

/-- A guard takes effect on a whole state of the type its statement's binding
declares: no other strand holds the object, and the guard has read its words
(`guardStateFit`). The strand is then read-only as the statement's handle is. -/
theorem atomic_fit (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m) {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted R.env = false)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hfr : st.frames = g :: rest)
    (hh0 : st.holding = []) (hwait : AtomicWait R.prog R.nodeOf g next)
    (h : stepStrand R.code R.env m s = .next m₂ e) : FitsAs R (R.StateNamed m) m₂ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hinv := hold_inv reach
  have store : m₂.store = m.store := StackOrder.atomic_store hend hs hc hx hp hm h
  obtain ⟨st', hstr, hid, _, hcase⟩ := atomic_out hend hs hc hx hp hm hfr h
  rcases hcase with ⟨hhold, hfr', _, waits, readOnly⟩ | ⟨hhold, hrun, hfr', words, free, readOnly⟩
  · exact still_fit old mem hstr hid hfr' hhold (by simp [Strand.awaited, waits, hm]) readOnly
      fun _ _ _ _ => .of_eq store
  refine set_fit_one old hstr hid (Strand.awaited_run hrun) (fun _ _ _ _ _ => .of_eq store) ?_
  rw [hfr', hhold, store, readOnly]
  refine ⟨?_, atomic_header reach run hend (reach.2.2.1.calm hx) hs hp hm hfr hh0 hwait words free⟩
  intro younger k older split opened o' ho
  cases younger with
  | cons y younger =>
    exfalso
    obtain ⟨_, tail⟩ := List.cons.inj split
    obtain ⟨b, x, fn, j, point, body, _, label⟩ := opened
    have holds := hinv.sh st mem
    rw [hfr, tail, hh0] at holds
    obtain ⟨_, no, _⟩ := HoldingChanges.holds_target (holding_split (g :: younger) holds point body label).1
    cases no
  | nil =>
    obtain ⟨fn, j, b, node, hn1, hb, hnode, _, x, hh', gd, last⟩ := hwait
    have fit := reach.known.contents.guardFit hend (reach.2.2.1.calm hx) st mem
    have statement : statementAt R.prog R.nodeOf g = some (b, gd.named x hh') := by
      simp [statementAt, hn1, hb, hnode, last]
    unfold guardStateFit at fit
    simp only [hp, hm, words, Option.isSome_none, free, Bool.false_or, hfr, List.head?_cons, Option.bind_some,
      statement] at fit
    obtain ⟨⟨z, p⟩, named, both⟩ := List.any_eq_true.mp (List.all_eq_true.mp fit o' ho)
    simp only [Bool.and_eq_true] at both
    obtain ⟨bound, typed⟩ := both
    obtain ⟨_, _, saved⟩ := OpenStateRootTyped.boundState_eq (beq_iff_eq.mp bound)
    have binder : z ∈ b.atomicBinders := Body.mem_atomicBinders.mpr
      ⟨node, List.mem_of_getElem? hnode, _, Ev.mem_of_getLast? last, List.mem_map.mpr ⟨_, named, rfl⟩⟩
    split at typed
    · rename_i t decl
      exact ⟨t, ⟨st, mem, g, by rw [hfr]; exact List.mem_cons_self, fn, j, b, z, hn1, hb, binder, saved, decl⟩, typed⟩
    · cases typed

end Waits

/-! ## Every machine of an agreed run -/

/-- A step of a strand keeps the fit of the states strands hold, if the step
of a host call and its resume do. -/
theorem step_fit (reach : R.Reached m) (run : R.AgreedRun m) (old : OpenFit R m) {s : StrandId}
    {m' m₂ : Machine P} {e : List Effect} (step : stepBy R.code R.env m s = some m')
    (goes : R.Goes m (.strand s) m') (after : R.Edge m (.strand s) m')
    (hss : stepStrand R.code R.env m s = .next m₂ e)
    (later : m₂.statementsLive)
    (call : ∀ st f callers store evs name args waits d ws n, R.StepFrom m s st m' →
      R.Running m s st f → st.frames = f :: callers →
      R.result m st f = .ok store evs (.host name args waits d ws n) → FitsAs R (R.StateNamed m) m₂)
    (resume : ∀ st, R.StepFrom m s st m' → st.pending = [] → st.atHost → FitsAs R (R.StateNamed m) m₂) : FitsAs R (R.StateNamed m) m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_fit reach old hend hs hp hss later
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, d, ws, v, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have S : Hold.RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨row_ran reach (hold_inv reach) running res hfr hM1s hM1t hM1c, rf⟩
          have from_ : R.StepFrom m s st m' := ⟨reach, run.agree, hs, step, run.share, run, after, goes⟩
          refine control_fit reach run old from_ running hfr res S hss ?_
          rintro name args waits d ws n rfl
          exact call st f callers store evs name args waits d ws n from_ running hfr res
    · exact joining_fit reach old hend hs hcomp hexh hp hmode hfr hjoin hss
    · exact atomic_fit reach run old hend hs hcomp hexh hp hmode hfr hh0 hwait hss
    · exact resume st ⟨reach, run.agree, hs, step, run.share, run, after, goes⟩ hp ⟨_, _, _, _, _, hmode⟩

theorem reaches_of_agreed (run : R.AgreedRun m) : R.At m := by
  induction run with
  | @start here _ _ => exact here
  | step src _ step _ _ _ ih => exact ih.tail step

omit [Code C P] [DecidableEq Ty] in
/-- A frame at another point of its node is inside the same statement. -/
theorem openIn_node {f f' : Frame P} (node : R.nodeOf f'.point = R.nodeOf f.point) (b : Body Ty) (x : String)
    (h : OpenIn R f' b x) : OpenIn R f b x := by
  obtain ⟨fn, j, point, rest⟩ := h
  exact ⟨fn, j, node.symm.trans point, rest⟩

/-- A shift keeps the fit of the states strands hold: it writes none, and its
frame stays at its node. -/
theorem shift_fits (old : OpenFit R m) {m' : Machine P} {s : StrandId} (sh : R.Shift m s m') :
    FitsAs R (R.StateNamed m) m' := by
  have same : ∀ o, RootKept.Same (.state o) m.store m'.store := fun o => sh.root fun _ _ _ e => by cases e
  intro y hy
  rcases sh.mem hy with rfl | ⟨mem, _⟩
  · obtain ⟨states, header⟩ := old sh.st (List.mem_of_find?_eq_some sh.found)
    rw [sh.frames] at states header
    exact ⟨statesFit_same (fun o _ => same o) (statesFit_head (f := sh.f) (f' := { sh.f with point := sh.pt, origin := sh.origin })
      rfl (fun b x => openIn_node (f := sh.f) (f' := { sh.f with point := sh.pt, origin := sh.origin }) sh.node b x) states),
      headerFit_head (fun b x => openIn_node (f := sh.f) (f' := { sh.f with point := sh.pt, origin := sh.origin }) sh.node b x) header⟩
  · exact ⟨statesFit_same (fun o _ => same o) (old y mem).1, (old y mem).2⟩

/-- A step keeps the fit of the states strands hold, if the steps of a host
call do: the call, the host's production of its outcome and the resume. -/
theorem steps_fit (reach : R.Reached m) {m' : Machine P} {src : StepSource} (after : R.Edge m src m') (run : R.AgreedRun m)
    (goes : R.Goes m src m')
    (call : ∀ s st f callers store evs name args waits d ws n, R.StepFrom m s st m' →
      R.Running m s st f → st.frames = f :: callers →
      R.result m st f = .ok store evs (.host name args waits d ws n) → FitsAs R (R.StateNamed m) m')
    (resume : ∀ s st, R.StepFrom m s st m' → st.pending = [] → st.atHost → FitsAs R (R.StateNamed m) m')
    (produce : ∀ s, src = .host s → FitsAs R (R.StateNamed m) m') : OpenFit R m' := by
  cases reach.2.2.1.steps goes with
  | shift sh => exact fits_named reach after.arrived (StatementBindings.shift_back reach.2.2.1 sh) (shift_fits run.fits sh)
  | honest step =>
  have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store → FitsAs R (R.StateNamed m) x →
      FitsAs R (R.StateNamed m) y := by
    intro x y hs ht fit z hz
    rw [hs] at hz
    rw [ht]
    exact fit z hz
  cases src with
  | strand s =>
    have taken : stepBy R.code R.env m s = some m' := step
    obtain ⟨u, e, hu⟩ := stepBy_next taken
    have eq : m' = commit u e := by
      have next := taken
      unfold stepBy at next
      simp only [hu] at next
      split at next
      · exact (Option.some.inj next).symm
      · cases next
    have back : FitsAs R (R.StateNamed m) m' → FitsAs R (R.StateNamed m) u := fun fit => by
      rw [eq] at fit
      exact carry (x := commit u e) rfl rfl fit
    have now := step_fit reach run run.fits taken goes after hu
      (by rw [eq] at after; exact after.live)
      (fun st f callers store evs name args waits d ws n from_ running stack res =>
        back (call s st f callers store evs name args waits d ws n from_ running stack res))
      fun st from_ owes waits => back (resume s st from_ owes waits)
    refine fits_named reach after.arrived (StatementBindings.back_congr
      (StatementBindings.step_back reach (StatementBindings.bindersTyped_reached reach) hu) (by rw [eq]; rfl)
      (by rw [eq]; rfl)) ?_
    rw [eq]
    exact carry (x := u) rfl rfl now
  | host s => exact fits_named reach after.arrived (StatementBindings.production_back reach step) (produce s rfl)
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
    exact fits_named reach after.arrived (StatementBindings.back_congr (u := m)
      ⟨fun _ hy _ hc => .inl (StatementBindings.Old.self hy hc), fun _ _ h => .inl h⟩ hs ht) (carry hs ht run.fits)

/-- A strand that is read-only is inside statements on read-only handles only
[SHARE-2]. -/
theorem openReadOnly (headers : R.HeadersMatchTheirStatements) (run : R.AgreedRun m)
    {st : Strand P} (mem : st ∈ m.strands) (set : st.readOnly = true) {g : Frame P} (hg : g ∈ st.frames)
    {b : Body Ty} {x : String} (opened : OpenIn R g b x) : b.readsOnly R.tc x = true :=
  (run.fits st mem).2 (fun m s st f callers o hd seen next fn j c a node path calm live found due mode words free
    frames point at' => (headers m s st f callers o hd seen next fn j c a node path calm live found due mode words
      free frames point at').1) set g hg b x opened

end OpenStates

open OpenStates in
/-- On entry to a row the state of the statement open there has the type its
binding declares, every part filled. -/
theorem openStateShapedOnEntry : OpenStateShapedOnEntry := by
  intro C P Ty _ _ d x t q hopen decl hs
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  obtain ⟨o, rfl, saved⟩ := OpenStateRootTyped.boundState_eq hs
  obtain ⟨y, label, hx⟩ := OpenStateRootTyped.label_of_opened hopen
  have binder : x ∈ d.b.atomicBinders :=
    Body.statementBinders_atomic (BinderSet.label_binder d.j (Pr.label_lt label) y label) hx
  have holds := (Hold.hold_inv d.reached).sh d.st mem
  rw [stack] at holds
  obtain ⟨o', ho, saved'⟩ := (holding_split [] holds d.point d.body label).1.each x hx
  rw [saved] at saved'
  obtain rfl : o = o' := Root.state.inj (congrArg Place.root (Held.ref.inj (Option.some.inj saved')).1)
  have fit := (d.history.fits d.st mem).1
  rw [Strand.awaited_run d.running.2.2.2.2.1] at fit
  obtain ⟨u, named, fit⟩ := fit [] d.f callers stack
    ⟨d.b, y, d.fn, d.j, d.point, d.body, StateLanding.atomic_of_binder binder, label⟩ o ho
  have same := named_decl d.reached named mem (by rw [stack]; exact List.mem_cons_self) d.point d.body binder saved
  rw [decl] at same
  rw [(Prod.mk.inj (Option.some.inj same)).1]
  exact fit

/-- The first boundary of every row is shaped. -/
theorem rowShapeStart : RowShapeStart :=
  RowShape.rowShapeStart_of_openState openStateShapedOnEntry

end Kernel
