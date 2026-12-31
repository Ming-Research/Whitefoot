module

public import Whitefoot.DescribeProof.ClauseReads.RootsHeld
public import Whitefoot.DescribeProof.ClauseReads.RootsKept
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.DescribeProof.Transfers

/-!
# A read judged before the node an edge goes to (part L8, #2028)

Of a relation listed before the events of the node an edge arrives at, chapter 7
judged each read in the state on entry to the node. The machine of the arrival
is ready there, so what the judgment says holds at it (`stands_ready`), and so
it held at the moment the way agrees with (`moment_back`, `before_stands`). The
arrival at the relation's point has it from the moment (`shown_of_stands`), and
what the reference refers to is of its type (`TypesReferents`): the root is
live (`root_live`).

That the machine stands at the node the relation is listed at is `stands_at`:
the way from the relation's point ends at the point `Toward` names, and no frame
at a row saves a caller (`Others.ready_plain`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

open ReadyArrivalsProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-! ## The point the way ends at -/

/-- A transfer is from a point with a state. -/
theorem symStep_state {p q : SPt} {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) : ∃ st, R.stateAt src p = some st := by
  cases step with
  | step _ _ _ st _ _ _ _ _ state _ => exact ⟨st, state⟩
  | join _ _ _ _ _ _ _ st _ _ _ _ _ _ state _ => exact ⟨st, state⟩
  | headerEnter _ _ _ _ st _ _ _ _ _ state _ => exact ⟨st, state⟩
  | headerNext _ _ _ _ _ _ st _ _ _ _ _ _ _ _ state _ => exact ⟨st, state⟩
  | invariant _ _ _ _ _ st _ _ _ _ _ state _ => exact ⟨st, state⟩

/-- The symbolic endpoint can identify a statement without identifying
the concrete caller stored on its frame. -/
theorem stands_at_point (reads : R.Reads src) {f : Frame SourcePt}
    (untagged : (SPt.of f.point).tag = "") {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {q : SPt} {d : SourcePt} (named : q.fn = g.name)
    (toward : Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q d)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {b last : ArrivalAt (R.setting src)}
    {after to_ : SValuation → Prop} (rest : R.RestOfWay src passes q b after (SPt.of f.point) last to_) :
    SPt.of f.point = SPt.of d ∧ ∃ S, R.stateAt src q = some S := by
  rcases rest with ⟨rfl, _⟩ | ⟨_, way⟩
  · exfalso
    have zero : tagClass (SPt.of f.point).tag = 0 := (congrArg tagClass untagged).trans tagClass_empty
    rcases toward_class toward with c | c | c | c <;> rw [zero] at c <;> cases c
  · have ends : SPt.of f.point = SPt.of d := way_ends reads hg way untagged named toward
    refine ⟨ends, ?_⟩
    cases way with
    | here _ _ _ tagged _ => exact absurd untagged tagged
    | last _ _ _ _ _ _ step _ => exact symStep_state step
    | more _ _ _ _ _ _ _ _ _ step _ _ _ => exact symStep_state step

/-- Where what is left of a way begins at a point that goes on to `d`, that
point has a state and the frame stands at `d`. -/
theorem stands_at {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    {f : Frame SourcePt} (caller : f.point.caller = none) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {q : SPt} {d : SourcePt} (named : q.fn = g.name)
    (toward : Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q d)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {b last : ArrivalAt (R.setting src)}
    {after to_ : SValuation → Prop} (rest : R.RestOfWay src passes q b after (SPt.of f.point) last to_) :
    f.point = d ∧ ∃ S, R.stateAt src q = some S := by
  have untagged : (SPt.of f.point).tag = "" := congrArg SPt.tag (SPt.of_plain caller)
  obtain ⟨ends, state⟩ := stands_at_point (f := f) h.reads untagged hg named toward rest
  exact ⟨of_inj caller (toward_plain toward).2 (congrArg SPt.fn ends) ends, state⟩

/-! ## What the judgment before the node says of the moment -/

/-- The incoming analysis state and agreement of the activation actually
read give the binding before an invariant. No outgoing row is needed. -/
theorem before_stands_at {w : Witness R} (accepts : R.Accepts src)
    {m : Machine SourcePt} {f : Frame SourcePt} {t : MomentView} {ends : List Root}
    (incoming : ∀ i j b node, w.nodeOf f.point = some (i, j) → (R.bodies src)[i]? = some b →
      b.nodes[j]? = some node → ∃ a, nodeAt? (R.cells src) (R.bodies src) (R.answers src) i j =
        some (ctxAt (R.cells src) (R.answers src i) b j, a, node) ∧
        ∀ x, Usable b a x → Stands m.store m.trace b f.readAct x)
    (counted : ∀ p h, m.store.get? p = some h → h.counted)
    (S : State (R.setting src)) (backAt : ∀ x, BindingBack m f t ends S x) {p : RPlace R.BodyTy} {mode : BindMode}
    {x : String} (listed : ReadBefore (R.bodies src) (w.nodeOf f.point) p (some mode)) (root : p.root = .binding x) :
    ∃ b : Body R.BodyTy, ((b.decl? x).map (·.2) = some mode ∧ p.steps = (if mode = .ref then [.deref] else []) ∧
        referentBinding x = none) ∧
      Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn S f.readAct ends), [], false⟩) b f.readAct x ∧
      ∀ held, t.store.root? (.binding f.readAct x) = some held → held.counted := by
  obtain ⟨i, j, b, node, point, body, here, mem, declared⟩ := listed
  obtain ⟨a, at_, frame⟩ := incoming i j b node point body here
  have clean := clause_not_rejected accepts.ownership at_ mem
  have before := usable_before (usable_of_clean clean root declared)
  have usable : Usable b a x := before
  have stands := frame x usable
  have back := backAt x
  refine ⟨b, declared mode rfl x root, ?_⟩
  rcases stands with ⟨own, v, there⟩ | ⟨ref, held, ts, there, targets, valid⟩
  · obtain ⟨v', at'⟩ : ∃ v', t.store.root? (.binding f.readAct x) = some (.owned v') := by
      rcases back.2 _ there with same | ⟨owned, _⟩
      · exact ⟨v, same⟩
      · exact owned
    refine ⟨.inl ⟨own, v', at'⟩, fun held eq => ?_⟩
    obtain rfl := Option.some.inj (at'.symm.trans eq)
    exact True.intro
  · have at' : t.store.root? (.binding f.readAct x) = some held := by
      rcases back.2 _ there with same | ⟨_, v, eq⟩
      · exact same
      · obtain rfl := Option.some.inj eq
        have none' : (Held.owned v).targets = none := rfl
        rw [none'] at targets
        cases targets
    refine ⟨.inr ⟨ref, held, ts, at', targets, back.1 valid⟩, fun held' eq => ?_⟩
    obtain rfl := Option.some.inj (at'.symm.trans eq)
    exact counted (Place.binding f.readAct x) held there

/-- What chapter 7 judged a read by before the node's events, at the moment the
way to the arrival agrees with, the bindings of `ends` that the state `S` has no
more ended: the binding is declared as the read takes it, and stands. -/
theorem before_stands {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {t : MomentView} {ends : List Root}
    (moment : R.Moment src m prior s f t ends) (S : State (R.setting src)) {p : RPlace R.BodyTy} {mode : BindMode}
    {x : String} (listed : ReadBefore (R.bodies src) (w.nodeOf f.point) p (some mode)) (root : p.root = .binding x) :
    ∃ b : Body R.BodyTy, ((b.decl? x).map (·.2) = some mode ∧ p.steps = (if mode = .ref then [.deref] else []) ∧
        referentBinding x = none) ∧
      Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn S f.readAct ends), [], false⟩) b f.readAct x ∧
      ∀ held, t.store.root? (.binding f.readAct x) = some held → held.counted := by
  refine before_stands_at (w := w) (m := m) h.accepts ?_ h.countedAt
    S (moment_back h ex ready arrives moment S) listed root
  intro i j b node point body here
  obtain ⟨st, running⟩ : ∃ st, RunningFrame (R.started src start received) env m s st f := by
    obtain ⟨live, st, found, _, pend, mode, rest⟩ := ready
    exact ⟨st, h.reaches, live, found, pend, mode, rest⟩
  -- The frame agrees with the state of the node it stands at, whose row is not executed yet.
  obtain ⟨fn, k, b', a, point', body', state, _⟩ : ∃ fn j b a, w.nodeOf f.point = some (fn, j) ∧
      (R.bodies src)[fn]? = some b ∧ (w.realized src env start received).stateAt fn j = some a ∧ True := by
    obtain ⟨live, found, pend, mode, callers, frames⟩ := running.2
    have all := h.run.agree.2 live s st found
    rw [Strand.awaited_run mode, pend, frames] at all
    obtain ⟨⟨fn, j, b, a, point, body, state, _⟩, _⟩ := all
    exact ⟨fn, j, b, a, point, body, state, trivial⟩
  have same : some (i, j) = some (fn, k) := point.symm.trans point'
  cases same
  obtain rfl : b = b' := Option.some.inj (body.symm.trans body')
  have at_ : nodeAt? (R.cells src) (R.bodies src) (R.answers src) i j =
      some (ctxAt (R.cells src) (R.answers src i) b j, a, node) := by
    have ins := Realized.ins_of_stateAt (R := w.realized src env start received) body' state
    change (analyzeBody (R.cells src) (R.answers src i) b).pass.ins[j]? = some (some a) at ins
    simp [nodeAt?, body, ins, here, ctxAt]
  refine ⟨a, at_, fun y usable => ?_⟩
  rw [Others.read_ready h ready]
  exact stands_ready (R := (w.realized src env start received).run) h.run (Realized.run_running.mpr running) point' body' state usable

/-! ## The arrival's root -/

/-- A run that stands at a point and takes all the acts of one of its transfers:
the state they give is well formed and covers the arrival. With TypesReferents, each reference
root whose places are known there refers to values of its type where its binding
is valid. -/
theorem acts_cover {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received)
    (covered : StepStaysCovered) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {p : SPt}
    {st : State (R.setting src)} {acts : List (Act (R.setting src))} {a a' : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} (traced : R.Traced src s act (m :: prior) p a inputs)
    (state : R.stateAt src p = some st) (transfer : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a a' inputs out) :
    (st.applyAll acts).WellFormed = true ∧ ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) a' v ∧
      (TypesReferents R src env start m prior → ∀ root ver q held ty rty, (root, ver) ∈ (st.applyAll acts).roots → a'.place root = some q →
        (R.setting src).refValid a'.history q.root = true →
        contentIn (evalAll (R.setting src) v (st.applyAll acts)) ver = some held →
        (st.applyAll acts).tyOf ver = some ty → (R.setting src).referent ty = some rty →
        (st.applyAll acts).placesKnown ver = true → ReferentThere (R.setting src) a'.store rty held) := by
  have whole : acts = acts ++ [] := (List.append_nil _).symm
  obtain ⟨wf, _, v, admits, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound (post := [])
    (by rw [← whole]; exact transfer) state (traced_run traced) taken
  refine ⟨wf, v, admits, covers, fun typed root ver q held ty rty mem place valid content is ref known => ?_⟩
  exact typed s act p a inputs ⟨a, traced, .inl rfl⟩ st acts acts [] transfer state whole a' out taken v admits
    covers root ver q held ty rty mem place valid content is ref known

/-- A root whose binding stands at the moment a way agrees with is live at the
arrival on the way. `T` is the state the root is read in, and `S` the state at
the arrival's point, which has the root too. -/
theorem root_live {T S : State (R.setting src)} (wfT : T.WellFormed = true) (wfS : S.WellFormed = true)
    (same : S.known = T.known) {a : ArrivalAt (R.setting src)} {v : SValuation}
    (covers : CoversUnder (R.setting src) T a v)
    {through : Bool} (refers : through = true → ∀ root ver q held ty rty, (root, ver) ∈ T.roots → a.place root = some q →
      (R.setting src).refValid a.history q.root = true → contentIn (evalAll (R.setting src) v T) ver = some held →
      T.tyOf ver = some ty → (R.setting src).referent ty = some rty → T.placesKnown ver = true →
      ReferentThere (R.setting src) a.store rty held)
    {act : ActId} {t : MomentView} {ends : List Root}
    (valid : Reader.bindingsPlaced S act a = true ∧ Reader.validAt S act t.trace ends a = true ∧
      Reader.holdsAt S t.store a = true)
    {x ver : String} {ty : (R.setting src).Ty} (root : T.rootVer x = some ver) (typed : T.tyOf ver = some ty)
    (known : through = true → ((R.setting src).referent ty).isSome = true → T.placesKnown ver = true)
    (plain : T.formal? x = none) (rootS : (S.rootVer x).isSome = true) {p : RPlace R.BodyTy} {b : Body R.BodyTy}
    {mode : BindMode} (is : T.modeOf x = some mode)
    (declared : (b.decl? x).map (·.2) = some mode ∧ p.steps = (if mode = .ref then [.deref] else []) ∧
      referentBinding x = none)
    (stands : Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn S act ends), [], false⟩) b act x)
    (counted : ∀ held, t.store.root? (.binding act x) = some held → held.counted)
    (steps : through = true → p.steps ≠ []) : RootLive (R.setting src) T a x through := by
  rw [modeOf_root root typed] at is
  obtain rfl := Option.some.inj is
  obtain ⟨mode, shape, own⟩ := declared
  obtain ⟨verS, rootS⟩ := Option.isSome_iff_exists.mp rootS
  have shown := shown_of_stands stands mode own rootS (plain_of_known wfT wfS same plain) valid.1 valid.2.1
    valid.2.2 counted
  have ref : ((if ((R.setting src).referent ty).isSome then BindMode.ref else .own) == .ref) =
      ((R.setting src).referent ty).isSome := by
    cases ((R.setting src).referent ty).isSome <;> rfl
  rw [ref] at shown
  refine rootLive_of_shown root typed shown (fun yes => ?_) fun yes held rty refers' there still => ?_
  · cases is : ((R.setting src).referent ty).isSome with
    | true => rfl
    | false =>
      rw [is] at shape
      exact absurd (by simpa using shape) (steps yes)
  · obtain ⟨q, place, content⟩ := agreed covers root plain
    obtain rfl : Place.binding act x = q := Option.some.inj (shown.1.symm.trans place)
    exact refers yes x ver _ held ty rty (StateProof.mem_of_lookup _ root) place still (content.symm.trans there) typed
      refers' (known yes (by rw [refers']; rfl))

end DescribeProof.RootsLive
end Kernel
