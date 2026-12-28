import Whitefoot.DescribeProof.ClauseReads.RootsLeft
import Whitefoot.DescribeProof.GuardedStates
import Whitefoot.OwnProofs.WaitingCreate

/-!
# The state of a newly made shared object (#2011)

The acts listed at creation give the value the row passes to the machine.
Acceptance judged the carried clauses at that name. The machine installs
the value at the object's root and writes the handle to a separate binding
[SHARE-1, INV-2]. The constants the clauses read survive both writes.
-/

namespace Kernel.DescribeProof.CreatedStates

open ReadyArrivalsProof EndedStates Others FormsProof ObjectsMade GuardedStates

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {o : ObjId}

/-- The value installed by a creation, after the handle has been written. -/
theorem installed {C P Ty : Type} [Code C P] [DecidableEq Ty] {A : Realized C P Ty}
    {n n' : Machine P} {st : Strand P} {g : Frame P} {store : Store} {evs : List RowEvent} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place} {next : P}
    (step : A.run.StepFrom n s st n') (run : RunningFrame A.code A.env n s st g)
    (row : A.result n st g = .ok store evs (.create k walk v d next)) :
    n'.ended = none ∧
      n'.store.root? (k.root (g.origin, (n.counts g.origin).creations)) = some (.owned v) := by
  have runs := Realized.run_running.mpr run
  obtain ⟨name, _, _, _, rfl, _⟩ := WaitingCreate.destination step.1 runs row
  obtain ⟨_, fr⟩ := run.2.2.2.2.2
  have created := WaitingCreate.step_of step runs fr row
  refine ⟨created.live, ?_⟩
  have put := created.stored
  let id : ObjId := (g.origin, (n.counts g.origin).creations)
  have same : (store.setRoot (k.root id) (some (.owned v))).setRoot (.binding g.act name)
      (some (.owned (.handle id))) = n'.store := Option.some.inj put
  change n'.store.root? (k.root id) = _
  rw [← same, Store.root?_setRoot_ne _ _ _ _ (by cases k <;> intro e <;> cases e), Store.root?_setRoot_same]

/-- The check at a listed creation is made in the state after its argument's acts. -/
theorem judged {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (accepted : typeInvariantRejections c derives = []) {p : SPt} {acts : List (Act σ)} {x : String}
    {st : State σ} {ty : σ.Ty} (listed : (p, acts, x) ∈ c.objects) (at_ : stateAt c derives p = some st)
    (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty) :
    judgeCarried derives (st.applyAll acts) ty x = [] := by
  unfold typeInvariantRejections at accepted
  dsimp only at accepted
  have objects := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 accepted).1).2
  have one := List.flatMap_eq_nil_iff.1 objects _ listed
  dsimp only at one
  rw [at_] at one
  dsimp only at one
  rw [type] at one
  exact List.map_eq_nil_iff.1 one

/-- A step at which an object appears, with the row and frame at its point. -/
structure Birth (R : Reader) (src : SourceProgram) (env : Env) (m m' : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (o : ObjId) : Prop where
  step : stepBy (R.code src) env m s = some m'
  ready : Ready m s f
  absent : m.obj? o = none
  present : m'.obj? o ≠ none

theorem Birth.row (birth : Birth R src env m m' s f o) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    ∃ st store evs k walk v d next,
      RunningFrame (R.started src start received) env m s st f ∧
      execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store evs (.create k walk v d next) ∧
      o = (f.origin, (m.counts f.origin).creations) := by
  have step := (stepBy_started (R.started src start received) env m s).trans birth.step
  obtain ⟨s', eq, _, st, g, store, evs, k, walk, v, d, next, run, row, id⟩ :=
    first_step (R := w.realized src env start received) (from_ := .strand s)
      (Realized.run_realizes (member_free h) (codeRealizes h.accepts h.ownership free)) reach step birth.absent birth.present
  cases eq
  obtain ⟨_, y, look, _, _, _, _, frames⟩ := birth.ready
  obtain rfl := Option.some.inj (look.symm.trans run.2.2.1)
  obtain ⟨_, stack⟩ := run.2.2.2.2.2
  obtain rfl := (List.cons.inj (frames.symm.trans stack)).1
  exact ⟨y, store, evs, k, walk, v, d, next, run, row, id⟩

/-- At the machine just after creation the object has the type of the value
the state gave its name, and meets what the type carries. -/
theorem Birth.meets (birth : Birth R src env m m' s f o) (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior)) (expressions : ExpressionsTake R src env start m prior)
    {acts : List (Act (R.setting src))} {x : String} {st : State (R.setting src)} {ty : (R.setting src).Ty}
    (listed : (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects) (at_ : R.stateAt src (SPt.of f.point) = some st)
    (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty) :
    R.StateMeets src m' o ty := by
  have reach := newest_reached so.execution
  obtain ⟨strand, store, evs, k, walk, v, d, next, run, row, id⟩ := birth.row h free reach
  obtain ⟨y, fn, s0, st0, inputs, H⟩ := here_of h covered free so described birth.ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain h free (newest_reached so.execution) birth.ready) row)
  obtain rfl := Option.some.inj (H.at_.symm.trans run.2.2.1)
  obtain rfl := Option.some.inj (H.state.symm.trans at_)
  have step := (stepBy_started (R.started src start received) env m s).trans birth.step
  have from_ := RootsLive.step_from (R := w.realized src env start received) (fun _ => owned_reached h free)
    reach H.at_ step
  obtain ⟨live, root⟩ := installed from_ run row
  rw [← id] at root
  have registry := (counted h free (reach.tail (s := .strand s) step) live).registry
  refine fun _ => ⟨fun ob found shared _ => ?_, fun z there => ?_⟩
  · obtain rfl := registry.shared (k := k) (o := o) ⟨ob, found, shared⟩ root
    exact ⟨v, root⟩
  obtain rfl := registry.shared (o := o) (k := k) (registry.state .shared o (.owned z) there) root
  have get : m'.store.get? ⟨.state o, []⟩ = some (.owned v) := root
  cases get.symm.trans there
  obtain ⟨b, out, u, along, ⟨after, edge⟩, same, utype, typed, value⟩ :=
    ObjectRows.created_value H covered h.accepts h.reads h.laws h.sound h.validity expressions row listed
  obtain rfl := Option.some.inj (utype.symm.trans type)
  have formed := (RootTypes.formed_append (H.formed _ edge)).1
  obtain ⟨wf, folds, z, admits, covers⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound formed
    H.state (traced_run H.traced) along.taken
  have consts : ConstantsKept (R.setting src).toRelSetting b.store m.store := by
    intro c _ _ _
    rw [same]
    exact ConstantsKept.execRow_consts _ _ row c
  have stand : ∀ c, ((R.setting src).constant c).isSome = true →
      (b.store.get? ⟨.constant c, []⟩).isSome = true := by
    intro c hc
    obtain ⟨⟨t, k'⟩, hk⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨z, hz, _⟩ := (h.reads.constants c t k' hk).2
    change (b.store.root? (.constant c)).isSome = true
    rw [consts c t k' hk]
    exact Option.isSome_iff_exists.2 ⟨_, ClauseReads.constants_stand reach hz⟩
  have final : ConstantsKept (R.setting src).toRelSetting m.store m'.store :=
    constants_kept (R := R) (src := src) (received := received) reach (reach.tail (s := .strand s) step)
  refine ⟨typed, StateProof.invariantsMet_store (s := b.store) (history := R.history src m'.trace)
    (fun c t k' hk => (consts c t k' hk).trans (final c t k' hk)) ?_⟩
  refine ClauseReads.carried_met h.laws h.sound (fun c t k' hk => (h.reads.constants c t k' hk).1)
    wf covers folds stand (fun c t k' hk => (folds c t k' hk).1)
    (h.constantsSeen _ _ _ acts after edge rfl) ⟨value z admits covers, _, type, typed⟩ type (fun carries => ?_)
    (judged (EndedStates.types_judged h.accepts) listed at_ type) (R.history src m'.trace) (.state o)
  obtain ⟨none_, parts⟩ := h.reads.carriers _ carries
  refine ⟨none_, fun bits signed n eq => ?_⟩
  obtain ⟨_, _, _, shape⟩ := parts v (Bool.and_eq_true_iff.1 typed).2
  rw [eq] at shape
  cases shape

end Kernel.DescribeProof.CreatedStates
