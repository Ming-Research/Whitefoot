module

public import Whitefoot.SafetyProof.EdgeFacts
public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.EdgeBegins

/-! # Window targets before a call

Every passage of the selected walk is still available at its last machine.
Extending by later machines preserves the original arrival and its input
predicate. The measured path provides one covered valuation at each such
passage. The formal comparison then applies to *every* compatible valuation.
-/

@[expose] public section


namespace Kernel.StateProof
open DescribeProof ReferentVersions PrefixInduction

variable {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId}
  {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop}

private theorem passages (walk : R.Walked src s id ms p a prior) :
    ∃ L, TracedOver R src s id L ms p a prior ∧
      ∀ x ∈ L, R.Walked src s id ms x.point x.arrival x.inputs := by
  induction walk with
  | entry ms p sig a into arrival at_ begins =>
    refine ⟨_, .entry ms p sig a into arrival at_ begins, ?_⟩
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact .entry ms p sig a into arrival at_ begins
  | edge m prev f p q a b before after old ready arrives act step way run ih =>
    obtain ⟨L, over, earlier⟩ := ih
    refine ⟨_, .along L _ p q a b before after over step run, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .edge m prev f p q a b before after old ready arrives act step way run
    · exact earlier x tail
  | returned ms p q a b before after a1 args a2 old back ended ih =>
    obtain ⟨L, over, earlier⟩ := ih
    refine ⟨_, .returned L ms p q a b before after a1 args a2 over back ended, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .returned ms p q a b before after a1 args a2 old back ended
    · exact earlier x tail
  | later m ms p a inputs old ih =>
    obtain ⟨L, over, earlier⟩ := ih
    refine ⟨_, .later L m ms p a inputs over, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .later m ms p a inputs old
    · exact .later m ms _ _ _ (earlier x tail)
  | settles m prev f a inputs old ready act settle valid took ih =>
    obtain ⟨L, over, earlier⟩ := ih
    refine ⟨_, .settles L m prev f a inputs over ready act settle valid took, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .settles m prev f a inputs old ready act settle valid took
    · exact earlier x tail

variable {track : ActId → FormalTracking} {start : EntryStart} {received : start.Formed} {env : Env}
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- The measured path supplies existence only. The formal facts use the
row selected for the function, independently of the path's tracking row. -/
private theorem values_of_paths {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    (walk : R.Walked src s id ms p a prior)
    (steps : TraceCases R src s id p.fn row known used ms)
    (paths : ∀ {q b cond}, R.Walked src s id ms q b cond →
      ∃ inside, StatePath (R.symbolic src) (R.derives src) (track id).row id ((track id).live b) inside q b cond) :
    ValuesAt row (fun _ => False) (R.symbolic src) (R.derives src) p a prior := by
  obtain ⟨L, over, selected⟩ := passages walk
  have code := rules.code sound
  have all := steps.overLocal rules.laws code.wellFormed rules.reads code.formed over
  refine (all ?_ (List.suffix_refl _) rfl _ over.newest).values _ (fun _ _ h => False.elim h)
  intro x mem _
  obtain ⟨_, path⟩ := paths (selected x mem)
  obtain ⟨st, v, record⟩ := path.record code
  exact ⟨st, v, record.lookup, record.measured.input, record.measured.covered⟩

theorem EdgeFacts.values {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs)
    (walk : R.Walked src s id (m :: xs) p a prior)
    (steps : TraceCases R src s id p.fn row known used (m :: xs)) :
    ValuesAt row (fun _ => False) (R.symbolic src) (R.derives src) p a prior := by
  exact values_of_paths (track := track) rules sound walk steps
    (fun w => EdgeFacts.path rules ex none_ past now w)

/-- All passages use the same tracking function on the selected history. -/
theorem EdgeFacts.valuesOn {row : List RowEntry} {known : List (String × FormalReads)} {used : String → Prop}
    (view : Machine SourcePt → Machine SourcePt) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (each : ∀ u ys, (u :: ys) <:+ m :: xs → ViewedEdges R src track view u ys)
    (walk : R.Walked src s id (view m :: xs.map view) p a prior)
    (steps : TraceCases R src s id p.fn row known used (view m :: xs.map view)) :
    ValuesAt row (fun _ => False) (R.symbolic src) (R.derives src) p a prior := by
  exact values_of_paths (track := track) rules sound walk steps
    (fun w => EdgeFacts.pathOn view rules ex none_ each w)

/-- The evaluated arguments already support every action before the call,
including direct writes, even when no return has been observed. -/
theorem argumentSupport {fn : SourceFn} {body : Body R.BodyTy}
    {g : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)} {known : List (String × FormalReads)}
    (rules : MeasureRules R src) (call : ArgumentsAt R src m xs s g q before info after st inputs a1 args)
    (hg : fn ∈ (R.source src).fns) (name : (SPt.of g.point).fn = fn.name)
    (startRow : RowStart known body g.readAct st (R.reading src m xs s g))
    (along : ∀ pre post, before = pre ++ post →
      (st.applyAll pre).known = known ∧ RowsSelected (R.setting src) (st.applyAll pre) body.row) :
    ActsSupport body.row g.readAct st before (R.reading src m xs s g) inputs := by
  obtain ⟨listed, formed, _⟩ := call_transfer rules.accepts rules.reads call.into call.state
  have operands := WaysKept.call_operands rules.reads call.into
  refine startRow.support rules.laws formed along ?_
  intro pre action post eq writes c d out taken x batch given fresh cover one
  subst before
  have mem : action ∈ pre ++ action :: post := List.mem_append_right _ List.mem_cons_self
  have names := listed_names rules.accepts rules.reads rules.laws hg name listed action mem
  cases action with
  | write root path wk ver =>
    exact ⟨names.2, write_beside rules.accepts rules.reads rules.laws hg name listed names.1⟩
  | through ref path wk ver => cases operands _ mem
  | _ => cases writes

#print axioms EdgeFacts.valuesOn
#print axioms argumentSupport

/-- Only the write branch of tracking is needed. In particular, a target
under a formal needs a cut even if the formal is no longer followed. -/
theorem argument_windows {w : Witness R} {permits : HostPermits} {fn : SourceFn} {body : Body R.BodyTy}
    {known : List (String × FormalReads)} {used : String → Prop}
    {g : Frame SourcePt} {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
    {a1 : ArrivalAt (R.setting src)}
    (rules : MeasureRules R src) (call : ArgumentsAt R src m xs s g q before info after st inputs a1 args)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs)
    (h : StaticPremises w permits src env start received)
    (row : FnRow R w src fn body) (hg : fn ∈ (R.source src).fns) (name : (SPt.of g.point).fn = fn.name)
    (steps : TraceCases R src s g.readAct (SPt.of g.point).fn body.row known used (m :: xs))
    (support : ActsSupport body.row g.readAct st before (R.reading src m xs s g) inputs) :
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ t ∈ (tableCall (st.applyAll before) info op).targets, ∀ p path,
        t.place v (evalAll (R.setting src) v (st.applyAll before)) = some (p, path) →
        (contentValue (evalAll (R.setting src) v (st.applyAll before)) t.before).bind (·.at? path) =
          ownedAt a1.store p := by
  have cuts := row.windowCuts h hg call.walked.traced name call.into call.state call.taken
  have mem := HeaderCounters.into_mem call.into fun e => by cases e
  have state : stateAt (R.symbolic src) (R.derives src) (SPt.of g.point) = some st := call.state
  have here := (acceptedCodeFormed R src rules.accepts rules.reads).2 q
    (RootsLive.listed_order rules.accepts rules.reads mem)
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [call.into, Bool.and_eq_true] at here
  have formed := here.2
  simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  have wf := Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws _ _ state
  have values := EdgeFacts.values rules sound ex none_ past now call.walked steps
  have held := support.apply rules.laws wf formed.1.1 call.taken (values st state)
  intro v given cover op table
  exact windows_before_of_cuts rules.laws (CallWrites.call_rooted formed.1.2) cover
    (held v given cover) (cuts v given cover) table

#print axioms argument_windows

end Kernel.StateProof
