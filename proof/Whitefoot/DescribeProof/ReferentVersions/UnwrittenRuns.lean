module

public import Whitefoot.DescribeProof.Expressions.PlacePremises
public import Whitefoot.DescribeProof.Expressions.RunSnapshots
public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.ReferentVersions.WrittenRows
public import Whitefoot.DescribeProof.SelectedVersions

/-!
# Entry contents along the run of an activation (#2272)

At every arrival of an activation, the version of a parameter its function's row
writes nothing of has what the parameter's referent held at the entry
(`unwritten_run`, `unwritten_cut`). A loop's back edge takes this from the
arrival that entered the loop, which the run passed. With the contents of the
written and the lasting parameters, each parameter's version at a cut has a
content of its type and its occupied slots there (`slice_version`), also after
the parameter ended or was given another reference. `versions_held` says it of the
cuts of a frame's edges, as the step for places takes it.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart

/-- At a covered cut, a parameter the row writes nothing of has its entry version,
since the capture of both is the same. A later reassignment of the parameter does
not change it. -/
theorem entry_version {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {row : List RowEntry} {r : String} {d : FormalReads}
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (saved : AtFormals st v (EntryContent σ row a.entry)) (formal : st.formal? r = some d)
    (clear : Unwritten row d) : EntryVersion st v r := by
  intro ver root
  obtain ⟨old, _, c, found, _, cap, holds⟩ := saved r d formal
  obtain rfl := Option.some.inj (found.symm.trans root)
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, _) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c', _, parts⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj (parts.capture.symm.trans cap)
  subst eq
  exact (holds clear).trans parts.snapshot.symm

/-- A parameter whose contents are not followed is one the row does not write. -/
theorem untracked_unwritten {row : List RowEntry} {alive : String → Prop} {r : String} {d : FormalReads}
    (none_ : ¬ Tracked row alive r d) : Unwritten row d :=
  fun _ mem cat param => none_ (tracked_row mem cat param)

/-- At a covered cut, a written parameter has its current value. For
any other parameter, the capture identifies the version with its entry
snapshot even if the parameter binding has since been reassigned. -/
theorem version_of_contents {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {row : List RowEntry} {alive : String → Prop} {r : String} {d : FormalReads}
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (values : AtFormals st v (ValueAt σ row alive a.store))
    (saved : AtFormals st v (EntryContent σ row a.entry))
    (formal : st.formal? r = some d) : SliceVersion st v r d := by
  by_cases tracked : Tracked row alive r d
  · exact .tracked laws cover values formal tracked
  obtain ⟨_, _, _, root, _⟩ := saved r d formal
  exact .of_entry laws cover formal root
    (entry_version laws cover saved formal (untracked_unwritten tracked) _ root)

/-- What is known of one arrival of a run: its entry store is `saved`, and there
the parameters the row does not write have their contents. -/
structure KeptEntry (R : Reader) (src : SourceProgram) (row : List RowEntry) (saved : Store)
    (x : Passage (R.setting src)) : Prop where
  entry : x.arrival.entry = saved
  values : ∀ st, R.stateAt src x.point = some st → ∀ v, x.inputs v → CoversUnder (R.setting src) st x.arrival v →
    AtFormals st v (EntryContent (R.setting src) row saved)

theorem ActsSupport.unwritten {σ : StateSetting} {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {row : List RowEntry} {id : ActId} {entry : Store}
    (support : ActsSupport row id st acts a prior) (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (taken : ActsTaken σ st acts a b prior out)
    (start : ∀ u, prior u → CoversUnder σ st a u → AtFormals st u (EntryContent σ row entry)) :
    ∀ v, out v → CoversUnder σ (st.applyAll acts) b v → AtFormals (st.applyAll acts) v (EntryContent σ row entry) := by
  obtain ⟨_, _, body, saved, rfl, _, edits⟩ := support
  exact unwritten_acts laws taken well formed start edits

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {g : SourceFn} {body : Body R.BodyTy}

private theorem none_last {σ : StateSetting} {known : List (String × FormalReads)} {used : String → Prop}
    {a : ArrivalAt σ} : Lasting known used (fun _ => False) a :=
  fun _ _ no => no.elim

section Local

variable (know : RunsKnown R src) (accepts : R.Accepts src)
  (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
  (entries : EntryRowsListed w src) {history : List (Machine SourcePt)}
  (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
  (steps : TraceCases R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) history)

include know steps

/-- The state a loop was entered from has the entry contents, at values that the
edge into the header keeps. On a back edge the run passed that arrival. -/
theorem entering_contents {L : List (Passage (R.setting src))} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (over : TracedOver R src s act L ms p a inputs)
    (within : ms <:+ history) (name : p.fn = g.name) {entry : Store}
    (all : ∀ x ∈ L, KeptEntry R src body.row entry x) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {acts : List (Act (R.setting src))} {mid : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st acts a mid inputs out)
    {q e : SPt} {eacts : List (Act (R.setting src))} {hd : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts hd) (enter : R.stateAt src e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    {u : SValuation} (given : out u) (cover : CoversUnder (R.setting src) (st.applyAll acts) mid u) :
    ∃ c z, c.entry = entry ∧ CoversUnder (R.setting src) (est.applyAll eacts) c z ∧
      KeepsInputs (est.applyAll eacts) z u ∧
      AtFormals (est.applyAll eacts) z (EntryContent (R.setting src) body.row entry) := by
  have here := all _ over.newest
  rcases edge with eq | next
  · cases eq
    cases enter.symm.trans state
    obtain ⟨formed, support, _⟩ := steps.acts _ _ _ _ within over.traced name st state acts mid out taken
      ⟨u, given⟩ q _ _ (.headerEnter hd into)
    exact ⟨mid, u, (unplaced_kept taken ⟨u, given⟩).2.1.trans here.entry, cover, fun _ _ => rfl,
      support.unwritten know.laws (know.states _ _ state) formed taken (here.values st state) u given cover⟩
  · obtain ⟨_, _, _, b, _, z, passed, taken', given', cover', keeps, _⟩ :=
      (steps.header _ _ _ _ _ within over name st state acts mid out taken q e eacts hd est into enter
        (.inr next)).1 next u given cover
    have F := steps.over know over within name _ passed
    obtain ⟨formed, support, _⟩ := steps.acts _ _ _ _ F.within F.traced F.name est enter eacts _ _ taken'
      ⟨_, given'⟩ q _ _ (.headerEnter hd into)
    exact ⟨b, z, (unplaced_kept taken' ⟨_, given'⟩).2.1.trans (all _ passed).entry, cover', keeps,
      support.unwritten know.laws (know.states _ _ enter) formed taken' ((all _ passed).values est enter) z
        given' cover'⟩

include accepts ends entries row hg

omit steps in
/-- A header gives no version to a parameter the row does not write. -/
theorem header_clear {p q e : SPt} (name : p.fn = g.name) {acts eacts : List (Act (R.setting src))} {hd : HeaderInfo}
    {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) q = .header e eacts hd)
    (enter : R.stateAt src e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    {c : ArrivalAt (R.setting src)} {z : SValuation} (cover : CoversUnder (R.setting src) (est.applyAll eacts) c z)
    {entry : Store} (contents : AtFormals (est.applyAll eacts) z (EntryContent (R.setting src) body.row entry))
    {r : String} {d : FormalReads} (formal : (est.applyAll eacts).formal? r = some d) (mem : r ∈ hd.overlayRoots) :
    ¬ Unwritten body.row d := by
  have from_ : e.fn = q.fn := ReferencesSelect.incoming_fn know.reads (by
    rw [into]
    exact List.mem_cons_self)
  have nameQ : q.fn = g.name := by
    rcases edge with eq | next
    · cases eq
      exact from_.symm.trans name
    · exact (ReferencesSelect.next_fn know.reads next).symm.trans name
  obtain ⟨_, _, _, root, _⟩ := contents r d formal
  exact row.header_written_of_regions accepts know.reads know.laws ends entries hg into nameQ (from_.trans nameQ)
    (goes_listed know.reads enter (Arriving.headerEnter (a' := c) (out := fun _ => True) hd into)) cover formal
    (by rw [root]; rfl) mem

/-- Every arrival a run passed has the entry contents of the unwritten parameters. -/
theorem unwritten_over_on
    (begins : ∀ ms p a inputs, ms <:+ history → R.Traced src s act ms p a inputs → p.fn = g.name →
      ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) history)
    (listed : CallRowsListed R src s act g.name body.row history) {L : List (Passage (R.setting src))} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (over : TracedOver R src s act L ms p a inputs) :
    ms <:+ history → p.fn = g.name → ∃ entry, ∀ x ∈ L, KeptEntry R src body.row entry x := by
  induction over with
  | entry ms p sig a into arrival at_ begins =>
    intro _ _
    refine ⟨a.entry, fun x mem => ?_⟩
    obtain rfl := List.mem_singleton.1 mem
    refine ⟨rfl, fun st state v _ cover => ?_⟩
    have made := FormsProof.state_made know.formed.1 state
    dsimp only at made
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    subst st
    exact entry_contents know.laws arrival (entry_state know.laws arrival.1) cover
  | along L ms p q a b first after earlier step run ih =>
    intro sub name
    have before := (ReferencesSelect.step_fn know.reads step).trans name
    obtain ⟨entry, all⟩ := ih sub before
    have trace := earlier.traced
    have here := all _ earlier.newest
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose_step step
    obtain ⟨_, z, _, given, _⟩ := know.covered _ _ _ run
    have some_ := arriving_given goes ⟨z, given⟩
    obtain ⟨formed, support, _⟩ := steps.acts _ _ _ _ sub trace before st state acts mid out taken some_ q b after goes
    have acted := support.unwritten know.laws (know.states _ _ state) formed taken (here.values st state)
    have arrived : b.entry = entry := by
      have moved : b.entry = mid.entry := by cases goes <;> rfl
      exact moved.trans ((unplaced_kept taken some_).2.1.trans here.entry)
    refine ⟨entry, fun x mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    refine ⟨arrived, fun T dest => ?_⟩
    have shapes := (steps.over know (.along L ms p q a b first after earlier step run) sub name _
      List.mem_cons_self).values _ none_last T dest
    refine formals_step (EntryContent (R.setting src) body.row entry) know.laws know.formed know.states state goes acted
      ?_ T dest
    intro e eacts hd est into enter edge made same from_ v given cover
    have eq := Option.some.inj (dest.symm.trans made)
    subst eq
    have shape := shapes v (by rw [from_]; exact given) (by rw [same]; exact cover)
    obtain ⟨entering, headed⟩ := header_entered know.laws know.formed know.states dest into enter
    obtain ⟨u, hu, cov, keeps, _⟩ := given
    obtain ⟨c, z, _, coverE, keepsE, contents⟩ := entering_contents know steps
      earlier sub before all state taken into enter edge hu cov
    exact header_unwritten _ know.laws entering headed shape contents
      (fun n mem => (keepsE n mem).trans (keeps n mem)) fun r d formal mem =>
        header_clear know accepts ends entries row hg before into enter edge coverE contents formal mem
  | returned L ms p q a b first after a1 args a2 earlier back ended ih =>
    intro sub name
    have before := (ReferencesSelect.return_fn know.reads back).trans name
    obtain ⟨entry, all⟩ := ih sub before
    have trace := earlier.traced
    have here := all _ earlier.newest
    obtain ⟨_, z, _, some_, _⟩ :=
      know.covered _ _ _ (traced_run (.returned ms p q a b first after a1 args a2 trace back ended))
    refine ⟨entry, fun x mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result view into at_ taken ret arrives posts invs rest =>
      obtain ⟨given, moved, _⟩ := unplaced_kept rest ⟨z, some_⟩
      obtain ⟨_, ⟨v0, held, cov, _⟩, _⟩ := given
      have arrived : b.entry = entry :=
        moved.trans ((ret v0 held cov).1.1.1.trans ((unplaced_kept taken ⟨v0, held⟩).2.1.trans here.entry))
      refine ⟨arrived, fun T state v given cover => ?_⟩
      dsimp only at state given cover
      obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made know.formed.1 state)
      obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts know.formed state
      subst eq
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      have grown := FormsProof.acts_wellFormed know.laws (know.states _ _ at_) formed.1.1
      have called := ((transfersExtend _ (R.derives src) know.laws).2.2.2.2.1 _ info grown formed.1.2).2
      have wf := FormsProof.acts_wellFormed know.laws called formed.2
      obtain ⟨⟨support, continuation⟩, _, _⟩ := steps.returned _ _ _ _ sub trace before _ _ _ _ ended pre post info
        st into at_ taken params result view ret arrives posts invs _ _ rest ⟨v, given⟩
      have values := support.apply know.laws (know.states _ _ at_) formed.1.1 taken
        ((steps.over know earlier sub before _ earlier.newest).values _ none_last st at_)
      have contents := support.unwritten know.laws (know.states _ _ at_) formed.1.1 taken (here.values st at_)
      have back_ := call_unwritten know.laws grown formed.1.2 values contents
        (call_cuts_on know accepts ends entries row hg (begins _ _ _ _ sub trace before st at_) cuts trace sub
          before ended into at_ taken ret none_last values)
        (listed _ _ _ _ sub trace before _ _ _ _ ended pre post info st into at_)
      exact (continuation.unwritten know.laws called formed.2 rest (fun u hu cu =>
        back_ u hu (ExitProof.covers_history called cu view)) v given
        (FormsProof.covers_down know.laws wf cover)).measures know.laws wf
  | later L n ms p a inputs earlier ih =>
    intro sub name
    obtain ⟨entry, all⟩ := ih ((List.suffix_cons _ _).trans sub) name
    refine ⟨entry, fun x mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨(all _ earlier.newest).entry, (all _ earlier.newest).values⟩
    · exact all x mem
  | settles L n later f a inputs earlier ready own settle valid took ih =>
    intro sub name
    obtain ⟨entry, all⟩ := ih sub name
    have here := all _ earlier.newest
    refine ⟨entry, fun x mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    refine ⟨settle.1.trans here.entry, fun st state v given cover => ?_⟩
    obtain ⟨_, u, found, hu, first⟩ := know.covered _ _ _ (traced_run earlier.traced)
    cases found.symm.trans state
    exact here.values st state v given (covered_before know.laws (know.states _ _ state) first cover settle.1 settle.2.1
      took (steps.params _ _ _ _ sub earlier.traced name st state) (settle.2.2 st state u hu first))

/-- The versions a local invariant's clause selects have their types, at each
valuation of the edge that reaches it. -/
theorem invariant_selections
    (begins : ∀ ms p a inputs, ms <:+ history → R.Traced src s act ms p a inputs → p.fn = g.name →
      ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) history)
    (listed : CallRowsListed R src s act g.name body.row history) {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ history) (name : p.fn = g.name) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {acts : List (Act (R.setting src))} {mid : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st acts a mid inputs out)
    {q : SPt} {inv : LocalInvariant} {site : String}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (alive : String → Prop)
    {u : SValuation} (given : out u) (cover : CoversUnder (R.setting src) (st.applyAll acts) mid u) (x : String) :
    SelectionTyped body.row alive (st.applyAll acts) u x := by
  obtain ⟨L, over⟩ := traced_over trace
  obtain ⟨entry, all⟩ := unwritten_over_on know accepts ends entries row hg steps begins cuts listed over within name
  have here := all _ over.newest
  obtain ⟨formed, support, _⟩ := steps.acts _ _ _ _ within trace name st state acts mid out taken
    ⟨u, given⟩ q _ _ (.invariant inv site into)
  have acted := support.unwritten know.laws (know.states _ _ state) formed taken (here.values st state) u given cover
  have same : mid.entry = entry := (unplaced_kept taken ⟨u, given⟩).2.1.trans here.entry
  rw [← same] at acted
  intro r d _ formal _
  by_cases tracked : Tracked body.row alive r d
  · exact .inl tracked
  · exact .inr (entry_version know.laws cover acted formal (untracked_unwritten tracked))

/-- The same at either edge into a loop's header. -/
theorem header_selections
    (begins : ∀ ms p a inputs, ms <:+ history → R.Traced src s act ms p a inputs → p.fn = g.name →
      ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a)
    (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) history)
    (listed : CallRowsListed R src s act g.name body.row history) {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (within : ms <:+ history) (name : p.fn = g.name) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {acts : List (Act (R.setting src))} {mid : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st acts a mid inputs out)
    {q e : SPt} {eacts : List (Act (R.setting src))} {hd : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts hd) (enter : R.stateAt src e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (alive : String → Prop)
    (T : State (R.setting src)) {u : SValuation} (given : out u)
    (cover : CoversUnder (R.setting src) (st.applyAll acts) mid u) (x : String) :
    HeaderSelection body.row alive (est.applyAll eacts) T hd u x := by
  obtain ⟨L, over⟩ := traced_over trace
  obtain ⟨entry, all⟩ := unwritten_over_on know accepts ends entries row hg steps begins cuts listed over within name
  obtain ⟨c, z, same, coverE, keepsE, contents⟩ := entering_contents know steps
    over within name all state taken into enter edge given cover
  have wf := FormsProof.acts_wellFormed know.laws (know.states _ _ enter)
    (transfers_formed R src accepts know.reads _ _ _ (goes_listed know.reads enter
      (Arriving.headerEnter (a' := c) (out := fun _ => True) hd into)))
  intro r d _ formal _
  by_cases tracked : Tracked body.row alive r d
  · exact .inl tracked
  have clear := untracked_unwritten tracked
  refine .inr ⟨fun mem => header_clear know accepts ends entries row hg name into enter edge coverE contents
    formal mem clear, ?_⟩
  rw [← same] at contents
  exact (entry_version know.laws coverE contents formal clear).kept wf wf (fun _ mem => mem) keepsE formal rfl

end Local

section Runs

variable (h : DescribePremises w permits src env start received) (covered : RunsCovered)
  (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
  (filled : FilledAtSource R src env start received) (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns)
  (cuts : RunCuts R src s act g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior))

include h covered free so filled row hg cuts

/-- Every arrival a run passed has the entry contents of the unwritten parameters. -/
theorem unwritten_over {L : List (Passage (R.setting src))} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (over : TracedOver R src s act L ms p a inputs) :
    ms <:+ m :: prior → p.fn = g.name → ∃ entry, ∀ x ∈ L, KeptEntry R src body.row entry x := by
  refine unwritten_over_on (runsKnown covered acceptedCodeFormed h.static) h.accepts h.ends h.entries row hg
    (trace_cases h covered free so filled row hg cuts) ?_ cuts ?_ over
  · intro ms p a inputs within trace name
    obtain ⟨_, other, begins⟩ := traced_start h covered free so trace within hg name
    obtain rfl := row.unique other
    exact begins
  · intro ms p a prior_ within _ name q a1 args a2 ended pre post info st into state e mem t target d formal
    exact row.call_written h free so hg within name ended into state mem target formal

/-- The same at one arrival, with its own entry store. -/
theorem unwritten_run {ms : List (Machine SourcePt)} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs) (within : ms <:+ m :: prior)
    (name : p.fn = g.name) {st : State (R.setting src)} (state : R.stateAt src p = some st) {v : SValuation}
    (given : inputs v) (cover : CoversUnder (R.setting src) st a v) :
    AtFormals st v (EntryContent (R.setting src) body.row a.entry) := by
  obtain ⟨L, over⟩ := traced_over trace
  obtain ⟨_, all⟩ := unwritten_over h covered free so filled row hg cuts over within name
  have here := all _ over.newest
  have same := here.entry
  dsimp only at same
  rw [same]
  exact here.values st state v given cover

theorem unwritten_standing {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (stands : R.Standing src m prior s act p a inputs) (name : p.fn = g.name) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {v : SValuation} (given : inputs v)
    (cover : CoversUnder (R.setting src) st a v) :
    AtFormals st v (EntryContent (R.setting src) body.row a.entry) := by
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨a0, trace, moved⟩ := stands
  rcases moved with rfl | ⟨_, _, _, _, took, settle, _⟩
  · exact unwritten_run h covered free so filled row hg cuts trace (List.suffix_refl _) name state given cover
  · obtain ⟨_, u, found, hu, first⟩ := know.covered _ _ _ (traced_run trace)
    cases found.symm.trans state
    rw [settle.1]
    exact unwritten_run h covered free so filled row hg cuts trace (List.suffix_refl _) name state given
      (covered_before know.laws (know.states _ _ state) first cover settle.1 settle.2.1 took
        (fun r d => parameter_roots h.accepts h.reads h.laws state r d) (settle.2.2 st state u hu first))

/-- The same where a transfer's acts begin, after a call the row made in place
among the origins. -/
theorem unwritten_origin {p : SPt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop} (origin : Origin R src m prior s act p st a inputs) (name : p.fn = g.name)
    {v : SValuation} (given : inputs v) (cover : CoversUnder (R.setting src) st a v) :
    AtFormals st v (EntryContent (R.setting src) body.row a.entry) := by
  have know := runsKnown covered acceptedCodeFormed h.static
  rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
  · exact unwritten_standing h covered free so filled row hg cuts stands name state given cover
  cases edge with
  | point _ _ state stands =>
    exact unwritten_standing h covered free so filled row hg cuts stands name state given cover
  | called q before after info S held args a1 targs own result into state stands taken _ _ refs =>
    obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
    obtain ⟨⟨u, hu, cov, keeps⟩, _⟩ := given
    have entries := (unplaced_kept taken ⟨u, hu⟩).2.1
    show AtFormals _ v (EntryContent (R.setting src) body.row a1.entry)
    rw [entries]
    have ⟨_, trace, _⟩ := stands
    obtain ⟨_, _, _, some_, _⟩ := know.covered _ _ _ (traced_run trace)
    have support := origin_support h covered free so filled row (.inl ⟨state, stands⟩) ⟨_, some_⟩ hg name edge
    have acted := support.unwritten know.laws (know.states _ _ state) formed taken
      (fun _ hv cv => unwritten_standing h covered free so filled row hg cuts stands name state hv cv) u hu cov
    exact acted.in_place know.laws (FormsProof.acts_wellFormed know.laws (know.states _ _ state) formed) call refs keeps

/-- The same at every cut of a transfer. -/
theorem unwritten_cut {p : SPt} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} (origin : Origin R src m prior s act p st a inputs) (name : p.fn = g.name)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out) {v : SValuation} (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) :
    AtFormals (st.applyAll pre) v (EntryContent (R.setting src) body.row b.entry) := by
  obtain ⟨some_, entries, _⟩ := unplaced_kept taken ⟨v, given⟩
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨_, _, S⟩ := origin_start h covered free so origin some_ hg name
  rw [entries]
  exact (origin_support h covered free so filled row origin some_ hg name listed).prefixOf.unwritten h.laws
    S.wf.wellFormed formed.1 taken
    (fun _ hv cv => unwritten_origin h covered free so filled row hg cuts origin name hv cv) v given cover

/-- Each parameter's version at a cut has a content of its type and its occupied
slots there. The parameters the row writes and those a use finds valid have it
from the contents followed along the run, the others from the entry. -/
theorem slice_version {p : SPt} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} (origin : Origin R src m prior s act p st a inputs) (name : p.fn = g.name)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out) {v : SValuation} (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) {r : String} {d : FormalReads}
    (formal : (st.applyAll pre).formal? r = some d) : SliceVersion (st.applyAll pre) v r d := by
  have know := runsKnown covered acceptedCodeFormed h.static
  have cases_ : OriginCases R src m prior s act p.fn body.row (knownOf R src g) (UsedIn R src g.name) := by
    rw [name]
    exact cases_for_row h covered free so filled hg row cuts
  have values := cases_.values know h.accepts origin listed taken (cases_.lasts listed b) v given cover
  exact version_of_contents know.laws cover values
    (unwritten_cut h covered free so filled row hg cuts origin name listed taken given cover) formal

/-- So at each cut of the edges a frame of the activation is on, which is what a run formed
below a parameter asks (`DescribeProof.VersionsHeld`). -/
theorem versions_held {f : Frame SourcePt} (at_ : f.readAct = act) (name : (SPt.of f.point).fn = g.name) :
    VersionsHeld R src m prior s f := by
  intro acts st c out edge v holds covers r d formal
  obtain ⟨st0, a0, before, after, inputs, transfer, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at transfer
  exact slice_version h covered free so filled row hg cuts (.inr ⟨f, at_, rfl, origin⟩) name transfer taken holds covers
    formal

end Runs

end Kernel.ReferentVersions
