import Whitefoot.DescribeProof.ClauseReads.ParameterNames
import Whitefoot.DescribeProof.KnownReferents.Proved
import Whitefoot.DescribeProof.ReferentVersions.Trace
import Whitefoot.DescribeProof.ReferentVersions.InPlace

/-!
# The two origins of a parameter read (#2199)

A transfer at the caller's point can also begin at the continuation of
an operation evaluated by that row. The full argument list and the
prefix of the remaining acts are separate transfers. Only the former
must be taken in full.
-/

namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

theorem ActsSupport.prefixOf {σ : StateSetting} {row : List RowEntry} {id : ActId}
    {st : State σ} {a : ArrivalAt σ} {inputs : SValuation → Prop} {pre post : List (Act σ)}
    (all : ActsSupport row id st (pre ++ post) a inputs) : ActsSupport row id st pre a inputs := by
  obtain ⟨sep, α, body, saved, eq, apart, edits⟩ := all
  refine ⟨sep, α, body, saved, eq, apart, ?_⟩
  intro before act after split
  exact edits before act (after ++ post) (by rw [split, List.append_assoc, List.cons_append])

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {id : ActId} {row : List RowEntry} {alive : String → Prop} {p : SPt} {st : State (R.setting src)}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

/-- The origin records which activation supplies the row. -/
def Origin (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (id : ActId) (p : SPt) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) : Prop :=
  (R.stateAt src p = some st ∧ R.Standing src m prior s id p a inputs) ∨
  ∃ f : Frame SourcePt, f.readAct = id ∧ SPt.of f.point = p ∧ EdgeFrom R src m prior s f st a inputs

theorem origin_of_start (start : VersionStart R src m prior p st a inputs) :
    ∃ s id, Origin R src m prior s id p st a inputs := by
  rcases start with ⟨state, s, id, stands⟩ | ⟨s, f, point, edge⟩
  · exact ⟨s, id, .inl ⟨state, stands⟩⟩
  · exact ⟨s, f.readAct, .inr ⟨f, rfl, point, edge⟩⟩

open DescribeProof.KnownReferents

/-- Any holder fixed by the source suffices, including a copy whose
declaration is no longer at the point of use. -/
def UsedIn (R : Reader) (src : SourceProgram) (fn : String) (r : String) : Prop :=
  ∃ f ∈ (R.source src).fns, fn = f.name ∧ ∃ holder, Points f holder r

def SourceUse (R : Reader) (src : SourceProgram) (p : SPt) (r : String) : Prop :=
  UsedIn R src p.fn r

/-- The path and run flag change along a chain of borrows, but the
root comes from a binding in scope or a fixed reference. This also
covers a payload added by an arm and a slice of a previous range. -/
theorem destination_within (fn : SourceFn) : ∀ n, n ≤ (fnPositions fn).length + 1 →
    ∀ pos holder rp, referentWithin fn (fnPositions fn) n pos holder = some rp →
      Destination fn rp.root := by
  intro n
  induction n with
  | zero => intro _ pos holder rp h; unfold referentWithin at h; cases h
  | succ n ih =>
    intro le pos holder rp found
    have whole := origin_within fn le pos holder rp found
    rw [referentWithin] at found
    obtain ⟨_, found⟩ := RootTypes.guarded found
    split at found
    · cases found
      exact (whole rfl rfl).2
    · obtain ⟨⟨q, p, payload⟩, source, found⟩ := Option.bind_eq_some_iff.1 found
      have here := (RootTypes.source_of source).1
      dsimp only at found
      split at found
      · next y steps hk =>
        obtain ⟨b, hb, found⟩ := Option.bind_eq_some_iff.1 found
        have localRoot := RootTypes.scope_root here hb
        cases steps with
        | nil =>
          obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
          cases start
          obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
          cases found
          exact .inl localRoot
        | cons a rest =>
          dsimp only at found
          split at found
          · obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            obtain ⟨above, earlier, eq⟩ := Option.map_eq_some_iff.1 start
            cases eq
            obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            exact ih (Nat.le_trans (Nat.le_succ n) le) q b above earlier
          · obtain ⟨_, start, found⟩ := Option.bind_eq_some_iff.1 found
            cases start
            obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
            cases found
            exact .inl localRoot
      · cases found

/-- The source walk need only identify a destination. A bare binding
cannot be a formal root in the transfer's state. -/
def SourceDestination (R : Reader) (src : SourceProgram) (p : SPt) (r : String) : Prop :=
  ∃ fn ∈ (R.source src).fns, p.fn = fn.name ∧ Destination fn r

theorem destination_of_place {fn : SourceFn} (member : fn ∈ (R.source src).fns)
    (name : p.fn = fn.name) {pos : SPos} {holder : String} {rp : ReferentPlace}
    (found : referentPlaceAt fn pos holder = some rp) : SourceDestination R src p rp.root :=
  ⟨fn, member, name, destination_within fn _ (Nat.le_refl _) pos holder rp found⟩

theorem SourceDestination.use {r : String} {d : FormalReads} {pre post : List (Act (R.setting src))}
    (dest : SourceDestination R src p r) (know : RunsKnown R src) (accepts : R.Accepts src)
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (formal : (st.applyAll pre).formal? r = some d) : SourceUse R src p r := by
  obtain ⟨fn, member, name, bound | ⟨holder, _, point⟩⟩ := dest
  · obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts know.reads know.laws member
    have names := KnownReferents.known_param know.reads member entry (RootTypes.entry_formed placed entry)
    obtain ⟨wf, good⟩ := good_along (G := sourceFixes (R.stateParams src)) accepts know.reads know.laws
      (source_sound accepts know.reads know.laws) (source_walks R src accepts know.reads know.laws)
      member p st (pre ++ post) pre post listed name rfl
    rw [formal_known wf, good.known] at formal
    exact absurd (names _ (StateProof.mem_of_lookup _ formal)).2
      (RootTypes.binding_no_referent know.reads member bound d.parameter)
  · exact ⟨fn, member, name, holder, point⟩

structure FixedUse (st : State (R.setting src)) (pre : List (Act (R.setting src)))
    (r : String) (d : FormalReads) : Prop where
  own : referentBinding d.parameter = none
  roots : ∀ before after, pre = before ++ after →
    (st.applyAll before).formal? r = some d ∧
    (st.applyAll before).rootVer d.parameter = some (entryVerName d.parameter) ∧
    (st.applyAll before).formal? d.parameter = none

theorem SourceUse.fixed {r : String} {d : FormalReads} {pre : List (Act (R.setting src))}
    (use : SourceUse R src p r) (know : RunsKnown R src)
    (accepts : R.Accepts src) {post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (formal : (st.applyAll pre).formal? r = some d) :
    FixedUse (R := R) (src := src) st pre r d := by
  obtain ⟨fn, member, name, holder, points⟩ := use
  have sound := source_sound accepts know.reads know.laws
  have along := good_along (G := sourceFixes (R.stateParams src)) accepts know.reads know.laws sound
    (source_walks R src accepts know.reads know.laws) member p st (pre ++ post)
  obtain ⟨wf, good⟩ := along pre post listed name rfl
  rw [formal_known wf, good.known] at formal
  have S := sound fn member
  have passed := S.passes holder r d points (StateProof.mem_of_lookup _ formal)
  refine ⟨ClauseReads.parameter_own know.reads member passed.1, ?_⟩
  intro before after eq
  obtain ⟨w, g⟩ := along before (after ++ post) listed name (by rw [eq, List.append_assoc])
  rw [formal_known w, formal_known w, g.known]
  refine ⟨formal, g.passed _ passed, ?_⟩
  cases found : (sourceFixes (R.stateParams src) fn).known.lookup d.parameter with
  | none => rfl
  | some other => exact absurd (S.whole _ passed) (S.apart _ (StateProof.mem_of_lookup _ found))

/-- Source evidence for the points of the run so far and for the acts of the
current row. A parameter that was rebound need not keep its entry version. -/
structure OriginCases (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop) : Prop where
  trace : TraceCases R src s id fn row known used (m :: prior)
  knows : ∀ p st pre post, p.fn = fn → (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ r, (st.applyAll pre).formal? r = known.lookup r
  edits : ∀ p st a inputs, Origin R src m prior s id p st a inputs → p.fn = fn → (∃ v, inputs v) →
    ∀ acts, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    ActsSupport row id st acts a inputs
  backs : ∀ p st a inputs, Origin R src m prior s id p st a inputs → p.fn = fn →
    ∀ pre post, (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    ∀ b out, ActsTaken (R.setting src) st pre a b inputs out → (∃ v, out v) → Back known used a b
  called : ∀ (f : Frame SourcePt) st a inputs, f.readAct = id → (SPt.of f.point).fn = fn →
    EdgeFrom R src m prior s f st a inputs → (∃ v, inputs v) → Back known used (R.reading src m prior s f) a

variable {known : List (String × FormalReads)} {used : String → Prop}

theorem OriginCases.start (cases_ : OriginCases R src m prior s id p.fn row known used)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p st a inputs)
    (some_ : ∃ v, inputs v) (lasts : Lasting known used alive a) :
    st.WellFormed = true ∧ ValuesUnder row alive st a inputs := by
  rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
  · exact ⟨know.states _ _ state, cases_.trace.standing know ⟨[], rfl⟩ stands rfl lasts st state⟩
  have began := lasts.back (cases_.called f st a inputs rfl rfl edge some_)
  constructor
  · cases edge with
    | point _ _ state _ => exact know.states _ _ state
    | called _ _ _ _ _ _ _ _ _ _ _ into state =>
      exact (call_continues know accepts into state).2.2.2.1
  intro w given cover
  refine at_origin (P := ValueAt (R.setting src) row alive) know accepts ?_ ?_ edge given cover
  · intro S held state stands
    exact cases_.trace.standing know ⟨[], rfl⟩ stands rfl began S state
  · intro S held state stands acts listed b out taken
    have ⟨_, traced, _⟩ := stands
    obtain ⟨_, _, _, given, _⟩ := know.covered _ _ _ (traced_run traced)
    have support := cases_.edits _ _ _ _ (.inl ⟨state, stands⟩) rfl ⟨_, given⟩ acts listed
    exact support.apply know.laws (know.states _ _ state)
      (transfers_formed R src accepts know.reads _ _ _ listed) taken
      (cases_.trace.standing know ⟨[], rfl⟩ stands rfl began S state)

/-- Recover the invariant at any covered prefix, including one before
a holder read. Identifying the capture with a place in the entry store
is only needed later when a consumer requests a direct walk. -/
theorem OriginCases.values (cases_ : OriginCases R src m prior s id p.fn row known used)
    (know : RunsKnown R src) (accepts : R.Accepts src) (origin : Origin R src m prior s id p st a inputs)
    {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    {b out} (taken : ActsTaken (R.setting src) st pre a b inputs out) (lasts : Lasting known used alive b) :
    ValuesUnder row alive (st.applyAll pre) b out := by
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  intro v given cover
  obtain ⟨⟨u, first, _⟩, _⟩ := FormsProof.acts_back taken ⟨v, given, cover⟩
  obtain ⟨well, initial⟩ := cases_.start know accepts origin ⟨u, first⟩
    (lasts.back (cases_.backs _ _ _ _ origin rfl pre post listed b out taken ⟨v, given⟩))
  have support := cases_.edits _ _ _ _ origin rfl ⟨u, first⟩ _ listed
  exact support.prefixOf.apply know.laws well formed.1 taken initial v given cover

/-- The parameters valid at a cut last until then. -/
theorem OriginCases.lasts (cases_ : OriginCases R src m prior s id p.fn row known used) (know : RunsKnown R src)
    (accepts : R.Accepts src) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (b : ArrivalAt (R.setting src)) :
    Lasting known used (fun r => formalValid (st.applyAll pre) b r = true) b := by
  intro r d valid _ found
  simp only [formalValid, (cases_.knows _ _ _ _ rfl listed r).trans found, Option.all_some] at valid
  exact valid

/-- The cases give each parameter's referent its content at every cut,
where nothing of it is walked too, as where the referent itself is borrowed. -/
theorem contents_from_origins (know : RunsKnown R src) (accepts : R.Accepts src)
    (localCases : ∀ s id p st a inputs, Origin R src m prior s id p st a inputs →
      ∃ row known used, OriginCases R src m prior s id p.fn row known used)
    (env : Env) (start : EntryStart) : ReferentContentsHeld R src env start m prior := by
  rintro p st a inputs from_ _ pre post listed rfl b out taken v given cover r formal valid
  obtain ⟨s, id, origin⟩ := origin_of_start from_
  obtain ⟨row, _, _, cases_⟩ := localCases _ _ _ _ _ _ origin
  exact (cases_.values know accepts origin listed taken (cases_.lasts listed b) v given cover).content know.laws cover
    formal valid

end Kernel.ReferentVersions
