module

public import Whitefoot.DescribeProof.ReferencesSelect.JoinNames
public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-!
# Following the symbolic run of one activation (#2199)

Use the trace refinement of the run to retain the source of entry
arguments and the actual call that supplied each return. The extra
steps of the execution do not change the symbolic state.

The store can hold nothing, or a value of another type, where a parameter that ended
led, and one that is assigned another reference can be valid after that. So agreement
with the store is followed for the parameters that last (`Lasting`): valid, and never
assigned. `UnwrittenRuns` follows the entry contents of those the row does not write. Those valid at an arrival were valid at each
arrival before it (`Back`). A loop's header compares with the arrival that
entered it, which the run passed (`TracedOver`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId} {row : List RowEntry} {alive : String → Prop}

theorem decompose_step {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    {p q : SPt} {a b : ArrivalAt σ} {prior after : SValuation → Prop}
    (step : SymStep c derives p a prior q b after) :
    ∃ st acts mid out, stateAt c derives p = some st ∧ ActsTaken σ st acts a mid prior out ∧
      Arriving c derives p acts st mid out q b after := by
  cases step with
  | step _ _ _ _ _ _ _ _ into state taken => exact ⟨_, _, _, _, state, taken, .step into⟩
  | join _ j fork inputs i _ _ _ _ _ _ _ into input state taken =>
    exact ⟨_, _, _, _, state, taken, .join j fork inputs i into input⟩
  | headerEnter _ _ _ h _ _ _ _ _ into state taken =>
    exact ⟨_, _, _, _, state, taken, .headerEnter h into⟩
  | headerNext _ _ e _ eacts h _ est _ _ _ _ into next entering state taken =>
    exact ⟨_, _, _, _, state, taken, .headerNext e eacts h est into next entering⟩
  | invariant _ _ _ inv site _ _ _ _ _ into state taken =>
    exact ⟨_, _, _, _, state, taken, .invariant inv site into⟩

/-- Placement and source evidence at the start of a list of acts.
The ownership row belongs to this activation, including on return. -/
def ActsSupport {σ : StateSetting} (row : List RowEntry) (id : ActId)
    (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (prior : SValuation → Prop) : Prop :=
  Separate st a ∧ ∃ (α : Type) (body : Body α) (saved : Store), body.row = row ∧
    ParameterWritesApart saved body id ∧ EditsAt st acts a prior saved body id

theorem ActsSupport.apply {σ : StateSetting} {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (support : ActsSupport row id st acts a prior) (laws : StateLaws σ)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out) (start : ValuesUnder row alive st a prior) :
    ValuesUnder row alive (st.applyAll acts) b out := by
  obtain ⟨sep, _, body, saved, rfl, apart, edits⟩ := support
  exact values_acts laws sep apart taken well formed start edits

/-- The reference a parameter's binding holds is valid. -/
def Unended {σ : StateSetting} (a : ArrivalAt σ) (d : FormalReads) : Prop :=
  (a.place d.parameter).any (fun q => σ.refValid a.history q.root) = true

/-- Of the parameters used, those valid at `b` were valid at `a`. One the
function rebinds is no such parameter: its new reference can be valid where the
old one ended. -/
def Back {σ : StateSetting} (known : List (String × FormalReads)) (used : String → Prop) (a b : ArrivalAt σ) : Prop :=
  ∀ r d, used r → known.lookup r = some d → Unended b d → Unended a d

/-- Each parameter followed is one the function never assigns, and is valid. -/
def Lasting {σ : StateSetting} (known : List (String × FormalReads)) (used alive : String → Prop)
    (a : ArrivalAt σ) : Prop :=
  ∀ r d, alive r → known.lookup r = some d → used r ∧ Unended a d

theorem Lasting.back {σ : StateSetting} {known : List (String × FormalReads)} {used : String → Prop}
    {a b : ArrivalAt σ} (lasts : Lasting known used alive b) (back : Back known used a b) :
    Lasting known used alive a :=
  fun r d live found => (lasts r d live found).imp_right fun ended => back r d (lasts r d live found).1 found ended

theorem Back.trans {σ : StateSetting} {known : List (String × FormalReads)} {used : String → Prop}
    {a b c : ArrivalAt σ} (first : Back known used a b) (second : Back known used b c) : Back known used a c :=
  fun r d uses found valid => first r d uses found (second r d uses found valid)

/-- One arrival of a run, with the machines it reads. -/
structure Passage (σ : StateSetting) where
  machines : List (Machine SourcePt)
  point : SPt
  arrival : ArrivalAt σ
  inputs : SValuation → Prop

/-- `Reader.Traced` with the arrivals the run passed, the newest first. -/
inductive TracedOver (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId) :
    List (Passage (R.setting src)) → List (Machine SourcePt) → SPt → ArrivalAt (R.setting src) →
      (SValuation → Prop) → Prop
  | entry (ms : List (Machine SourcePt)) (p : SPt) (sig : EntrySig (R.setting src)) (a : ArrivalAt (R.setting src)) :
      SymCode.into (R.symbolic src) p = .entry sig → EntryArrival (R.setting src) sig a → R.AtMachine src ms act a →
      R.BeginsAt src s act ms p a → TracedOver R src s act [⟨ms, p, a, fun _ => True⟩] ms p a (fun _ => True)
  | along (L : List (Passage (R.setting src))) (ms : List (Machine SourcePt)) (p q : SPt)
      (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop) :
      TracedOver R src s act L ms p a before → SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.Run src q b after → TracedOver R src s act (⟨ms, q, b, after⟩ :: L) ms q b after
  | returned (L : List (Passage (R.setting src))) (ms : List (Machine SourcePt)) (p q : SPt)
      (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop) (a1 : ArrivalAt (R.setting src))
      (args : SValuation → Prop) (a2 : ArrivalAt (R.setting src)) :
      TracedOver R src s act L ms p a before →
      SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
      R.CallEnded src s act ms p q a a1 args a2 → TracedOver R src s act (⟨ms, q, b, after⟩ :: L) ms q b after
  | later (L : List (Passage (R.setting src))) (m : Machine SourcePt) (ms : List (Machine SourcePt)) (p : SPt)
      (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      TracedOver R src s act L ms p a inputs →
      TracedOver R src s act (⟨m :: ms, p, a, inputs⟩ :: L) (m :: ms) p a inputs
  | settles (L : List (Passage (R.setting src))) (m : Machine SourcePt) (prior : List (Machine SourcePt))
      (f : Frame SourcePt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop) :
      TracedOver R src s act L (m :: prior) (SPt.of f.point) a inputs → Ready m s f ∨ Reader.WaitsAtGuard m s f →
      f.readAct = act →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs a (R.reading src m prior s f) →
      R.ValidFrom src act (SPt.of f.point) a (R.reading src m prior s f) →
      (R.reading src m prior s f).took = a.took →
      TracedOver R src s act (⟨m :: prior, SPt.of f.point, R.reading src m prior s f, inputs⟩ :: L) (m :: prior)
        (SPt.of f.point) (R.reading src m prior s f) inputs

section Over

variable {L : List (Passage (R.setting src))} {ms : List (Machine SourcePt)} {p : SPt}
  {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop}

theorem TracedOver.traced (over : TracedOver R src s id L ms p a prior) : R.Traced src s id ms p a prior := by
  induction over with
  | entry ms p sig a into arrival at_ begins => exact .entry ms p sig a into arrival at_ begins
  | along _ ms p q a b before after _ step run ih => exact .along ms p q a b before after ih step run
  | returned _ ms p q a b before after a1 args a2 _ back ended ih =>
    exact .returned ms p q a b before after a1 args a2 ih back ended
  | later _ m ms p a inputs _ ih => exact .later m ms p a inputs ih
  | settles _ m prior f a inputs _ ready act settle valid took ih =>
    exact .settles m prior f a inputs ih ready act settle valid took

theorem traced_over (trace : R.Traced src s id ms p a prior) : ∃ L, TracedOver R src s id L ms p a prior := by
  induction trace with
  | entry ms p sig a into arrival at_ begins => exact ⟨_, .entry ms p sig a into arrival at_ begins⟩
  | along ms p q a b before after _ step run ih =>
    obtain ⟨L, over⟩ := ih
    exact ⟨_, .along L ms p q a b before after over step run⟩
  | returned ms p q a b before after a1 args a2 _ back ended ih =>
    obtain ⟨L, over⟩ := ih
    exact ⟨_, .returned L ms p q a b before after a1 args a2 over back ended⟩
  | later m ms p a inputs _ ih =>
    obtain ⟨L, over⟩ := ih
    exact ⟨_, .later L m ms p a inputs over⟩
  | settles m prior f a inputs _ ready act settle valid took ih =>
    obtain ⟨L, over⟩ := ih
    exact ⟨_, .settles L m prior f a inputs over ready act settle valid took⟩

theorem TracedOver.newest (over : TracedOver R src s id L ms p a prior) : ⟨ms, p, a, prior⟩ ∈ L := by
  cases over <;> exact List.mem_cons_self

end Over

theorem arriving_given {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p q : SPt}
    {acts : List (Act σ)} {st : State σ} {mid b : ArrivalAt σ} {out after : SValuation → Prop}
    (goes : Arriving c derives p acts st mid out q b after) (some_ : ∃ v, after v) : ∃ v, out v := by
  obtain ⟨v, given⟩ := some_
  cases goes with
  | step => exact ⟨v, given⟩
  | join =>
    obtain ⟨u, hu, _⟩ := given
    exact ⟨u, hu⟩
  | headerEnter =>
    obtain ⟨u, hu, _⟩ := given
    exact ⟨u, hu⟩
  | headerNext =>
    obtain ⟨u, hu, _⟩ := given
    exact ⟨u, hu⟩
  | invariant =>
    obtain ⟨u, hu, _⟩ := given
    exact ⟨u, hu⟩

/-- A run at the end of a loop's row passed the arrival that entered the loop:
the acts of the entering edge were taken from it, the values they gave are the
ones the later arrival still has, and no parameter became valid since. -/
def PassedEntry {σ : StateSetting} (known : List (String × FormalReads)) (used : String → Prop) (L : List (Passage σ))
    (e : SPt) (est : State σ) (eacts : List (Act σ)) (mid : ArrivalAt σ) (u : SValuation) : Prop :=
  ∃ ms a prior b out initial, ⟨ms, e, a, prior⟩ ∈ L ∧ ActsTaken σ est eacts a b prior out ∧ out initial ∧
    CoversUnder σ (est.applyAll eacts) b initial ∧ KeepsInputs (est.applyAll eacts) initial u ∧ Back known used b mid

/-- The arrival that entered the loop, among those the run passed, with the
contents of the parameters' versions there. The valuation `u` of the later
arrival still has the values the entering edge gave. -/
def EnteredWith {σ : StateSetting} (row : List RowEntry) (alive : String → Prop) (known : List (String × FormalReads))
    (used : String → Prop) (L : List (Passage σ)) (e : SPt) (est : State σ) (eacts : List (Act σ)) (mid : ArrivalAt σ)
    (u : SValuation) : Prop :=
  ∃ ms a prior b out initial, ⟨ms, e, a, prior⟩ ∈ L ∧ ActsTaken σ est eacts a b prior out ∧ out initial ∧
    Back known used b mid ∧ HeaderStart row alive (est.applyAll eacts) u b initial

/-- The local cases of the induction, at the points of the one function `fn`
the activation runs. The header takes the values after the incoming acts. A
return only needs the values before reading measures. -/
structure TraceCases (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String)
    (row : List RowEntry) (known : List (String × FormalReads)) (used : String → Prop)
    (history : List (Machine SourcePt)) : Prop where
  params : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ r d, st.formal? r = some d → ParameterRoot st d
  acts : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    (∃ v, out v) → ∀ q b after, Arriving (R.symbolic src) (R.derives src) p acts st mid out q b after →
    st.actsFormed acts = true ∧ ActsSupport row id st acts a prior ∧ Back known used a mid
  settled : ∀ ms p a prior b, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → b.place = a.place →
    R.ValidFrom src id p a b → Back known used a b
  header : ∀ L ms p a prior, ms <:+ history → TracedOver R src s id L ms p a prior → p.fn = fn →
    ∀ st, R.stateAt src p = some st → ∀ acts mid out, ActsTaken (R.setting src) st acts a mid prior out →
    ∀ q e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    R.stateAt src e = some est → ((e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) →
    ((p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → ∀ u, out u →
      CoversUnder (R.setting src) (st.applyAll acts) mid u → PassedEntry known used L e est eacts mid u) ∧
    ∀ alive, Lasting known used alive mid → ValuesUnder row alive (st.applyAll acts) mid out →
      ∀ u, out u → CoversUnder (R.setting src) (st.applyAll acts) mid u →
        ((p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → EnteredWith row alive known used L e est eacts mid u) →
        HeaderCuts row alive (est.applyAll eacts) (st.applyAll acts) h
          (nextStates (R.symbolic src) (R.derives src) q) mid u
  returned : ∀ ms p a prior, ms <:+ history → R.Traced src s id ms p a prior → p.fn = fn → ∀ q a1 args a2,
    R.CallEnded src s id ms p q a a1 args a2 →
    ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some st → ActsTaken (R.setting src) st pre a a1 prior args →
    ∀ params result view, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info v params) →
    ResultEntry (R.setting src) info result →
    PostconditionsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store view) →
    InvariantsAtReturn (R.setting src) info (returnFrame (R.setting src) params result a1.store a2.store view) →
    ∀ b after, ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
      (FromCall (st.applyAll pre) info a1 a2 result.held args) after → (∃ v, after v) →
    (ActsSupport row id st pre a prior ∧
      ActsSupport row id (callContinuation (R.setting src) (st.applyAll pre) info) post a2
        (FromCall (st.applyAll pre) info a1 a2 result.held args)) ∧ Back known used a b ∧
    ∀ alive, Lasting known used alive b → ValuesUnder row alive (st.applyAll pre) a1 args →
      ValuesUnder row alive (callContinuation (R.setting src) (st.applyAll pre) info) a2
        (FromCall (st.applyAll pre) info a1 a2 result.held args)

variable {fn : String} {ms history : List (Machine SourcePt)} {p : SPt} {a b : ArrivalAt (R.setting src)}
  {prior : SValuation → Prop} {known : List (String × FormalReads)} {used : String → Prop}

theorem TraceCases.carriedAt (cases_ : TraceCases R src s id fn row known used history) (laws : StateLaws (R.setting src))
    (states : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (witness : ∃ st v, R.stateAt src p = some st ∧ prior v ∧ CoversUnder (R.setting src) st a v)
    (sub : ms <:+ history) (earlier : R.Traced src s id ms p a prior) (name : p.fn = fn)
    (before : ValuesAt row alive (R.symbolic src) (R.derives src) p a prior)
    (settle : Settles (R.symbolic src) (R.derives src) p prior a b) (took : b.took = a.took) :
    ValuesAt row alive (R.symbolic src) (R.derives src) p b prior := by
  intro st state v given cover
  obtain ⟨T, u, found, hu, first⟩ := witness
  have eq := Option.some.inj (found.symm.trans state)
  subst T
  exact values_settled laws (states _ _ state) state (cases_.params _ _ _ _ sub earlier name st state)
    settle took ⟨u, hu, first⟩ (before st state) given cover

theorem TraceCases.carried (cases_ : TraceCases R src s id fn row known used history) (know : RunsKnown R src)
    (sub : ms <:+ history) (earlier : R.Traced src s id ms p a prior) (name : p.fn = fn)
    (before : ValuesAt row alive (R.symbolic src) (R.derives src) p a prior)
    (settle : Settles (R.symbolic src) (R.derives src) p prior a b) (took : b.took = a.took) :
    ValuesAt row alive (R.symbolic src) (R.derives src) p b prior :=
  cases_.carriedAt know.laws know.states (know.covered _ _ _ (traced_run earlier)) sub earlier name before settle took

/-- What the induction shows of each arrival a run passed. -/
structure Followed (R : Reader) (src : SourceProgram) (s : StrandId) (id : ActId) (fn : String) (row : List RowEntry)
    (known : List (String × FormalReads)) (used : String → Prop) (history : List (Machine SourcePt))
    (x : Passage (R.setting src)) : Prop where
  within : x.machines <:+ history
  traced : R.Traced src s id x.machines x.point x.arrival x.inputs
  name : x.point.fn = fn
  values : ∀ alive, Lasting known used alive x.arrival →
    ValuesAt row alive (R.symbolic src) (R.derives src) x.point x.arrival x.inputs

/-- Recover the entering valuation from the passage of this trace.
The current back edge need not have reached a covered header yet. -/
theorem TraceCases.enteredWith (cases_ : TraceCases R src s id fn row known used history)
    (laws : StateLaws (R.setting src)) (states : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    {L : List (Passage (R.setting src))}
    (all : ∀ x ∈ L, Followed R src s id fn row known used history x)
    {q e : SPt} {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) (enter : R.stateAt src e = some est)
    {mid : ArrivalAt (R.setting src)} {u : SValuation} (lasts : Lasting known used alive mid)
    (passedEntry : PassedEntry known used L e est eacts mid u) :
    EnteredWith row alive known used L e est eacts mid u := by
  obtain ⟨ms', a', prior', b', out', initial, passed, taken', given', cover', keeps, since⟩ :=
    passedEntry
  have F := all _ passed
  have lastsEntry := lasts.back since
  obtain ⟨formed', support', back'⟩ := cases_.acts _ _ _ _ F.within F.traced F.name est enter eacts b' out' taken'
    ⟨_, given'⟩ q _ _ (.headerEnter h into)
  exact ⟨ms', a', prior', b', out', initial, passed, taken', given', since, cover', keeps,
    support'.apply laws (states _ _ enter) formed' taken'
      (F.values alive (lastsEntry.back back') est enter) initial given' cover'⟩

theorem TraceCases.overLocal (cases_ : TraceCases R src s id fn row known used history) (laws : StateLaws (R.setting src))
    (states : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (reads : R.Reads src) (formedCode : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    {L : List (Passage (R.setting src))} (over : TracedOver R src s id L ms p a prior) :
    (∀ x ∈ L, R.Run src x.point x.arrival x.inputs →
      ∃ st v, R.stateAt src x.point = some st ∧ x.inputs v ∧ CoversUnder (R.setting src) st x.arrival v) →
    ms <:+ history → p.fn = fn → ∀ x ∈ L, Followed R src s id fn row known used history x := by
  induction over with
  | entry ms p sig a into arrival at_ begins =>
    intro _ sub name x mem
    obtain rfl := List.mem_singleton.1 mem
    refine ⟨sub, .entry ms p sig a into arrival at_ begins, name, fun alive _ st state v _ cover => ?_⟩
    have made := state_made formedCode.1 state
    dsimp only at made
    rw [into] at made
    simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
    subst st
    exact values_entry laws arrival (entry_state laws arrival.1) cover
  | along L ms p q a b prior after earlier step run ih =>
    intro witnesses sub name x mem
    have before := (ReferencesSelect.step_fn reads step).trans name
    have all := ih (fun x hx => witnesses x (List.mem_cons_of_mem _ hx)) sub before
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    have trace := earlier.traced
    refine ⟨sub, .along ms p q a b prior after trace step run, name, fun alive lasts => ?_⟩
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose_step step
    obtain ⟨_, w, _, given, _⟩ := witnesses _ List.mem_cons_self run
    obtain ⟨formed, support, back⟩ :=
      cases_.acts _ _ _ _ sub trace before st state acts mid out taken (arriving_given goes ⟨w, given⟩) q b after goes
    have lastsMid : Lasting known used alive mid := by cases goes <;> exact lasts
    have acted := support.apply laws (states _ _ state) formed taken
      ((all _ earlier.newest).values alive (lastsMid.back back) st state)
    intro T dest
    refine values_step laws formedCode states state goes acted ?_ T dest
    intro e eacts h est into enter edge
    obtain ⟨entered, facts⟩ := cases_.header _ _ _ _ _ sub earlier before st state acts mid out taken q e eacts h est
      into enter edge
    have passed : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → ∀ u, out u →
        CoversUnder (R.setting src) (st.applyAll acts) mid u →
        EnteredWith row alive known used L e est eacts mid u := by
      intro next u hu cover
      exact cases_.enteredWith laws states all into enter lastsMid (entered next u hu cover)
    refine header_at_transfer laws formedCode states dest into state enter edge acted
      ⟨fun _ u hu cover => ?_, fun u hu cover => facts alive lastsMid acted u hu cover fun next => passed next u hu cover⟩
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans state
      exact ⟨mid, u, cover, fun _ _ => rfl, acted u hu cover⟩
    · obtain ⟨_, _, _, b', _, initial, _, _, _, _, begun⟩ := passed next u hu cover
      exact ⟨b', initial, begun⟩
  | returned L ms p q a b prior after a1 args a2 earlier back ended ih =>
    intro witnesses sub name x mem
    have before := (ReferencesSelect.return_fn reads back).trans name
    have all := ih (fun x hx => witnesses x (List.mem_cons_of_mem _ hx)) sub before
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    have trace := earlier.traced
    refine ⟨sub, .returned ms p q a b prior after a1 args a2 trace back ended, name, fun alive lasts => ?_⟩
    intro T state w given cover
    dsimp only at state given cover ⊢
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (state_made formedCode.1 state)
    obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts formedCode state
    subst eq
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result view into at_ taken ret entry posts invs rest =>
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      have grown := acts_wellFormed laws (states _ _ at_) formed.1.1
      have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown formed.1.2).2
      have wf := acts_wellFormed laws called formed.2
      obtain ⟨⟨first, continuation⟩, since, call⟩ := cases_.returned _ _ _ _ sub trace before _ _ _ _ ended pre post info
        st into at_ taken params result view ret entry posts invs _ _ rest ⟨w, given⟩
      have argsHeld := first.apply laws (states _ _ at_) formed.1.1 taken
        ((all _ earlier.newest).values alive (lasts.back since) st at_)
      have values := continuation.apply laws called formed.2 rest (call alive lasts argsHeld)
      exact (values w given (covers_down laws wf cover)).measures laws wf
  | later L m ms p a inputs earlier ih =>
    intro witnesses sub name x mem
    have all := ih (fun x hx => witnesses x (List.mem_cons_of_mem _ hx)) ((List.suffix_cons _ _).trans sub) name
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨sub, .later m ms p a inputs earlier.traced, name, (all _ earlier.newest).values⟩
    · exact all x mem
  | settles L m prior f a inputs earlier ready act settle valid took ih =>
    intro witnesses sub name x mem
    have all := ih (fun x hx => witnesses x (List.mem_cons_of_mem _ hx)) sub name
    rcases List.mem_cons.1 mem with rfl | mem
    case inr => exact all x mem
    refine ⟨sub, .settles m prior f a inputs earlier.traced ready act settle valid took, name, fun alive lasts => ?_⟩
    have witness := witnesses ⟨m :: prior, SPt.of f.point, a, inputs⟩
      (List.mem_cons_of_mem _ earlier.newest) (traced_run earlier.traced)
    exact cases_.carriedAt laws states witness sub earlier.traced name ((all _ earlier.newest).values alive
      (lasts.back (cases_.settled _ _ _ _ _ sub earlier.traced name settle.2.1 valid))) settle took

theorem TraceCases.over (cases_ : TraceCases R src s id fn row known used history) (know : RunsKnown R src)
    {L : List (Passage (R.setting src))} (over : TracedOver R src s id L ms p a prior) :
    ms <:+ history → p.fn = fn → ∀ x ∈ L, Followed R src s id fn row known used history x :=
  cases_.overLocal know.laws know.states know.reads know.formed over (fun _ _ => know.covered _ _ _)

theorem TraceCases.traced (cases_ : TraceCases R src s id fn row known used history) (know : RunsKnown R src)
    (trace : R.Traced src s id ms p a prior) (sub : ms <:+ history) (name : p.fn = fn)
    (lasts : Lasting known used alive a) : ValuesAt row alive (R.symbolic src) (R.derives src) p a prior := by
  obtain ⟨L, over⟩ := traced_over trace
  exact (cases_.over know over sub name _ over.newest).values alive lasts

theorem TraceCases.standing (cases_ : TraceCases R src s id fn row known used history) (know : RunsKnown R src)
    {m : Machine SourcePt} (sub : m :: ms <:+ history) (standing : R.Standing src m ms s id p a prior)
    (name : p.fn = fn) (lasts : Lasting known used alive a) :
    ValuesAt row alive (R.symbolic src) (R.derives src) p a prior := by
  obtain ⟨_, trace, rfl | ⟨_, _, _, _, took, settle, valid⟩⟩ := standing
  · exact cases_.traced know trace sub name lasts
  · exact cases_.carried know sub trace name (cases_.traced know trace sub name
      (lasts.back (cases_.settled _ _ _ _ _ sub trace name settle.2.1 valid))) settle took

end Kernel.ReferentVersions
