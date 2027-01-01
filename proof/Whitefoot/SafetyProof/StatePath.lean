module

public import Whitefoot.DescribeProof.MeasuredTrace

/-! # Coverage and measure typing along a path of symbolic edges

`StatePath` lists the edges of one activation. Each edge carries only the
facts of that edge: the acts it took and what a loop's header or a call's
return reads. A path also names the loops it is inside, each with its last
visit to the header, so that a back edge finds the iteration before it. No edge
states that the state it reaches covers the arrival. `StatePath.record` folds the edges into
one valuation that covers the last arrival and types what its plain facts
measure. The code is any symbolic code of source points, so the same fold
serves a source program and a program whose machine code is a lowering. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions JoinStages

variable {σ : StateSetting}

/-- What the fold asks of the setting and of the symbolic code. None of it
speaks of an execution. -/
structure CodeRules (c : SrcCode σ) (derive : State σ → Obligation → Bool) : Prop where
  laws : StateLaws σ
  cells : SourceCells σ
  sources : MeasureSources σ
  theory : σ.theorySup = ObligationProblem.sup σ.toRelSetting
  sound : DerivesSound σ derive
  formed : CodeFormed σ c derive
  headers : HeadersAccepted σ c derive
  wellFormed : ∀ p s, stateAt c derive p = some s → s.WellFormed = true
  shape : ∀ q, TransferShape (SymCode.into c q)
  next : ∀ q, ∀ pair ∈ SymCode.nextInputs c q, ∀ act ∈ pair.2, EdgeShape act

/-- The states the back edges bring to a loop's header. -/
def headerInputs (c : SrcCode σ) (derive : State σ → Obligation → Bool) (q : SPt) : List (State σ) :=
  (SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derive p).map (·.applyAll acts)

/-- A visit to the header of a loop: the arrival, the condition on its raw
valuation, the state that entered the loop and the header itself. -/
structure Visit (σ : StateSetting) where
  point : SPt
  arrival : ArrivalAt σ
  last : SValuation → Prop
  enter : State σ
  info : HeaderInfo

/-- The loops an edge into the state `t` stays inside, among `inside`. The
state still has every node that the state which entered the loop had. -/
def StaysInside (inside kept : List (Visit σ)) (t : State σ) : Prop :=
  ∀ V ∈ kept, V ∈ inside ∧ ∀ n ∈ V.enter.nodes, n ∈ t.nodes

def HeaderTracks (row : List RowEntry) (alive : String → Prop) (derive : State σ → Obligation → Bool)
    (enter : State σ) (h : HeaderInfo) : Prop :=
  let t := headerValues σ derive enter h
  ClauseSelections t (HeaderInvariants.clauseNames h) (h.stated.flatMap Stated.readUses) (TracksSelection row alive t)

/-- What the store and the clauses give on entering a loop. -/
structure LoopEntered (row : List RowEntry) (alive : String → Prop) (derive : State σ → Obligation → Bool) (enter : State σ)
    (h : HeaderInfo) (nexts : List (State σ)) (a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  binder : BinderHolds σ h enter a false
  summary : ∀ u, out u → CoversUnder σ enter a u → SummaryInputs σ enter enter h u a
  ends : ReadsHeld σ enter a (enter.valueReads h.endpoints)
  batch : ReadsHeld σ (baseBatchState enter h) a ((baseBatchState enter h).readsFor h.stated)
  sources : ∀ u, out u → CoversUnder σ enter a u →
    ReadSources σ (baseBatchState enter h) u a (h.stated.flatMap Stated.readUses)
  available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter enter h a out)
  cuts : ∀ u, out u → CoversUnder σ enter a u → HeaderCuts row alive enter enter h nexts a u ∧
    HeaderTracks row alive derive enter h

/-- What a further iteration, whose last state is `s`, keeps of the arrival
`prev` at the header before it. -/
structure LoopRepeated (row : List RowEntry) (alive : String → Prop) (derive : State σ → Obligation → Bool) (enter s : State σ)
    (h : HeaderInfo) (nexts : List (State σ)) (prev a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
  unchanged : UnwrittenKept σ enter h prev a
  binder : BinderHolds σ h enter a true
  next : NextBinder enter h prev a
  took : TookKept enter prev a
  summary : ∀ u, out u → CoversUnder σ s a u → SummaryInputs σ enter s h u a
  batch : ReadsHeld σ (nextBatchState s h) a
    ((nextBatchState s h).readsFor h.stated ++ (nextBatchState s h).valueReads h.endpoints)
  sources : ∀ u, out u → CoversUnder σ s a u →
    ReadSources σ (nextBatchState s h) u a (h.stated.flatMap Stated.readUses)
  available : ReadsAvailable σ (headerValues σ derive enter h) a h.stated (FromHeader enter s h a out)
  cuts : ∀ u, out u → CoversUnder σ s a u → HeaderCuts row alive enter s h nexts a u ∧
    HeaderTracks row alive derive enter h

/-- The edges an activation took to an arrival at a point, with the loops it
is inside there. An edge may leave loops. Only a header's edge adds one, and a
back edge replaces the visit it starts from. -/
inductive StatePath (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (id : ActId) :
    (String → Prop) → List (Visit σ) → SPt → ArrivalAt σ → (SValuation → Prop) → Prop
  | fewer {more alive : String → Prop} {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ}
      {prior : SValuation → Prop} :
      StatePath c derive row id more inside p a prior → (∀ r, alive r → more r) →
      StatePath c derive row id alive inside p a prior
  | entry {alive : String → Prop} (p : SPt) (sig : EntrySig σ) (a : ArrivalAt σ) (t : State σ) :
      SymCode.into c p = .entry sig → stateAt c derive p = some t → EntryArrival σ sig a →
      StatePath c derive row id alive [] p a (fun _ => True)
  | acts {alive : String → Prop} (inside kept : List (Visit σ)) (p q : SPt) (a mid b : ArrivalAt σ) (prior out after : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) :
      StatePath c derive row id alive inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      (SymCode.into c q = .step p acts ∧ b = mid ∧ after = out ∨
        ∃ j fork inputs i, SymCode.into c q = .join j fork inputs ∧ inputs[i]? = some (p, acts) ∧
          b = joinArrival mid j i ∧
          after = fun z => ∃ y, out y ∧ CoversUnder σ (s.applyAll acts) mid y ∧
            z = y.atJoin (s.applyAll acts) mid j i) →
      StaysInside inside kept t →
      StatePath c derive row id alive kept q b after
  | invariant {alive : String → Prop} (inside kept : List (Visit σ)) (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) (inv : LocalInvariant) (site : String) :
      StatePath c derive row id alive inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .invariant p acts inv site →
      (s.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable σ (s.applyAll acts) mid [.rel inv.rel] out →
      ReadsHeld σ (s.applyAll acts) mid ((s.applyAll acts).readsFor [.rel inv.rel]) →
      ClauseSelections (s.applyAll acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
        (TracksSelection row alive (s.applyAll acts)) →
      StaysInside inside kept t →
      StatePath c derive row id alive kept q mid (FromInput (s.applyAll acts) mid out)
  | enters {alive : String → Prop} (inside kept : List (Visit σ)) (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) (h : HeaderInfo) :
      StatePath c derive row id alive inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header p acts h →
      LoopEntered row alive derive (s.applyAll acts) h (headerInputs c derive q) mid out →
      StaysInside inside kept t →
      StatePath c derive row id alive
        (⟨q, mid, FromHeader (s.applyAll acts) (s.applyAll acts) h mid out, s.applyAll acts, h⟩ :: kept)
        q mid (FromHeader (s.applyAll acts) (s.applyAll acts) h mid out)
  | repeats {alive : String → Prop} (inside kept : List (Visit σ)) (p q e : SPt) (a mid prev : ArrivalAt σ)
      (prior out last : SValuation → Prop) (acts eacts : List (Act σ)) (s t est : State σ) (h : HeaderInfo) :
      StatePath c derive row id alive inside p a prior → ⟨q, prev, last, est.applyAll eacts, h⟩ ∈ inside →
      stateAt c derive p = some s → stateAt c derive q = some t → stateAt c derive e = some est →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      LoopRepeated row alive derive (est.applyAll eacts) (s.applyAll acts) h (headerInputs c derive q) prev mid out →
      StaysInside inside kept t → StaysInside inside kept (est.applyAll eacts) →
      StatePath c derive row id alive
        (⟨q, mid, FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out, est.applyAll eacts, h⟩ :: kept)
        q mid (FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out)
  | returned {alive : String → Prop} (inside kept : List (Visit σ)) (p q : SPt) (a a1 a2 b : ArrivalAt σ)
      (prior args out : SValuation → Prop) (s t : State σ) :
      StatePath c derive row id alive inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      SymReturn c derive p a prior a1 args a2 q b out →
      (∀ before info after, SymCode.into c q = .continuation p before info after →
        ActsSupport row id s before a prior ∧
        ∀ u params result, args u → CoversUnder σ (s.applyAll before) a1 u →
          CallReturned σ (s.applyAll before) info u a1 a2 params result →
          ReturnCuts row alive (s.applyAll before) info u a1 a2 ∧
          ActsSupport row id (callContinuation σ (s.applyAll before) info) after a2
            (FromCall (s.applyAll before) info a1 a2 result.held args)) →
      StaysInside inside kept t →
      StatePath c derive row id alive kept q b out
  | others {alive : String → Prop} (inside : List (Visit σ)) (p : SPt) (a b : ArrivalAt σ) (prior : SValuation → Prop) :
      StatePath c derive row id alive inside p a prior →
      b.entry = a.entry → b.place = a.place → b.took = a.took →
      (∀ s, stateAt c derive p = some s → ∀ v, prior v → CoversUnder σ s a v → Untouched σ s v a b) →
      StatePath c derive row id alive inside p b prior

variable {alive : String → Prop}

/-- What a loop the path is inside gives at a later arrival, whose state is `s`
and whose valuation is `v`: the raw header of the last visit at the valuation
it had, and that `v` still gives the nodes the loop was entered with the same
values. -/
def Visit.Held (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (alive : String → Prop) (V : Visit σ)
    (s : State σ) (v : SValuation) : Prop :=
  (∀ n ∈ V.enter.nodes, n ∈ s.nodes) ∧ V.enter.WellFormed = true ∧
    ∃ w first initial, MeasuredHeader derive V.enter V.info (headerInputs c derive V.point) V.arrival V.last w ∧
      HeaderStart row alive V.enter w first initial ∧ KeepsInputs V.enter w v

/-- What the fold keeps of the last arrival, all at one valuation. -/
structure ArrivalRecord (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (alive : String → Prop)
    (inside : List (Visit σ)) (p : SPt) (a : ArrivalAt σ) (prior : SValuation → Prop) (s : State σ)
    (v : SValuation) : Prop where
  lookup : stateAt c derive p = some s
  measured : Measured s a prior v
  values : AtFormals s v (ValueAt σ row alive a.store)
  visits : ∀ V ∈ inside, V.Held c derive row alive s v

/-- The visits of the loops an edge stays inside carry over it, where the edge
keeps the values of the nodes before it. -/
theorem visits_move {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry}
    {inside kept : List (Visit σ)} {s t : State σ} {v w : SValuation} (wf : s.WellFormed = true)
    (held : ∀ V ∈ inside, V.Held c derive row alive s v) (stay : StaysInside inside kept t) (keep : KeepsInputs s v w) :
    ∀ V ∈ kept, V.Held c derive row alive t w := by
  intro V mem
  obtain ⟨old, sub⟩ := stay V mem
  obtain ⟨nodes, enter, x, first, initial, raw, start, same⟩ := held V old
  exact ⟨sub, enter, x, first, initial, raw, start,
    Identities.keeps_trans same (Identities.keeps_down enter wf nodes keep)⟩

/-- Each input of a join has the facts and the carried forms of the fork. -/
theorem fork_kept {j : String} {fork st : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (mem : st ∈ inputs) :
    fork.facts ⊆ st.facts ∧ fork.carried ⊆ st.carried := by
  simp only [joinFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,all⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := formed
  have kept := List.all_eq_true.1 all st mem
  simp only [Bool.and_eq_true] at kept
  constructor
  · intro f hf
    obtain ⟨g,hg,eq⟩ := List.any_eq_true.1 (List.all_eq_true.1 kept.1.1 f hf)
    rw [fact_same_eq f g eq]
    exact hg
  · rintro ⟨id,r⟩ hc
    obtain ⟨⟨name,t⟩,ht,eq⟩ := List.any_eq_true.1 (List.all_eq_true.1 kept.1.2 _ hc)
    have same : id = name ∧ r = t :=
      ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).1, rel_same_eq _ _ (Bool.and_eq_true_iff.mp eq).2⟩
    rw [same.1,same.2]
    exact ht

/-- A join's state and what was checked of its inputs. -/
theorem join_parts {derive : State σ → Obligation → Bool} {lookup : SPt → Option (State σ)} {nexts : List (State σ)}
    {j : String} {fork : SPt} {inputs : List (SPt × List (Act σ))} {raw : State σ}
    (made : transferRule σ derive lookup (.join j fork inputs) = some raw)
    (formed : Into.formedIn derive lookup nexts (.join j fork inputs) = true) :
    ∃ fs sts, inputs.mapM (fun (p, acts) => (lookup p).map (·.applyAll acts)) = some sts ∧
      raw = Kernel.join σ j fs sts ∧ joinFormed j fs sts = true ∧ sts.all (·.knownRooted) = true ∧
      inputs.all (fun (p, acts) => ((lookup p).map (·.actsFormed acts)).getD true) = true := by
  simp only [transferRule] at made
  simp only [Into.formedIn, Bool.and_eq_true] at formed
  split at made
  case h_2 => cases made
  case h_1 fs sts hf hs =>
    obtain ⟨each, joined⟩ := formed
    rw [hf, hs] at joined
    replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
      sts.all (·.sameRoots (Kernel.join σ j fs sts))) = true := joined
    have parts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1
    exact ⟨fs, sts, hs, (Option.some.inj made).symm, parts.1, parts.2, each⟩

namespace CodeRules

variable {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
  {p q e : SPt} {a b mid : ArrivalAt σ} {prior out : SValuation → Prop} {s t est : State σ} {v : SValuation}
  {acts eacts : List (Act σ)}

/-- The state at a point is the closed transfer into it. -/
theorem finish (rules : CodeRules c derive) (here : stateAt c derive q = some t)
    (made : transferRule σ derive (stateAt c derive) (SymCode.into c q) = some s) (raw : Measured s a prior v) :
    stateAt c derive q = some s.readMeasures ∧ Measured s.readMeasures a prior v := by
  have eq := FormsProof.state_made rules.formed.1 here
  rw [transfer, made, Option.map_some] at eq
  exact ⟨here.trans eq.symm, raw.close rules.laws rules.sources⟩

theorem intoFormed (rules : CodeRules c derive) (here : stateAt c derive q = some t) :
    Into.formedIn derive (stateAt c derive) (headerInputs c derive q) (SymCode.into c q) = true :=
  FormalsApart.formed_nexts rules.formed here

theorem actsWell (rules : CodeRules c derive) (here : stateAt c derive p = some s)
    (ok : s.actsFormed acts = true) : (s.applyAll acts).WellFormed = true :=
  (Identities.acts_ok rules.laws acts s (rules.wellFormed p s here) ok).2

private theorem joinWith (extra : SValuation → Prop) (rules : CodeRules c derive) (m : Measured s a prior v) {j : String} {fork : SPt}
    {inputs : List (SPt × List (Act σ))} {i : Nat}
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p, acts))
    (atP : stateAt c derive p = some s) (atQ : stateAt c derive q = some t)
    (follow : s.actsFormed acts = true → (∀ act ∈ acts, EdgeShape act) →
      ∃ w, Measured (s.applyAll acts) b out w ∧ KeepsInputs s v w ∧
        extra w) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder σ st b y ∧ z = y.atJoin st b j i
    ∃ w u, Measured t (joinArrival b j i) done u ∧ KeepsInputs s v u ∧
      extra w ∧ FormsProof.JoinedContents st t w u := by
  have formed := rules.intoFormed atQ
  obtain ⟨raw, made, closed⟩ : ∃ raw, transferRule σ derive (stateAt c derive) (SymCode.into c q) = some raw ∧
      raw.readMeasures = t := Option.map_eq_some_iff.1 (FormsProof.state_made rules.formed.1 atQ)
  subst closed
  have shape := rules.shape q
  rw [edge] at formed made shape
  obtain ⟨fs, sts, hs, rfl, check, rooted, each⟩ := join_parts made formed
  have actsOk : ∀ point xs, (point, xs) ∈ inputs → ∀ u, stateAt c derive point = some u →
      u.actsFormed xs = true := by
    intro point xs mem u atU
    have one := List.all_eq_true.1 each (point, xs) mem
    simpa only [atU, Option.map_some, Option.getD_some] using one
  have mem := List.mem_of_getElem? selected
  have ok := actsOk p acts mem s atP
  obtain ⟨w, post, kept, carry⟩ := follow ok (shape (p, acts) mem)
  have wfs : ∀ u ∈ sts, u.WellFormed = true := by
    intro u hu
    obtain ⟨⟨point, xs⟩, mem, eq⟩ := FormsProof.mapM_from inputs sts hs u hu
    obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.1 eq
    exact rules.actsWell atX (actsOk point xs mem x atX)
  obtain ⟨u, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ selected
  change (stateAt c derive p).map (·.applyAll acts) = some u at eq
  rw [atP, Option.map_some, Option.some.injEq] at eq
  subst u
  have fresh : (s.applyAll acts).namesJoin j = false := by
    have all := check
    simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at all
    obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := all
    simpa using (names _ (List.mem_of_getElem? place)).1
  obtain ⟨facts, carried⟩ := fork_kept check (List.mem_of_getElem? place)
  obtain ⟨result, keep, _, contents⟩ := post.joined rules.laws rules.cells rules.theory check wfs place fresh facts
    carried (List.all_eq_true.1 rooted)
  obtain ⟨sub, wf⟩ := Identities.acts_ok rules.laws acts s m.wf.wellFormed ok
  exact ⟨w, _, result.close rules.laws rules.sources,
    Identities.keeps_trans kept
      (Identities.keeps_down m.wf.wellFormed wf sub keep),
    carry, contents⟩

/-- A join takes the input of the edge the activation took, and keeps what the
edge's support says of the parameters' versions. -/
theorem join (rules : CodeRules c derive) (m : Measured s a prior v) {j : String} {fork : SPt}
    {inputs : List (SPt × List (Act σ))} {i : Nat}
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p, acts))
    (atP : stateAt c derive p = some s) (atQ : stateAt c derive q = some t)
    (taken : ActsTaken σ s acts a b prior out) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder σ st b y ∧ z = y.atJoin st b j i
    ∃ w, Measured t (joinArrival b j i) done w ∧ KeepsInputs s v w ∧
      ∀ {row : List RowEntry} {alive : String → Prop} {id : ActId}, AtFormals s v (ValueAt σ row alive a.store) →
        ActsSupport row id s acts a prior → AtFormals t w (ValueAt σ row alive b.store) := by
  obtain ⟨_, u, done, kept, carry, contents⟩ :=
    joinWith (b := b) (out := out) (Measured.ActValues s acts a b prior v) rules m edge selected atP atQ (by
      intro ok shape
      obtain ⟨w, post, trace, carry⟩ := m.afterActs rules.laws rules.cells taken ok shape
      exact ⟨w, post, trace.keeps rules.laws m.wf.wellFormed ok, carry⟩)
  exact ⟨u, done, kept, fun values support => (carry values support).joined contents⟩

theorem joinEdge (rules : CodeRules c derive) (m : Measured s a prior v) {j : String} {fork : SPt}
    {inputs : List (SPt × List (Act σ))} {i : Nat}
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p, acts))
    (atP : stateAt c derive p = some s) (atQ : stateAt c derive q = some t)
    (taken : ActsTaken.Edge σ s acts a b prior out) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder σ st b y ∧ z = y.atJoin st b j i
    ∃ w, Measured t (joinArrival b j i) done w := by
  obtain ⟨_, w, done, _⟩ := joinWith (b := b) (out := out) (fun _ => True) rules m edge selected atP atQ (by
    intro ok shape
    obtain ⟨u, post, kept⟩ := m.afterEdge rules.laws rules.cells taken ok shape
    exact ⟨u, post, kept, trivial⟩)
  exact ⟨w, done⟩

/-- An arrival at a loop's header, the first or a later one, from what its
edge gives and the coverage kept from entering the loop. -/
theorem header (rules : CodeRules c derive) {h : HeaderInfo} (edge : SymCode.into c q = .header e eacts h)
    (atE : stateAt c derive e = some est) (atQ : stateAt c derive q = some t)
    (hist : LoopInput (est.applyAll eacts) h (headerInputs c derive q) s b v) (input : out v)
    (available : ReadsAvailable σ (headerValues σ derive (est.applyAll eacts) h) b h.stated
      (FromHeader (est.applyAll eacts) s h b out))
    {first : ArrivalAt σ} {initial : SValuation} (start : HeaderStart row alive (est.applyAll eacts) v first initial)
    (incoming : AtFormals s v (ValueAt σ row alive b.store))
    (cuts : HeaderCuts row alive (est.applyAll eacts) s h (headerInputs c derive q) b v ∧
      HeaderTracks row alive derive (est.applyAll eacts) h)
    {inside kept : List (Visit σ)} (held : ∀ V ∈ inside, V.Held c derive row alive (est.applyAll eacts) v)
    (stay : StaysInside inside kept t) :
    ∃ r z, ArrivalRecord c derive row alive (⟨q, b, FromHeader (est.applyAll eacts) s h b out, est.applyAll eacts, h⟩ ::
      kept) q b (FromHeader (est.applyAll eacts) s h b out) r z := by
  have ok := rules.intoFormed atQ
  rw [edge] at ok
  simp only [Into.formedIn, atE, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
  have every : ∀ u ∈ headerInputs c derive q, u.WellFormed = true := by
    intro u hu
    obtain ⟨⟨point, xs⟩, mem, found⟩ := List.mem_filterMap.mp hu
    obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp found
    exact rules.actsWell atX ((FormsProof.formed_into rules.formed atQ).1 point xs mem x atX)
  obtain ⟨z, raw, saved, keep, values⟩ := hist.withValues rules.laws rules.sound
    (wellFormed_iff.mp (rules.actsWell atE ok.1.1.1)) every ok.1.1.2 ok.1.2 (rules.headers q e eacts h est edge atE)
    input available ok.2.2 start incoming cuts.1 cuts.2
  obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [edge, transferRule, atE, Option.map_some]) raw.raw
  have same := Option.some.inj (atQ.symm.trans lookup)
  have wf := rules.actsWell atE ok.1.1.1
  have ext := headerExtends σ derive rules.laws (est.applyAll eacts) h (headerInputs c derive q) wf ok.1.1.2
  have more := readMeasures_more rules.laws raw.raw.wf
  refine ⟨_, z, lookup, point, values.measures rules.laws raw.raw.wf.wellFormed, fun V mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨fun n hn => more.quiet.adds.nodes n (ext.2.2.2.2.1.1.1 n hn), wf, z, _, _, raw, saved,
      Identities.keeps_refl _ z⟩
  · exact visits_move wf held (same ▸ stay) keep V mem

end CodeRules

variable {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
  {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ} {prior : SValuation → Prop}

/-- Ending a reference changes the formal evidence needed at later edges.
The earlier raw measurement and its valuation stay attached to the visit. -/
theorem restrictHeaderStart {more : String → Prop} {st : State σ} {v u : SValuation}
    (start : HeaderStart row more st v a u) (sub : ∀ r, alive r → more r) :
    HeaderStart row alive st v a u :=
  ⟨start.cover, start.keeps, start.values.fewer sub⟩

theorem ArrivalRecord.fewer {more : String → Prop} {s : State σ} {v : SValuation}
    (h : ArrivalRecord c derive row more inside p a prior s v) (sub : ∀ r, alive r → more r) :
    ArrivalRecord c derive row alive inside p a prior s v := by
  refine ⟨h.lookup, h.measured, h.values.fewer sub, ?_⟩
  intro V mem
  obtain ⟨nodes, wf, w, first, initial, raw, start, keeps⟩ := h.visits V mem
  exact ⟨nodes, wf, w, first, initial, raw, restrictHeaderStart start sub, keeps⟩

/-- Every arrival a path reaches is covered under one valuation that types
the measures of the state there, and at which each loop the path is inside
keeps what its next iteration needs. -/
theorem StatePath.record (rules : CodeRules c derive) (path : StatePath c derive row id alive inside p a prior) :
    ∃ s v, ArrivalRecord c derive row alive inside p a prior s v := by
  induction path with
  | fewer _ sub ih =>
    obtain ⟨s, v, h⟩ := ih
    exact ⟨s, v, h.fewer sub⟩
  | entry p sig a t into atP arr =>
    have m := Measured.entry rules.laws arr
    obtain ⟨lookup, point⟩ := rules.finish atP (by rw [into]; rfl) m
    exact ⟨_, _, lookup, point, (values_entry rules.laws arr (raw_entry_state rules.laws arr.1) m.covered).measures
      rules.laws m.wf.wellFormed, fun _ mem => absurd mem List.not_mem_nil⟩
  | acts inside kept p q a mid b prior out after acts s t _ atP atQ taken support goes stay ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    rcases goes with ⟨into, rfl, rfl⟩ | ⟨j, fork, inputs, i, into, input, rfl, rfl⟩
    · have ok := rules.intoFormed atQ
      have shape := rules.shape q
      rw [into] at ok shape
      simp only [Into.formedIn, atP, Option.map_some, Option.getD_some] at ok
      obtain ⟨w, m, trace, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok shape
      obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) m
      have same := Option.some.inj (atQ.symm.trans lookup)
      exact ⟨_, w, lookup, point, (carry h.values support).measures rules.laws m.wf.wellFormed,
        visits_move wf h.visits (same ▸ stay) (trace.keeps rules.laws wf ok)⟩
    · obtain ⟨w, point, keep, carry⟩ := rules.join h.measured into input atP atQ taken
      exact ⟨_, w, atQ, point, carry h.values support, visits_move wf h.visits stay keep⟩
  | invariant inside kept p q a mid prior out acts s t inv site _ atP atQ taken support into apart available held
      tracked stay ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    have ok := rules.intoFormed atQ
    have shape := rules.shape q
    rw [into] at ok shape
    simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    obtain ⟨u, m, trace, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok.1.1 shape
    have values := carry h.values support
    obtain ⟨w, raw, keep⟩ := m.invariant rules.laws site rules.sound apart available held
      (fun u hu b y sel hy len => selected_of_tracked rules.laws m.covered values (tracked u hu b y sel hy len))
    obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) raw
    have same := Option.some.inj (atQ.symm.trans lookup)
    obtain ⟨sub, mid⟩ := Identities.acts_ok rules.laws acts _ wf ok.1.1
    exact ⟨_, w, lookup, point, values.invariant rules.laws m.wf.wellFormed _ inv site keep,
      visits_move wf h.visits (same ▸ stay) (Identities.keeps_trans (trace.keeps rules.laws wf ok.1.1)
        (Identities.keeps_down wf mid sub keep))⟩
  | enters inside kept p q a mid prior out acts s t info _ atP atQ taken support into fact stay ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    have ok := rules.intoFormed atQ
    have shape := rules.shape q
    rw [into] at ok shape
    simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    obtain ⟨w, m, trace, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok.1.1.1 shape
    have values := carry h.values support
    obtain ⟨hist, start⟩ := LoopInput.first (nexts := headerInputs c derive q) m values fact.binder fact.summary
      fact.ends fact.batch fact.sources
    have sub := (Identities.acts_ok rules.laws acts _ wf ok.1.1.1).1
    exact rules.header into atP atQ hist m.input fact.available start values (fact.cuts w m.input m.covered)
      (visits_move wf h.visits (fun V mem => ⟨mem, fun n hn => sub n ((h.visits V mem).1 n hn)⟩)
        (trace.keeps rules.laws wf ok.1.1.1)) stay
  | repeats inside kept p q e a mid prev prior out last acts eacts s t est info _ old atP atQ atE taken support into
      next fact stay outer ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    have ok := (FormsProof.formed_into rules.formed atQ).1 p acts next _ atP
    obtain ⟨w, m, trace, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok (rules.next q (p, acts) next)
    have values := carry h.values support
    have keep := trace.keeps rules.laws wf ok
    obtain ⟨nodes, enter, x, first, initial, before, start, same⟩ := h.visits _ old
    obtain ⟨hist, start⟩ := before.next start (wellFormed_iff.mp enter) m
      (List.mem_filterMap.mpr ⟨(p, acts), next, by simp only [atP, Option.map_some]⟩) fact.unchanged fact.binder
      fact.next fact.took fact.summary (Identities.keeps_trans same (Identities.keeps_down enter wf nodes keep))
      fact.batch fact.sources
    exact rules.header into atE atQ hist m.input fact.available start values (fact.cuts w m.input m.covered)
      (visits_move wf h.visits outer keep) (fun V mem => ⟨mem, (stay V mem).2⟩)
  | returned inside kept p q a a1 a2 b prior args out s t _ atP atQ back cuts stay ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    cases back with
    | mk _ _ before after info st _ _ _ _ _ _ _ params result edge atS first call res posts invs last =>
      obtain rfl := Option.some.inj (atS.symm.trans atP)
      have ok := rules.intoFormed atQ
      have shape := rules.shape q
      rw [edge] at ok shape
      simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
      obtain ⟨u, arg, traceBefore, argsBefore⟩ := h.measured.afterActs rules.laws rules.cells first ok.1.1
        (fun act mem => shape act (List.mem_append_left _ mem))
      obtain ⟨done, passed⟩ := call u arg.input arg.covered
      obtain ⟨z, supply, ret, over⟩ := arg.returned rules.laws ok.1.2 done passed res posts invs
      obtain ⟨w, raw, traceAfter, argsAfter⟩ := ret.afterActs rules.laws rules.cells last ok.2
        (fun act mem => shape act (List.mem_append_right _ mem))
      obtain ⟨support, rest⟩ := cuts _ _ _ edge
      obtain ⟨cut, later⟩ := rest u params result arg.input arg.covered done
      have values := supply.values arg rules.laws ok.1.2 done passed (argsBefore h.values support) cut
      obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [edge, transferRule, atP, Option.map_some]) raw
      have same := Option.some.inj (atQ.symm.trans lookup)
      have called := callContinuation_wf rules.laws arg.wf ok.1.2
      have within := traceAfter.keeps rules.laws ret.wf.wellFormed ok.2
      have across := Identities.keeps_trans over
        (Identities.keeps_down arg.wf.wellFormed ret.wf.wellFormed called.1.nodes within)
      exact ⟨_, w, lookup, point, (argsAfter values later).measures rules.laws raw.wf.wellFormed,
        visits_move wf h.visits (same ▸ stay) (Identities.keeps_trans (traceBefore.keeps rules.laws wf ok.1.1)
          (Identities.keeps_down wf arg.wf.wellFormed (Identities.acts_ok rules.laws before _ wf ok.1.1).1 across))⟩
  | others inside p a b prior _ start place took away ih =>
    obtain ⟨s, v, h⟩ := ih
    have kept := away s h.lookup v h.measured.input h.measured.covered
    exact ⟨s, v, h.lookup, h.measured.others rules.laws start place took kept, values_untouched h.values kept,
      h.visits⟩

/-- Coverage and typed measures under one valuation, where no later edge is
taken from the arrival. -/
theorem StatePath.covered (rules : CodeRules c derive) (path : StatePath c derive row id alive inside p a prior) :
    ∃ s v, stateAt c derive p = some s ∧ prior v ∧ CoversUnder σ s a v ∧ MeasuresTyped σ s v := by
  obtain ⟨s, v, h⟩ := path.record rules
  exact ⟨s, v, h.lookup, h.measured.input, h.measured.covered, h.measured.typed⟩

end Kernel.StateProof
