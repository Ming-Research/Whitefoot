import Whitefoot.DescribeProof.MeasuredTrace

/-! # Coverage and measure typing along a path of symbolic edges

`StatePath` lists the edges of one activation. Each edge carries only the
facts of that edge: the acts it took and what a loop's header or a call's
return reads. A path also names the loops it is inside, each with its last
visit to the header, so that a back edge finds the iteration before it. No edge
states that the state it reaches covers the arrival. `StatePath.record` folds the edges into
one valuation that covers the last arrival and types what its plain facts
measure. The code is any symbolic code of source points, so the same fold
serves a source program and a program whose machine code is a lowering. -/

namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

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

/-- What a later iteration takes from the one before it, whose arrival is
`prev`. The values the two share follow from the path between them, so they
are no premise here. -/
structure LoopAgain (row : List RowEntry) (derive : State σ → Obligation → Bool)
    (enter s : State σ) (h : HeaderInfo) (nexts : List (State σ)) (prev : ArrivalAt σ)
    (a : ArrivalAt σ) (out : SValuation → Prop) : Prop where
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
  cuts : ∀ u, out u → CoversUnder σ s a u → HeaderCuts row enter s h nexts a u

/-- The edges an activation took to an arrival at a point, with the loops it
is inside there. An edge may leave loops. Only a header's edge adds one, and a
back edge replaces the visit it starts from. -/
inductive StatePath (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (id : ActId) :
    List (Visit σ) → SPt → ArrivalAt σ → (SValuation → Prop) → Prop
  | entry (p : SPt) (sig : EntrySig σ) (a : ArrivalAt σ) (t : State σ) :
      SymCode.into c p = .entry sig → stateAt c derive p = some t → EntryArrival σ sig a →
      StatePath c derive row id [] p a (fun _ => True)
  | acts (inside kept : List (Visit σ)) (p q : SPt) (a mid b : ArrivalAt σ) (prior out after : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) :
      StatePath c derive row id inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      (SymCode.into c q = .step p acts ∧ b = mid ∧ after = out ∨
        ∃ j fork inputs i, SymCode.into c q = .join j fork inputs ∧ inputs[i]? = some (p, acts) ∧
          b = joinArrival mid j i ∧
          after = fun z => ∃ y, out y ∧ CoversUnder σ (s.applyAll acts) mid y ∧
            z = y.atJoin (s.applyAll acts) mid j i) →
      StaysInside inside kept t →
      StatePath c derive row id kept q b after
  | invariant (inside kept : List (Visit σ)) (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) (inv : LocalInvariant) (site : String) :
      StatePath c derive row id inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .invariant p acts inv site →
      (s.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable σ (s.applyAll acts) mid [.rel inv.rel] out →
      ReadsHeld σ (s.applyAll acts) mid ((s.applyAll acts).readsFor [.rel inv.rel]) →
      StaysInside inside kept t →
      StatePath c derive row id kept q mid (FromInput (s.applyAll acts) mid out)
  | enters (inside kept : List (Visit σ)) (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop)
      (acts : List (Act σ)) (s t : State σ) (h : HeaderInfo) :
      StatePath c derive row id inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header p acts h →
      LoopEntered row derive (s.applyAll acts) h (headerInputs c derive q) mid out →
      StaysInside inside kept t →
      StatePath c derive row id
        (⟨q, mid, FromHeader (s.applyAll acts) (s.applyAll acts) h mid out, s.applyAll acts, h⟩ :: kept)
        q mid (FromHeader (s.applyAll acts) (s.applyAll acts) h mid out)
  | repeats (inside kept : List (Visit σ)) (p q e : SPt) (a mid prev : ArrivalAt σ)
      (prior out last : SValuation → Prop) (acts eacts : List (Act σ)) (s t est : State σ) (h : HeaderInfo) :
      StatePath c derive row id inside p a prior → ⟨q, prev, last, est.applyAll eacts, h⟩ ∈ inside →
      stateAt c derive p = some s → stateAt c derive q = some t → stateAt c derive e = some est →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      LoopAgain row derive (est.applyAll eacts) (s.applyAll acts) h (headerInputs c derive q) prev mid out →
      StaysInside inside kept t → StaysInside inside kept (est.applyAll eacts) →
      StatePath c derive row id
        (⟨q, mid, FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out, est.applyAll eacts, h⟩ :: kept)
        q mid (FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out)
  | returned (inside kept : List (Visit σ)) (p q : SPt) (a a1 a2 b : ArrivalAt σ)
      (prior args out : SValuation → Prop) (s t : State σ) :
      StatePath c derive row id inside p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      SymReturn c derive p a prior a1 args a2 q b out →
      (∀ before info after, SymCode.into c q = .continuation p before info after →
        ActsSupport row id s before a prior ∧
        ∀ u params result, args u → CoversUnder σ (s.applyAll before) a1 u →
          CallReturned σ (s.applyAll before) info u a1 a2 params result →
          ReturnCuts row (s.applyAll before) info u a1 a2 ∧
          ActsSupport row id (callContinuation σ (s.applyAll before) info) after a2
            (FromCall (s.applyAll before) info a1 a2 result.held args)) →
      StaysInside inside kept t →
      StatePath c derive row id kept q b out
  | others (inside : List (Visit σ)) (p : SPt) (a b : ArrivalAt σ) (prior : SValuation → Prop) :
      StatePath c derive row id inside p a prior →
      b.entry = a.entry → b.place = a.place → b.took = a.took →
      (∀ s, stateAt c derive p = some s → ∀ v, prior v → CoversUnder σ s a v → Untouched σ s v a b) →
      StatePath c derive row id inside p b prior

/-- What a loop the path is inside gives at a later arrival, whose state is `s`
and whose valuation is `v`: the raw header of the last visit at the valuation
it had, and that `v` still gives the nodes the loop was entered with the same
values. -/
def Visit.Held (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (V : Visit σ)
    (s : State σ) (v : SValuation) : Prop :=
  (∀ n ∈ V.enter.nodes, n ∈ s.nodes) ∧ V.enter.WellFormed = true ∧
    ∃ w first initial, MeasuredHeader derive V.enter V.info (headerInputs c derive V.point) V.arrival V.last w ∧
      HeaderStart row V.enter w first initial ∧ KeepsInputs V.enter w v

/-- What the fold keeps of the last arrival, all at one valuation. -/
structure ArrivalRecord (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry)
    (inside : List (Visit σ)) (p : SPt) (a : ArrivalAt σ) (prior : SValuation → Prop) (s : State σ)
    (v : SValuation) : Prop where
  lookup : stateAt c derive p = some s
  measured : Measured s a prior v
  values : AtFormals s v (ValueAt σ row a.store)
  visits : ∀ V ∈ inside, V.Held c derive row s v

/-- The visits of the loops an edge stays inside carry over it, where the edge
keeps the values of the nodes before it. -/
theorem visits_move {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry}
    {inside kept : List (Visit σ)} {s t : State σ} {v w : SValuation} (wf : s.WellFormed = true)
    (held : ∀ V ∈ inside, V.Held c derive row s v) (stay : StaysInside inside kept t) (keep : KeepsInputs s v w) :
    ∀ V ∈ kept, V.Held c derive row t w := by
  intro V mem
  obtain ⟨old, sub⟩ := stay V mem
  obtain ⟨nodes, enter, x, first, initial, raw, start, same⟩ := held V old
  exact ⟨sub, enter, x, first, initial, raw, start,
    Identities.keeps_trans same (Identities.keeps_down enter wf nodes keep)⟩

/-- The acts of an edge keep the values of the nodes before them. -/
theorem acts_values (laws : StateLaws σ) {s : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {v w : SValuation} (trace : ActInputs σ s acts a b v w) :
    s.WellFormed = true → s.actsFormed acts = true → KeepsInputs s v w := by
  induction trace with
  | nil => exact fun _ _ _ _ => rfl
  | cons fresh one output raw _ ih =>
    intro wf formed n hn
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf formed.1
    have eq := output.1 n hn
    rw [evalAll_supply _ _ _ fresh] at eq
    exact eq.trans (Identities.keeps_down wf next sub (ih next formed.2) n hn)

/-- The next iteration at a header, from the raw header of the visit before it
and the values the path between them kept. -/
theorem MeasuredHeader.again {derive : State σ → Obligation → Bool} {enter s : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {prev a : ArrivalAt σ} {last prior : SValuation → Prop} {v w : SValuation}
    (old : MeasuredHeader derive enter h nexts prev last w)
    {row : List RowEntry} {first : ArrivalAt σ} {initial : SValuation}
    (start : HeaderStart row enter w first initial)
    (wf : WF enter) (m : Measured s a prior v) (mem : s ∈ nexts) (keep : KeepsInputs enter w v)
    (fact : LoopAgain row derive enter s h nexts prev a prior) :
    LoopInput enter h nexts s a v ∧ HeaderStart row enter v first initial := by
  obtain ⟨_, u, earlier, before⟩ := old.earlier
  have kept : KeepsInputs enter u v := Identities.keeps_trans before keep
  exact ⟨⟨.next _ prev a s u v earlier.arrival mem m.covered kept fact.unchanged fact.binder fact.next fact.took
      (fact.summary v m.input m.covered) fact.batch m.stores (fact.sources v m.input m.covered),
      fun p hp => earlier.typed.inherited wf wf (fun _ hx => hx) kept (p := p) hp,
      earlier.carried.inherited wf wf (fun _ hx => hx) kept rfl⟩,
    ⟨start.cover, Identities.keeps_trans start.keeps keep, start.values⟩⟩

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
      sts.all (·.hasRootsOf (Kernel.join σ j fs sts))) = true := joined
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

/-- A join takes the input of the edge the activation took. -/
theorem join (rules : CodeRules c derive) (m : Measured s a prior v) {j : String} {fork : SPt}
    {inputs : List (SPt × List (Act σ))} {i : Nat}
    (edge : SymCode.into c q = .join j fork inputs) (selected : inputs[i]? = some (p, acts))
    (atP : stateAt c derive p = some s) (atQ : stateAt c derive q = some t)
    (taken : ActsTaken σ s acts a b prior out) (values : AtFormals s v (ValueAt σ row a.store))
    (support : ActsSupport row id s acts a prior) :
    let st := s.applyAll acts
    let done := fun z => ∃ y, out y ∧ CoversUnder σ st b y ∧ z = y.atJoin st b j i
    ∃ w, Measured t (joinArrival b j i) done w ∧ AtFormals t w (ValueAt σ row b.store) ∧ KeepsInputs s v w := by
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
  obtain ⟨w, post, trace, carry⟩ := m.afterActs rules.laws rules.cells taken ok (shape (p, acts) mem)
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
  exact ⟨_, result.close rules.laws rules.sources, (carry values support).joined contents,
    Identities.keeps_trans (acts_values rules.laws trace m.wf.wellFormed ok)
      (Identities.keeps_down m.wf.wellFormed wf sub keep)⟩

/-- An arrival at a loop's header, the first or a later one, from what its
edge gives and the coverage kept from entering the loop. -/
theorem header (rules : CodeRules c derive) {h : HeaderInfo} (edge : SymCode.into c q = .header e eacts h)
    (atE : stateAt c derive e = some est) (atQ : stateAt c derive q = some t)
    (hist : LoopInput (est.applyAll eacts) h (headerInputs c derive q) s b v) (input : out v)
    (available : ReadsAvailable σ (headerValues σ derive (est.applyAll eacts) h) b h.stated
      (FromHeader (est.applyAll eacts) s h b out))
    {first : ArrivalAt σ} {initial : SValuation} (start : HeaderStart row (est.applyAll eacts) v first initial)
    (incoming : AtFormals s v (ValueAt σ row b.store))
    (cuts : HeaderCuts row (est.applyAll eacts) s h (headerInputs c derive q) b v)
    {inside kept : List (Visit σ)} (held : ∀ V ∈ inside, V.Held c derive row (est.applyAll eacts) v)
    (stay : StaysInside inside kept t) :
    ∃ r z, ArrivalRecord c derive row (⟨q, b, FromHeader (est.applyAll eacts) s h b out, est.applyAll eacts, h⟩ ::
      kept) q b (FromHeader (est.applyAll eacts) s h b out) r z := by
  have ok := rules.intoFormed atQ
  rw [edge] at ok
  simp only [Into.formedIn, atE, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
  have every : ∀ u ∈ headerInputs c derive q, u.WellFormed = true := by
    intro u hu
    obtain ⟨⟨point, xs⟩, mem, found⟩ := List.mem_filterMap.mp hu
    obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp found
    exact rules.actsWell atX ((FormsProof.formed_into rules.formed atQ).1 point xs mem x atX)
  obtain ⟨z, raw, saved, values⟩ := hist.withValues rules.laws rules.sound
    (wellFormed_iff.mp (rules.actsWell atE ok.1.1.1)) every ok.1.1.2 ok.1.2 (rules.headers q e eacts h est edge atE)
    input available ok.2.2 start incoming cuts
  obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [edge, transferRule, atE, Option.map_some]) raw.raw
  have same := Option.some.inj (atQ.symm.trans lookup)
  have wf := rules.actsWell atE ok.1.1.1
  have ext := headerExtends σ derive rules.laws (est.applyAll eacts) h (headerInputs c derive q) wf ok.1.1.2
  have more := readMeasures_more rules.laws raw.raw.wf
  have keep : KeepsInputs (est.applyAll eacts) v z :=
    Identities.keeps_trans (fun n hn => (start.keeps n hn).symm) saved.keeps
  refine ⟨_, z, lookup, point, values.measures rules.laws raw.raw.wf.wellFormed, fun V mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨fun n hn => more.quiet.adds.nodes n (ext.2.2.2.2.1.1.1 n hn), wf, z, _, _, raw, saved,
      Identities.keeps_refl _ z⟩
  · exact visits_move wf held (same ▸ stay) keep V mem

end CodeRules

variable {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
  {inside : List (Visit σ)} {p : SPt} {a : ArrivalAt σ} {prior : SValuation → Prop}

/-- Every arrival a path reaches is covered under one valuation that types
the measures of the state there, and at which each loop the path is inside
keeps what its next iteration needs. -/
theorem StatePath.record (rules : CodeRules c derive) (path : StatePath c derive row id inside p a prior) :
    ∃ s v, ArrivalRecord c derive row inside p a prior s v := by
  induction path with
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
        visits_move wf h.visits (same ▸ stay) (acts_values rules.laws trace wf ok)⟩
    · obtain ⟨w, point, values, keep⟩ := rules.join h.measured into input atP atQ taken h.values support
      exact ⟨_, w, atQ, point, values, visits_move wf h.visits stay keep⟩
  | invariant inside kept p q a mid prior out acts s t inv site _ atP atQ taken support into apart available held
      stay ih =>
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
      (raw_bases rules.laws m.covered values).1
    obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) raw
    have same := Option.some.inj (atQ.symm.trans lookup)
    obtain ⟨sub, mid⟩ := Identities.acts_ok rules.laws acts _ wf ok.1.1
    exact ⟨_, w, lookup, point, values.invariant rules.laws m.wf.wellFormed _ inv site keep,
      visits_move wf h.visits (same ▸ stay) (Identities.keeps_trans (acts_values rules.laws trace wf ok.1.1)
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
        (acts_values rules.laws trace wf ok.1.1.1)) stay
  | repeats inside kept p q e a mid prev prior out last acts eacts s t est info _ old atP atQ atE taken support into
      next fact stay outer ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have wf := h.measured.wf.wellFormed
    have ok := (FormsProof.formed_into rules.formed atQ).1 p acts next _ atP
    obtain ⟨w, m, trace, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok (rules.next q (p, acts) next)
    have values := carry h.values support
    have keep := acts_values rules.laws trace wf ok
    obtain ⟨nodes, enter, x, first, initial, before, start, same⟩ := h.visits _ old
    obtain ⟨hist, start⟩ := before.again start (wellFormed_iff.mp enter) m
      (List.mem_filterMap.mpr ⟨(p, acts), next, by simp only [atP, Option.map_some]⟩)
      (Identities.keeps_trans same (Identities.keeps_down enter wf nodes keep)) fact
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
      have within := acts_values rules.laws traceAfter ret.wf.wellFormed ok.2
      have across := Identities.keeps_trans over
        (Identities.keeps_down arg.wf.wellFormed ret.wf.wellFormed called.1.nodes within)
      exact ⟨_, w, lookup, point, (argsAfter values later).measures rules.laws raw.wf.wellFormed,
        visits_move wf h.visits (same ▸ stay) (Identities.keeps_trans (acts_values rules.laws traceBefore wf ok.1.1)
          (Identities.keeps_down wf arg.wf.wellFormed (Identities.acts_ok rules.laws before _ wf ok.1.1).1 across))⟩
  | others inside p a b prior _ start place took away ih =>
    obtain ⟨s, v, h⟩ := ih
    have kept := away s h.lookup v h.measured.input h.measured.covered
    exact ⟨s, v, h.lookup, h.measured.others rules.laws start place took kept, values_untouched h.values kept,
      h.visits⟩

/-- Coverage and typed measures under one valuation, where no later edge is
taken from the arrival. -/
theorem StatePath.covered (rules : CodeRules c derive) (path : StatePath c derive row id inside p a prior) :
    ∃ s v, stateAt c derive p = some s ∧ prior v ∧ CoversUnder σ s a v ∧ MeasuresTyped σ s v := by
  obtain ⟨s, v, h⟩ := path.record rules
  exact ⟨s, v, h.lookup, h.measured.input, h.measured.covered, h.measured.typed⟩

end Kernel.StateProof
