import Whitefoot.DescribeProof.MeasuredTrace

/-! # Coverage and measure typing along a path of symbolic edges

`StatePath` lists the edges of one activation. Each edge carries only the
facts of that edge: the acts it took, what a loop's header or a call's return
reads, and the earlier visit a back edge returns to. No edge states that the
state it reaches covers the arrival. `StatePath.record` folds the edges into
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

/-- The edges an activation took to an arrival at a point. The visit a back
edge returns to is a path of its own, so what the fold finds there is kept
for the next iteration. -/
inductive StatePath (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (id : ActId) :
    SPt → ArrivalAt σ → (SValuation → Prop) → Prop
  | entry (p : SPt) (sig : EntrySig σ) (a : ArrivalAt σ) (t : State σ) :
      SymCode.into c p = .entry sig → stateAt c derive p = some t → EntryArrival σ sig a →
      StatePath c derive row id p a (fun _ => True)
  | acts (p q : SPt) (a mid b : ArrivalAt σ) (prior out after : SValuation → Prop) (acts : List (Act σ))
      (s t : State σ) :
      StatePath c derive row id p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      (SymCode.into c q = .step p acts ∧ b = mid ∧ after = out ∨
        ∃ j fork inputs i, SymCode.into c q = .join j fork inputs ∧ inputs[i]? = some (p, acts) ∧
          b = joinArrival mid j i ∧
          after = fun z => ∃ y, out y ∧ CoversUnder σ (s.applyAll acts) mid y ∧
            z = y.atJoin (s.applyAll acts) mid j i) →
      StatePath c derive row id q b after
  | invariant (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop) (acts : List (Act σ))
      (s t : State σ) (inv : LocalInvariant) (site : String) :
      StatePath c derive row id p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .invariant p acts inv site →
      (s.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable σ (s.applyAll acts) mid [.rel inv.rel] out →
      ReadsHeld σ (s.applyAll acts) mid ((s.applyAll acts).readsFor [.rel inv.rel]) →
      StatePath c derive row id q mid (FromInput (s.applyAll acts) mid out)
  | enters (p q : SPt) (a mid : ArrivalAt σ) (prior out : SValuation → Prop) (acts : List (Act σ))
      (s t : State σ) (h : HeaderInfo) :
      StatePath c derive row id p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header p acts h →
      LoopEntered row derive (s.applyAll acts) h (headerInputs c derive q) mid out →
      StatePath c derive row id q mid (FromHeader (s.applyAll acts) (s.applyAll acts) h mid out)
  | repeats (p q e : SPt) (a mid prev : ArrivalAt σ) (prior out last : SValuation → Prop)
      (acts eacts : List (Act σ)) (s t est : State σ) (h : HeaderInfo) :
      StatePath c derive row id p a prior → StatePath c derive row id q prev last →
      stateAt c derive p = some s → stateAt c derive q = some t → stateAt c derive e = some est →
      ActsTaken σ s acts a mid prior out → ActsSupport row id s acts a prior →
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
      LoopRepeated row derive (est.applyAll eacts) (s.applyAll acts) h (headerInputs c derive q) prev last mid out →
      StatePath c derive row id q mid (FromHeader (est.applyAll eacts) (s.applyAll acts) h mid out)
  | returned (p q : SPt) (a a1 a2 b : ArrivalAt σ) (prior args out : SValuation → Prop) (s t : State σ) :
      StatePath c derive row id p a prior → stateAt c derive p = some s → stateAt c derive q = some t →
      SymReturn c derive p a prior a1 args a2 q b out →
      (∀ before info after, SymCode.into c q = .continuation p before info after →
        ActsSupport row id s before a prior ∧
        ∀ u params result, args u → CoversUnder σ (s.applyAll before) a1 u →
          CallReturned σ (s.applyAll before) info u a1 a2 params result →
          ReturnCuts row (s.applyAll before) info u a1 a2 ∧
          ActsSupport row id (callContinuation σ (s.applyAll before) info) after a2
            (FromCall (s.applyAll before) info a1 a2 result.held args)) →
      StatePath c derive row id q b out
  | others (p : SPt) (a b : ArrivalAt σ) (prior : SValuation → Prop) :
      StatePath c derive row id p a prior → (∀ e acts h, SymCode.into c p ≠ .header e acts h) →
      b.entry = a.entry → b.place = a.place → b.took = a.took →
      (∀ s, stateAt c derive p = some s → ∀ v, prior v → CoversUnder σ s a v → Untouched σ s v a b) →
      StatePath c derive row id p b prior

/-- What the fold keeps of the last arrival. At a loop's header it keeps the
raw header at the same valuation and the coverage from entering the loop, for
the next iteration. -/
structure ArrivalRecord (c : SrcCode σ) (derive : State σ → Obligation → Bool) (row : List RowEntry) (p : SPt)
    (a : ArrivalAt σ) (prior : SValuation → Prop) (s : State σ) (v : SValuation) : Prop where
  lookup : stateAt c derive p = some s
  measured : Measured s a prior v
  values : AtFormals s v (ValueAt σ row a.store)
  visit : ∀ e acts h est, SymCode.into c p = .header e acts h → stateAt c derive e = some est →
    ∃ first initial, MeasuredHeader derive (est.applyAll acts) h (headerInputs c derive p) a prior v ∧
      HeaderStart row (est.applyAll acts) v first initial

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
    ∃ r w, stateAt c derive q = some r ∧ Measured r (joinArrival b j i) done w ∧
      AtFormals r w (ValueAt σ row b.store) := by
  have formed := rules.intoFormed atQ
  rw [edge] at formed
  simp only [Into.formedIn, Bool.and_eq_true] at formed
  obtain ⟨each, joined⟩ := formed
  have actsOk : ∀ point xs, (point, xs) ∈ inputs → ∀ u, stateAt c derive point = some u →
      u.actsFormed xs = true := by
    intro point xs mem u atU
    have one := List.all_eq_true.1 each (point, xs) mem
    simpa only [atU, Option.map_some, Option.getD_some] using one
  have mem := List.mem_of_getElem? selected
  have shape := rules.shape q
  rw [edge] at shape
  obtain ⟨w, post, _, carry⟩ := m.afterActs rules.laws rules.cells taken (actsOk p acts mem s atP)
    (shape (p, acts) mem)
  have made := FormsProof.state_made rules.formed.1 atQ
  obtain ⟨raw, made, closed⟩ := Option.map_eq_some_iff.1 made
  subst closed
  rw [edge] at made
  simp only [transferRule] at made
  split at made
  case h_2 => cases made
  case h_1 fs sts hf hs =>
    rw [Option.some.injEq] at made
    subst raw
    rw [hf, hs] at joined
    replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
      sts.all (·.hasRootsOf (Kernel.join σ j fs sts))) = true := joined
    have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).1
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
    obtain ⟨result, _, _, contents⟩ := post.joined rules.laws rules.cells rules.theory check wfs place fresh facts
      carried (List.all_eq_true.1 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp joined).1).2)
    exact ⟨_, _, atQ, result.close rules.laws rules.sources, (carry values support).joined contents⟩

/-- An arrival at a loop's header, the first or a later one, from what its
edge gives and the coverage kept from entering the loop. -/
theorem header (rules : CodeRules c derive) {h : HeaderInfo} (edge : SymCode.into c q = .header e eacts h)
    (atE : stateAt c derive e = some est) (atQ : stateAt c derive q = some t)
    (hist : LoopInput (est.applyAll eacts) h (headerInputs c derive q) s b v) (input : out v)
    (available : ReadsAvailable σ (headerValues σ derive (est.applyAll eacts) h) b h.stated
      (FromHeader (est.applyAll eacts) s h b out))
    {first : ArrivalAt σ} {initial : SValuation} (start : HeaderStart row (est.applyAll eacts) v first initial)
    (incoming : AtFormals s v (ValueAt σ row b.store))
    (cuts : HeaderCuts row (est.applyAll eacts) s h (headerInputs c derive q) b v) :
    ∃ r z, ArrivalRecord c derive row q b (FromHeader (est.applyAll eacts) s h b out) r z := by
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
  refine ⟨_, z, lookup, point, values.measures rules.laws raw.raw.wf.wellFormed,
    fun e' acts' h' est' into enter => ?_⟩
  rw [edge] at into
  cases into
  obtain rfl := Option.some.inj (atE.symm.trans enter)
  exact ⟨_, _, raw, saved⟩

end CodeRules

variable {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
  {p : SPt} {a : ArrivalAt σ} {prior : SValuation → Prop}

/-- Every arrival a path reaches is covered under one valuation that types
the measures of the state there. -/
theorem StatePath.record (rules : CodeRules c derive) (path : StatePath c derive row id p a prior) :
    ∃ s v, ArrivalRecord c derive row p a prior s v := by
  induction path with
  | entry p sig a t into atP arr =>
    have m := Measured.entry rules.laws arr
    obtain ⟨lookup, point⟩ := rules.finish atP (by rw [into]; rfl) m
    exact ⟨_, _, lookup, point, (values_entry rules.laws arr (raw_entry_state rules.laws arr.1) m.covered).measures
      rules.laws m.wf.wellFormed, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
  | acts p q a mid b prior out after acts s t _ atP atQ taken support goes ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    rcases goes with ⟨into, rfl, rfl⟩ | ⟨j, fork, inputs, i, into, input, rfl, rfl⟩
    · have ok := rules.intoFormed atQ
      have shape := rules.shape q
      rw [into] at ok shape
      simp only [Into.formedIn, atP, Option.map_some, Option.getD_some] at ok
      obtain ⟨w, m, _, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok shape
      obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) m
      exact ⟨_, w, lookup, point, (carry h.values support).measures rules.laws m.wf.wellFormed,
        fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
    · obtain ⟨r, w, lookup, point, values⟩ := rules.join h.measured into input atP atQ taken h.values support
      exact ⟨r, w, lookup, point, values, fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
  | invariant p q a mid prior out acts s t inv site _ atP atQ taken support into apart available held ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have ok := rules.intoFormed atQ
    have shape := rules.shape q
    rw [into] at ok shape
    simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    obtain ⟨u, m, _, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok.1.1 shape
    have values := carry h.values support
    obtain ⟨w, raw, keep⟩ := m.invariant rules.laws site rules.sound apart available held
      (raw_bases rules.laws m.covered values).1
    obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [into, transferRule, atP, Option.map_some]) raw
    exact ⟨_, w, lookup, point, values.invariant rules.laws m.wf.wellFormed _ inv site keep,
      fun _ _ _ _ h _ => by rw [into] at h; cases h⟩
  | enters p q a mid prior out acts s t info _ atP atQ taken support into fact ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    have ok := rules.intoFormed atQ
    have shape := rules.shape q
    rw [into] at ok shape
    simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    obtain ⟨w, m, _, carry⟩ := h.measured.afterActs rules.laws rules.cells taken ok.1.1.1 shape
    have values := carry h.values support
    obtain ⟨hist, start⟩ := LoopInput.first (nexts := headerInputs c derive q) m values fact.binder fact.summary
      fact.ends fact.batch fact.sources
    exact rules.header into atP atQ hist m.input fact.available start values (fact.cuts w m.input m.covered)
  | repeats p q e a mid prev prior out last acts eacts s t est info _ _ atP atQ atE taken support into next fact
      ih old =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    obtain ⟨t', u, visited⟩ := old
    obtain ⟨first, initial, before, start⟩ := visited.visit _ _ _ _ into atE
    obtain ⟨w, m, _, carry⟩ := h.measured.afterActs rules.laws rules.cells taken
      ((FormsProof.formed_into rules.formed atQ).1 p acts next _ atP) (rules.next q (p, acts) next)
    have values := carry h.values support
    have ok := rules.intoFormed atQ
    rw [into] at ok
    simp only [Into.formedIn, atE, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
    obtain ⟨hist, start⟩ := before.next start (wellFormed_iff.mp (rules.actsWell atE ok.1.1.1)) m
      (List.mem_filterMap.mpr ⟨(p, acts), next, by simp only [atP, Option.map_some]⟩)
      fact.unchanged fact.binder fact.next fact.took fact.step fact.batch fact.sources
    exact rules.header into atE atQ hist m.input fact.available start values (fact.cuts w m.input m.covered)
  | returned p q a a1 a2 b prior args out s t _ atP atQ back cuts ih =>
    obtain ⟨s', v, h⟩ := ih
    obtain rfl := Option.some.inj (h.lookup.symm.trans atP)
    cases back with
    | mk _ _ before after info st _ _ _ _ _ _ _ params result edge atS first call res posts invs last =>
      obtain rfl := Option.some.inj (atS.symm.trans atP)
      have ok := rules.intoFormed atQ
      have shape := rules.shape q
      rw [edge] at ok shape
      simp only [Into.formedIn, atP, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
      obtain ⟨u, arg, _, argsBefore⟩ := h.measured.afterActs rules.laws rules.cells first ok.1.1
        (fun act mem => shape act (List.mem_append_left _ mem))
      obtain ⟨done, passed⟩ := call u arg.input arg.covered
      obtain ⟨z, supply, ret, _⟩ := arg.returned rules.laws ok.1.2 done passed res posts invs
      obtain ⟨w, raw, _, argsAfter⟩ := ret.afterActs rules.laws rules.cells last ok.2
        (fun act mem => shape act (List.mem_append_right _ mem))
      obtain ⟨support, rest⟩ := cuts _ _ _ edge
      obtain ⟨cut, later⟩ := rest u params result arg.input arg.covered done
      have values := supply.values arg rules.laws ok.1.2 done passed (argsBefore h.values support) cut
      obtain ⟨lookup, point⟩ := rules.finish atQ (by simp only [edge, transferRule, atP, Option.map_some]) raw
      exact ⟨_, w, lookup, point, (argsAfter values later).measures rules.laws raw.wf.wellFormed,
        fun _ _ _ _ h _ => by rw [edge] at h; cases h⟩
  | others p a b prior _ plain start place took away ih =>
    obtain ⟨s, v, h⟩ := ih
    have kept := away s h.lookup v h.measured.input h.measured.covered
    exact ⟨s, v, h.lookup, h.measured.others rules.laws start place took kept, values_untouched h.values kept,
      fun e acts info _ into _ => (plain e acts info into).elim⟩

/-- Coverage and typed measures under one valuation, where no later edge is
taken from the arrival. -/
theorem StatePath.covered (rules : CodeRules c derive) (path : StatePath c derive row id p a prior) :
    ∃ s v, stateAt c derive p = some s ∧ prior v ∧ CoversUnder σ s a v ∧ MeasuresTyped σ s v := by
  obtain ⟨s, v, h⟩ := path.record rules
  exact ⟨s, v, h.lookup, h.measured.input, h.measured.covered, h.measured.typed⟩

end Kernel.StateProof
