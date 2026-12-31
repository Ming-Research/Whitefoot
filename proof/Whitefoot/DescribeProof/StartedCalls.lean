module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.Runs
public import Whitefoot.StateProof.Identities
public import Whitefoot.StateProof.Measures
public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeStatements.StartedCalls

/-!
# The arguments of a started call keep their values (part L8, #1994)

The row that joins a started call evaluates none of its arguments [WAIT-3]:
the start did, and the join reads their names. A name holds at the join what
the started function was given, as no transfer between the two changes what a
name stands for (`KeepsNames`), nor the content of an older value
(`KeepsInputs`).

- `state_made`: the state at a point is what the point's rule gives of the
  states before it, in the whole table.
- `arriving_back`, `holds_step`: over one transfer the content of a name is kept. A join has
  the name where the basis does not leave out the input the run came by, which
  a covered arrival gives. A header keeps the entering state's values alone,
  so its next iteration needs that the entering state has the name.
- `holds_return`: so it is over a call's return.
- `step_kept`: of the arguments of a call the activation started and is in the
  reach of, `Reader.StartsPrecede` gives what the header needs.
-/

@[expose] public section


namespace Kernel

open StateProof

namespace FormsProof

variable {σ : StateSetting}

/-! ## A larger state holds what a smaller one held -/

/-- Both states are well formed, and the second has the first's values, each
name standing for the same one. -/
structure Grows (st T : State σ) : Prop where
  one : st.WellFormed = true
  two : T.WellFormed = true
  nodes : ∀ n ∈ st.nodes, n ∈ T.nodes
  names : KeepsNames st T

theorem Grows.trans {st T U : State σ} (h : Grows st T) (h' : Grows T U) : Grows st U :=
  ⟨h.one, h'.two, fun n mem => h'.nodes n (h.nodes n mem), h.names.trans h'.names⟩

theorem Grows.holds {st T : State σ} (g : Grows st T) {v w : SValuation} (keeps : KeepsInputs st v w) {x : String}
    {h : Held} (value : contentIn (evalAll σ v st) (st.canon x) = some h) :
    contentIn (evalAll σ w T) (T.canon x) = some h := by
  obtain ⟨n, mem, eq⟩ := node_of_content value
  rw [g.names.canon (known_of_content value), ← eq, content_sub w g.one g.two g.nodes n mem, ← keeps n mem, eq]
  exact value

theorem Grows.acts (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) : Grows st (st.applyAll acts) :=
  have ok := Identities.acts_ok laws acts st wf formed
  ⟨wf, ok.2, ok.1, keepsNames_acts laws acts wf formed⟩

theorem Grows.measures (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) : Grows st st.readMeasures :=
  have more := StateProof.measuresCover laws wf
  ⟨wf, more.1, more.2.1.1.1, keepsNames_readMeasures st⟩

/-! ## The state of a point in the whole table -/

theorem mapM_get {α β : Type} {g : α → Option β} : ∀ (l : List α) (r : List β), l.mapM g = some r →
    ∀ (i : Nat) (x : α), l[i]? = some x → ∃ y, g x = some y ∧ r[i]? = some y
  | [], _, _, _, _, here => by simp at here
  | a :: l, r, h, i, x, here => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        cases i with
        | zero =>
          rw [List.getElem?_cons_zero, Option.some.injEq] at here
          exact ⟨b, here ▸ ha, rfl⟩
        | succ i =>
          rw [List.getElem?_cons_succ] at here ⊢
          exact mapM_get l bs hl i x here

theorem mapM_from {α β : Type} {g : α → Option β} : ∀ (l : List α) (r : List β), l.mapM g = some r →
    ∀ y ∈ r, ∃ x ∈ l, g x = some y
  | [], r, h, y, mem => by
    simp at h
    subst h
    cases mem
  | a :: l, r, h, y, mem => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM g with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        rcases List.mem_cons.1 mem with rfl | mem
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, eq⟩ := mapM_from l bs hl y mem
          exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

/-- A transfer looks up the points its state is computed from, and no other. -/
theorem transfer_congr {derives : State σ → Obligation → Bool} {l l' : SPt → Option (State σ)} {i : Into σ SPt}
    (same : ∀ d ∈ i.deps, l d = l' d) : transfer σ derives l i = transfer σ derives l' i := by
  unfold transfer
  congr 1
  cases i with
  | entry sig => rfl
  | step p acts => simp only [transferRule, same p List.mem_cons_self]
  | join j f ins =>
    have looks : ∀ (ins : List (SPt × List (Act σ))), (∀ x ∈ ins, l x.1 = l' x.1) →
        ins.mapM (fun ((p, acts) : SPt × List (Act σ)) => (l p).map fun (st : State σ) => st.applyAll acts) =
          ins.mapM (fun ((p, acts) : SPt × List (Act σ)) => (l' p).map fun (st : State σ) => st.applyAll acts) := by
      intro ins
      induction ins with
      | nil => intro _; rfl
      | cons x more ih =>
        intro each
        simp only [List.mapM_cons, each x List.mem_cons_self, ih fun y hy => each y (List.mem_cons_of_mem _ hy)]
    have all := looks ins fun x hx => same x.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
    simp only [transferRule, same f List.mem_cons_self, all]
  | header p acts h => simp only [transferRule, same p List.mem_cons_self]
  | continuation p before info after => simp only [transferRule, same p List.mem_cons_self]
  | invariant p acts inv site => simp only [transferRule, same p List.mem_cons_self]

/-- For a single computed state, only its own dependencies need to
precede the point. This also applies to a partial topological order. -/
theorem state_made_at {c : SrcCode σ} {derives : State σ → Obligation → Bool} {p : SPt}
    (nodup : (SymCode.order c).Nodup)
    (before : ∀ pre post, SymCode.order c = pre ++ p :: post → ∀ d ∈ (SymCode.into c p).deps, d ∈ pre)
    {st : State σ} (state : stateAt c derives p = some st) :
    transfer σ derives (stateAt c derives) (SymCode.into c p) = some st := by
  have mem : p ∈ SymCode.order c := (DescribeProof.Formed.states_fed c derives p st state).1
  let next := fun (acc : List (SPt × State σ)) (p : SPt) =>
    match transfer σ derives (fun q => acc.lookup q) (SymCode.into c p) with
    | some st => (p, st) :: acc
    | none => acc
  have unfolded : statesOf c derives = (SymCode.order c).foldl next [] := by
    unfold statesOf
    congr 1
  have keeps : ∀ (post : List SPt) (acc : List (SPt × State σ)) (d : SPt), d ∉ post →
      (post.foldl next acc).lookup d = acc.lookup d := by
    intro post
    induction post with
    | nil => intro _ _ _; rfl
    | cons p rest ih =>
      intro acc d h
      rw [List.mem_cons, not_or] at h
      rw [List.foldl_cons, ih _ d h.2]
      simp only [next]
      split
      · have : (d == p) = false := by simpa using h.1
        simp [List.lookup, this]
      · rfl
  obtain ⟨pre, post, split_⟩ := List.append_of_mem mem
  have apart := nodup
  rw [split_, List.nodup_append] at apart
  have whole : ∀ d, stateAt c derives d = ((p :: post).foldl next (pre.foldl next [])).lookup d := by
    intro d
    change (statesOf c derives).lookup d = _
    rw [unfolded, split_, List.foldl_append]
  have early : ∀ d ∈ pre, (pre.foldl next []).lookup d = stateAt c derives d := fun d hd =>
    ((whole d).trans (keeps _ _ d fun h => apart.2.2 d hd d h rfl)).symm
  have off : (pre.foldl next []).lookup p = none :=
    keeps pre [] p fun h => apart.2.2 p h p List.mem_cons_self rfl
  have last : (next (pre.foldl next []) p).lookup p = some st := by
    rw [whole p, List.foldl_cons, keeps _ _ p (List.nodup_cons.1 apart.2.1).1] at state
    exact state
  rw [transfer_congr (l' := fun q => (pre.foldl next []).lookup q)
    fun d hd => (early d (before pre post split_ d hd)).symm]
  generalize pre.foldl next [] = states at off last ⊢
  simp only [next] at last
  cases got : transfer σ derives (fun q => states.lookup q) (SymCode.into c p) with
  | none =>
    rw [got] at last
    rw [off] at last
    cases last
  | some new =>
    rw [got] at last
    simp only [List.lookup, beq_self_eq_true] at last
    exact last

/-- The state at a point is what its rule gives of the states before it. -/
theorem state_made {c : SrcCode σ} {derives : State σ → Obligation → Bool} (ordered : SymCode.Ordered c) {p : SPt}
    {st : State σ} (state : stateAt c derives p = some st) :
    transfer σ derives (stateAt c derives) (SymCode.into c p) = some st := by
  exact state_made_at ordered.1 (fun pre post => ordered.2.1 pre p post) state

/-- The transfer into a point that has a state is formed in the states of the
whole table, and so are the acts of each edge back to it. -/
theorem formed_into {c : SrcCode σ} {derives : State σ → Obligation → Bool} (formed : CodeFormed σ c derives)
    {q : SPt} {T : State σ} (state : stateAt c derives q = some T) :
    (∀ p acts, (p, acts) ∈ SymCode.nextInputs c q → ∀ st, stateAt c derives p = some st →
      st.actsFormed acts = true) ∧
      ∃ nexts, Into.formedIn derives (stateAt c derives) nexts (SymCode.into c q) = true := by
  have here := formed.2 q (DescribeProof.Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  refine ⟨fun p acts mem st at_ => ?_, _, here.2⟩
  have one := List.all_eq_true.1 here.1.1 (p, acts) mem
  change (stateAt c derives p).all (·.actsFormed acts) = true at one
  rw [at_] at one
  exact one

/-! ## One transfer -/

/-- Under every valuation `inputs` admits at the point, the name stands for the
value. -/
def NameHolds (c : SrcCode σ) (derives : State σ → Obligation → Bool) (q : SPt) (inputs : SValuation → Prop)
    (x : String) (h : Held) : Prop :=
  ∀ st, stateAt c derives q = some st → ∀ v, inputs v → contentIn (evalAll σ v st) (st.canon x) = some h

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- The basis of a join does not leave out the input by which a covered arrival
came. -/
theorem input_possible (laws : StateLaws σ) {j : String} {fs : State σ} {sts : List (State σ)}
    (joined : joinFormed j fs sts = true) (wfs : ∀ s ∈ sts, s.WellFormed = true) {i : Nat} {s : State σ}
    (place : sts[i]? = some s) {b : ArrivalAt σ} {v : SValuation}
    (covers : CoversUnder σ (join σ j fs sts).readMeasures b v) (took : b.took j = some i) :
    basisContradictory σ s = false := by
  have joinedWF := ((transfersExtend σ (fun _ _ => false) laws).2.2.2.2.2.2 j fs sts joined wfs).1
  have chooses : v.choosesIn (join σ j fs sts) :=
    choosesIn_of_extends (StateProof.measuresCover laws joinedWF).2.1.1 trivial covers.2.2.1
  have some_ : sts ≠ [] := by
    intro none_
    rw [none_] at place
    simp at place
  obtain ⟨k, hk, chose⟩ := chooses _ (JoinStages.join_head (j := j) (fork := fs) some_) rfl
  obtain ⟨⟨k', t⟩, hm, hk'⟩ := List.mem_map.1 hk
  obtain ⟨here, off⟩ := JoinStages.mem_joinRemaining.1 hm
  have mine : v.took j = some i := (congrFun covers.1 j).trans took
  have hk' : k' = k := hk'
  have same : k = i := Option.some.inj (chose.symm.trans mine)
  rw [hk', same, place] at here
  cases here
  exact off

/-- What the transfer from `p` into a point makes of the arrival `a'` and the
valuations `out` that the acts `acts` of its edge leave, from the state `st` at
`p`: `SymStep` without those acts taken. -/
inductive Arriving (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p : SPt) (acts : List (Act σ))
    (st : State σ) (a' : ArrivalAt σ) (out : SValuation → Prop) (q : SPt) : ArrivalAt σ → (SValuation → Prop) → Prop
  | step : SymCode.into c q = .step p acts → Arriving c derives p acts st a' out q a' out
  | join (j : String) (fork : SPt) (inputs : List (SPt × List (Act σ))) (i : Nat) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) →
      Arriving c derives p acts st a' out q { a' with took := fun x => if x == j then some i else a'.took x }
        (fun w => ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) a' v ∧ w = v.atJoin (st.applyAll acts) a' j i)
  | headerEnter (h : HeaderInfo) : SymCode.into c q = .header p acts h →
      Arriving c derives p acts st a' out q a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out)
  | headerNext (e : SPt) (eacts : List (Act σ)) (h : HeaderInfo) (est : State σ) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q → stateAt c derives e = some est →
      Arriving c derives p acts st a' out q a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)
  | invariant (inv : LocalInvariant) (site : String) : SymCode.into c q = .invariant p acts inv site →
      Arriving c derives p acts st a' out q a' (FromInput (st.applyAll acts) a' out)

theorem Arriving.transfer {p q : SPt} {acts : List (Act σ)} {st : State σ} {a a' b : ArrivalAt σ}
    {prior out after : SValuation → Prop} (at_ : stateAt c derives p = some st)
    (taken : ActsTaken σ st acts a a' prior out) (goes : Arriving c derives p acts st a' out q b after) :
    SymStep c derives p a prior q b after := by
  cases goes with
  | step into => exact .step _ _ _ _ _ _ _ _ into at_ taken
  | join j fork inputs i into input => exact .join _ j fork inputs i _ _ _ _ _ _ _ into input at_ taken
  | headerEnter h into => exact .headerEnter _ _ _ h _ _ _ _ _ into at_ taken
  | headerNext e eacts h est into next entering =>
    exact .headerNext _ _ e _ eacts h _ est _ _ _ _ into next entering at_ taken
  | invariant inv site into => exact .invariant _ _ _ inv site _ _ _ _ _ into at_ taken

/-- Every step is the acts of its edge and then its transfer. -/
theorem arriving_of_step {p q : SPt} {a b : ArrivalAt σ} {prior after : SValuation → Prop}
    (step : SymStep c derives p a prior q b after) :
    ∃ acts st a' out, stateAt c derives p = some st ∧ ActsTaken σ st acts a a' prior out ∧
      Arriving c derives p acts st a' out q b after := by
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken => exact ⟨acts, st, _, _, at_, taken, .step into⟩
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    exact ⟨acts, st, a', out, at_, taken, .join j fork inputs i into input⟩
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    exact ⟨acts, st, _, out, at_, taken, .headerEnter info into⟩
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    exact ⟨acts, st, _, out, at_, taken, .headerNext e eacts info est into next entering⟩
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    exact ⟨acts, st, _, out, at_, taken, .invariant inv site into⟩

/-- The acts of a transfer are formed, and each valuation `w` after it comes
from one `u` that the acts leave: `u` covers the arrival they lead to, or the
transfer is a plain step and `u` is `w`; and what a name holds under `u` it
holds under `w`. At a join it takes that the basis does not leave out the input
the run came by, which a covered arrival gives, and at a loop's back edge that
the state on entering has what the name stands for. -/
theorem arriving_back (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {acts : List (Act σ)}
    {st T : State σ} {a' b : ArrivalAt σ} {out after : SValuation → Prop} (at_ : stateAt c derives p = some st)
    (state : stateAt c derives q = some T) (goes : Arriving c derives p acts st a' out q b after)
    (possible : (∀ j fork ins, SymCode.into c q ≠ .join j fork ins) ∨ (∃ v, CoversUnder σ T b v) ∨
      basisContradictory σ (st.applyAll acts) = false) :
    st.actsFormed acts = true ∧ ∀ w, after w → ∃ u, out u ∧
      (CoversUnder σ (st.applyAll acts) a' u ∨ (SymCode.into c q = .step p acts ∧ b = a' ∧ u = w)) ∧
      ∀ x h, (∀ e eacts info est, SymCode.into c q = .header e eacts info → (p, acts) ∈ SymCode.nextInputs c q →
          stateAt c derives e = some est → (∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes) ∧
            (est.applyAll eacts).has ((est.applyAll eacts).canon x) = true ∧
              (est.applyAll eacts).canon x = (st.applyAll acts).canon x) →
        contentIn (evalAll σ u (st.applyAll acts)) ((st.applyAll acts).canon x) = some h →
          contentIn (evalAll σ w T) (T.canon x) = some h := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨back, nexts, formedIn⟩ := formed_into formed state
  subst eq
  obtain ⟨_, _, _, headerWF, _, invariantWF, joinWF⟩ := transfersExtend σ derives laws
  cases goes with
  | step into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have grown := Grows.acts laws (wf _ _ at_) formedIn
    refine ⟨formedIn, fun w from_ => ⟨w, from_, .inr ⟨into, rfl, rfl⟩, fun x h _ value => ?_⟩⟩
    exact (Grows.measures laws grown.two).holds (Identities.keeps_refl _ w) value
  | join j fork inputs i into input =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join σ j fs sts))) = true := joined
      replace joined : joinFormed j fs sts = true := by
        simp only [Bool.and_eq_true] at joined
        exact joined.1.1
      rw [Option.some.injEq] at made
      subst made
      -- Every input's state is well formed.
      have formedEach : ∀ y ∈ inputs, ∀ s, stateAt c derives y.1 = some s → s.actsFormed y.2 = true := by
        intro y hy s hs'
        have one := List.all_eq_true.1 each y hy
        change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [hs'] at one
        exact one
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact (Grows.acts laws (wf _ _ h0) (formedEach y hy s0 h0)).two
      obtain ⟨t, eq, place⟩ := mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      obtain ⟨joinedWF, extends_⟩ := joinWF j fs sts joined wfs
      -- The basis does not leave this input out: the covered arrival took it.
      have possible : basisContradictory σ (st.applyAll acts) = false := by
        rcases possible with plain | ⟨v, covers⟩ | possible
        · exact absurd into (plain _ _ _)
        · exact input_possible laws joined wfs place covers (by simp)
        · exact possible
      have unnamed : (st.applyAll acts).namesJoin j = false := by
        have formed_ := joined
        simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed_
        obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed_
        simpa using (names _ (List.mem_of_getElem? place)).1
      have formedActs := formedEach _ (List.mem_of_getElem? input) st at_
      have grown := Grows.acts laws (wf _ _ at_) formedActs
      have joins : Grows (st.applyAll acts) (join σ j fs sts) :=
        ⟨grown.two, joinedWF, (extends_ i _ place (.inl possible)).1, keepsNames_join laws joined wfs place possible⟩
      refine ⟨formedActs, fun w from_ => ?_⟩
      obtain ⟨u, hu, covers, rfl⟩ := from_
      exact ⟨u, hu, .inl covers, fun x h _ value =>
        (joins.trans (.measures laws joinedWF)).holds (Identities.keeps_atJoin unnamed u a' i) value⟩
  | headerEnter info into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    have grown := Grows.acts laws (wf _ _ at_) formedIn.1.1.1
    have entered := headerWF (st.applyAll acts) info nexts grown.two formedIn.1.1.2
    have header_ : Grows (st.applyAll acts) (header σ derives (st.applyAll acts) info) :=
      ⟨grown.two, entered.2.2.2.2.2, entered.2.2.2.2.1.1.1, keepsNames_header derives _ info⟩
    refine ⟨formedIn.1.1.1, fun w from_ => ?_⟩
    obtain ⟨u, hu, covers, kept, _⟩ := from_
    exact ⟨u, hu, .inl covers, fun x h _ value => (header_.trans (.measures laws header_.two)).holds kept value⟩
  | headerNext e eacts info est into next entering =>
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    have formedActs := back _ _ next st at_
    have grown := Grows.acts laws (wf _ _ at_) formedActs
    have enters := Grows.acts laws (wf _ _ entering) formedIn.1.1.1
    have entered := headerWF (est.applyAll eacts) info nexts enters.two formedIn.1.1.2
    have header_ : Grows (est.applyAll eacts) (header σ derives (est.applyAll eacts) info) :=
      ⟨enters.two, entered.2.2.2.2.2, entered.2.2.2.2.1.1.1, keepsNames_header derives _ info⟩
    refine ⟨formedActs, fun w from_ => ?_⟩
    obtain ⟨u, hu, covers, kept, _⟩ := from_
    refine ⟨u, hu, .inl covers, fun x h loops value => ?_⟩
    obtain ⟨sub, has_, same⟩ := loops e eacts info est into next entering
    obtain ⟨n, mem, named⟩ := node_of_has has_
    rw [← same, ← named, content_sub u enters.two grown.two sub n mem, named] at value
    exact (header_.trans (.measures laws header_.two)).holds kept value
  | invariant inv site into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    have grown := Grows.acts laws (wf _ _ at_) formedIn.1.1
    have stated := invariantWF (st.applyAll acts) inv site grown.two
    have invariant_ : Grows (st.applyAll acts) ((st.applyAll acts).localInvariant derives inv site) :=
      ⟨grown.two, stated.2, stated.1.1.1, keepsNames_invariant derives _ inv site⟩
    refine ⟨formedIn.1.1, fun w from_ => ?_⟩
    obtain ⟨u, hu, covers, kept⟩ := from_
    exact ⟨u, hu, .inl covers, fun x h _ value => (invariant_.trans (.measures laws invariant_.two)).holds kept value⟩

/-- A transfer keeps what a name holds. At a join it takes that the arrival is
covered, and at a loop's back edge that the state on entering has what the
name stands for. -/
theorem holds_step (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {a b : ArrivalAt σ}
    {prior after : SValuation → Prop} {x : String} {h : Held} (step : SymStep c derives p a prior q b after)
    (covered : ∃ st v, stateAt c derives q = some st ∧ CoversUnder σ st b v)
    (loops : ∀ e acts eacts info st est, SymCode.into c q = .header e eacts info →
      (p, acts) ∈ SymCode.nextInputs c q → stateAt c derives e = some est → stateAt c derives p = some st →
      (∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes) ∧
        (est.applyAll eacts).has ((est.applyAll eacts).canon x) = true ∧
          (est.applyAll eacts).canon x = (st.applyAll acts).canon x)
    (holds : NameHolds c derives p prior x h) : NameHolds c derives q after x h := by
  intro T state w from_
  obtain ⟨acts, st, a', out, at_, taken, goes⟩ := arriving_of_step step
  obtain ⟨T', v, found, covers⟩ := covered
  obtain rfl := Option.some.inj (state.symm.trans found)
  obtain ⟨formedActs, each⟩ := arriving_back laws formed wf at_ state goes (.inr (.inl ⟨v, covers⟩))
  obtain ⟨u, hu, _, carries⟩ := each w from_
  obtain ⟨v, hv, keeps⟩ := Identities.acts_keep laws taken (wf _ _ at_) formedActs u hu
  refine carries x h (fun e eacts info est into next entering =>
    loops e acts eacts info st est into next entering at_) ?_
  exact (Grows.acts laws (wf _ _ at_) formedActs).holds keeps (holds st at_ v hv)

/-- A call's return keeps what a name of its caller holds. -/
theorem holds_return (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {a b : ArrivalAt σ}
    {a1 a2 : ArrivalAt σ} {prior args after : SValuation → Prop} {x : String} {h : Held}
    (back : SymReturn c derives p a prior a1 args a2 q b after)
    (holds : NameHolds c derives p prior x h) : NameHolds c derives q after x h := by
  intro T state w from_
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨_, nexts, formedIn⟩ := formed_into formed state
  subst eq
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ taken _ _ _ _ rest =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨formedPre, formedCall⟩, formedPost⟩ := formedIn
    have grown := Grows.acts laws (wf _ _ at_) formedPre
    have called := (transfersExtend σ derives laws).2.2.2.2.1 (st.applyAll pre) info grown.two formedCall
    have call_ : Grows (st.applyAll pre) (callContinuation σ (st.applyAll pre) info) :=
      ⟨grown.two, called.2, called.1.1.1, keepsNames_call _ info⟩
    obtain ⟨w1, ⟨⟨v1, hv1, _, kept⟩, _, _⟩, keeps1⟩ := Identities.acts_keep laws rest call_.two formedPost w from_
    obtain ⟨v, hv, keeps⟩ := Identities.acts_keep laws taken (wf _ _ at_) formedPre v1 hv1
    have after_ := Grows.acts laws call_.two formedPost
    exact (after_.trans (.measures laws after_.two)).holds keeps1
      (call_.holds kept (grown.holds keeps (holds st at_ v hv)))

/-! ## The last act of an edge settles what each valuation holds -/

/-- An edge that has an act settles a value under every valuation its acts
admit, where they settle it under each that covers the arrival: the last act
admits the valuations that agree on its values with one that does. -/
theorem value_everywhere (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) {x : String} {h : Held} :
    acts ≠ [] → st.WellFormed = true → st.actsFormed acts = true → (st.applyAll acts).isVal x = true →
    (∀ w, out w → CoversUnder σ (st.applyAll acts) b w → contentIn (evalAll σ w (st.applyAll acts)) x = some h) →
    ∀ w, out w → contentIn (evalAll σ w (st.applyAll acts)) x = some h := by
  induction taken with
  | nil => intro some_; exact absurd rfl some_
  | cons st act acts a a' a'' prior out _ rest ih =>
    intro _ wf formed value covered
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := (Identities.perform_ok laws wf formed.1).2
    by_cases more : acts = []
    · subst more
      cases rest
      intro w from_
      obtain ⟨v, batch, holds, covers, fresh, one, out⟩ := from_
      obtain ⟨w', covers', out'⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
      have settled := covered w' ⟨v, batch, holds, covers, fresh, one, out'⟩ covers'
      exact ((out.2 x value).symm.trans (out'.2 x value)).trans settled
    · exact ih more wf' formed.2 value covered
  | known st act acts a a' a'' prior y g out known_ _ rest ih =>
    intro _ wf formed value covered
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := (Identities.perform_ok laws wf formed.1).2
    by_cases more : acts = []
    · subst more
      cases rest
      rintro w ⟨⟨v, batch, holds, covers, fresh, one, out⟩, content⟩
      obtain ⟨w', covers', out'⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
      have settled := covered w' ⟨⟨v, batch, holds, covers, fresh, one, out'⟩,
        ((out'.2 y known_).symm.trans (out.2 y known_)).trans content⟩ covers'
      exact ((out.2 x value).symm.trans (out'.2 x value)).trans settled
    · exact ih more wf' formed.2 value covered

end FormsProof

/-! ## The reach of a start -/

namespace DescribeProof

variable {R : Reader} {src : SourceProgram}

/-- What is known of an accepted program's symbolic code: its laws, that it is
formed, and what it has of the calls that are started. -/
structure CodeKnown (R : Reader) (src : SourceProgram) : Prop where
  laws : StateLaws (R.setting src)
  formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)
  states : ∀ p st, R.stateAt src p = some st → st.WellFormed = true
  precede : R.StartsPrecede src
  covered : ∀ p a inputs, R.Run src p a inputs → ∃ st v, R.stateAt src p = some st ∧
    CoversUnder (R.setting src) st a v

theorem codeKnown_of_static (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (started : StartedCallsPrecede)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) : CodeKnown R src where
  laws := laws
  formed := formed R src accepts reads
  states := Formed.accepted_wellFormed R src accepts reads laws
  precede := started formed R src accepts reads laws
  covered := fun p a inputs run => by
    obtain ⟨st, v, state, _, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a inputs
      laws sound accepts.headers (formed R src accepts reads) run
    exact ⟨st, v, state, covers⟩

theorem codeKnown (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (started : StartedCallsPrecede)
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : StaticPremises w permits src env start received) : CodeKnown R src :=
  codeKnown_of_static covered formed started h.accepts h.reads h.laws h.sound

/-- A transfer goes over an edge. -/
theorem edge_of_step {p q : SPt} {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) : R.EdgeTo src p q := by
  cases step with
  | step _ _ acts st _ _ _ _ into _ _ => exact .inl (by rw [into]; exact List.mem_cons_self)
  | join _ j fork inputs i _ acts st _ a' _ out into input _ _ =>
    exact .inl (by rw [into]; exact List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? input))
  | headerEnter _ _ acts h st _ _ _ out into _ _ => exact .inl (by rw [into]; exact List.mem_cons_self)
  | headerNext _ _ e acts eacts h st est _ _ _ out into next _ _ _ => exact .inr ⟨acts, next⟩
  | invariant _ _ acts inv site st _ _ _ out into _ _ => exact .inl (by rw [into]; exact List.mem_cons_self)

theorem leads_of_way {passes : SPt → ArrivalAt (R.setting src) → Prop} {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (way : R.StepWay src passes p a before q b after) : R.Leads src p q := by
  induction way with
  | here p a inputs _ _ => exact .here p
  | last p q a b before after step _ => exact .on p q q (edge_of_step step) (.inl rfl) (.here q)
  | more p q r a b d before here after step _ tag _ ih => exact .on p q r (edge_of_step step) (.inr (.inl tag)) ih

theorem leads_snoc {p r q : SPt} (leads : R.Leads src p r) (between : R.Between src r) (edge : R.EdgeTo src r q) :
    R.Leads src p q := by
  induction leads with
  | here p => exact .on p q q edge (.inl rfl) (.here q)
  | on p x r first inner _ ih =>
    refine .on p x q first (.inr ?_) (ih between edge)
    rcases inner with rfl | inner
    · exact between
    · exact inner

/-- The way from `first` goes on over an edge from the point it stands at. -/
theorem leads_on {first p q : SPt} (came : p = first ∨ (R.Between src p ∧ R.Leads src first p))
    (edge : R.EdgeTo src p q) : R.Leads src first q := by
  rcases came with rfl | ⟨between, leads⟩
  · exact .on p q q edge (.inl rfl) (.here q)
  · exact leads_snoc leads between edge

/-- A transfer on a way between two points in the reach of a start keeps the
arguments of the call it started. -/
theorem step_kept (known : CodeKnown R src) {p0 : SPt} {acts0 : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (given : (p0, acts0, info) ∈ (R.symbolic src).starts) {first last : SPt}
    (from_ : first = p0 ∨ Reader.startReach p0 first = true) (to_ : Reader.startReach p0 last = true) {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop} {args : List (String × Held)}
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) (run : R.Run src q b after)
    (came : p = first ∨ (R.Between src p ∧ R.Leads src first p))
    (goes : q = last ∨ (R.Between src q ∧ R.Leads src q last)) (kept : R.ArgumentsKept src p before info args) :
    R.ArgumentsKept src q after info args := by
  intro y x h named passed
  refine FormsProof.holds_step known.laws known.formed known.states step (known.covered q b after run) ?_
    (kept y x h named passed)
  intro e acts eacts info' st est into next entering at_
  obtain ⟨sub, each⟩ :=
    known.precede.loops p0 acts0 info given first last from_ to_ q p e acts eacts info' st est into next came goes
      entering at_
  exact ⟨sub, each y x named⟩

theorem return_kept (known : CodeKnown R src) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {a1 a2 : ArrivalAt (R.setting src)} {before given after : SValuation → Prop} {info : CallInfo (R.setting src)}
    {args : List (String × Held)}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 given a2 q b after)
    (kept : R.ArgumentsKept src p before info args) : R.ArgumentsKept src q after info args := fun y x h named passed =>
  FormsProof.holds_return known.laws known.formed known.states back (kept y x h named passed)

/-! ## The starts of an execution -/

variable {ms : List (Machine SourcePt)} {s : StrandId} {act : ActId}

/-- A start is a row of a machine before the newest. -/
theorem start_before {m n : Machine SourcePt} {prior later : List (Machine SourcePt)} {g : Frame SourcePt}
    {args : List (String × Held)} {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (row : R.StartRow src (m :: prior) s act n later g args acts info) : (n :: later) <:+ prior := by
  obtain ⟨n', sub, _⟩ := row.before
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with _ rest
    rw [rest]
    exact List.suffix_refl _
  · exact (List.suffix_cons _ _).trans shorter

/-- A start whose row's machine and the one after it are in a beginning of the
execution is a start of that beginning. -/
theorem start_within {ms' : List (Machine SourcePt)} {n : Machine SourcePt} {later : List (Machine SourcePt)}
    {g : Frame SourcePt} {args : List (String × Held)} {acts : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (row : R.StartRow src ms s act n later g args acts info) (sub : ms' <:+ ms)
    (size : later.length + 2 ≤ ms'.length) : R.StartRow src ms' s act n later g args acts info := by
  obtain ⟨⟨n', sub', changed⟩, ready, own, ran, given⟩ := row
  exact ⟨⟨n', List.suffix_of_suffix_length_le sub' sub (by simpa using size), changed⟩, ready, own, ran, given⟩

theorem inReach_within {ms' later : List (Machine SourcePt)} {p : SPt} (reach : Reader.InReach ms s act later p)
    (sub : ms' <:+ ms) : Reader.InReach ms' s act later p :=
  fun n later' sub' => reach n later' (sub'.trans sub)

/-- A strand that keeps its record started nothing in the step. -/
theorem started_same {m m0 : Machine SourcePt} {before : List (Machine SourcePt)} {f : Frame SourcePt}
    {inputs : SValuation → Prop} (same : m.strand? s = m0.strand? s)
    (started : R.StartedHold src (m0 :: before) s f inputs) : R.StartedHold src (m :: m0 :: before) s f inputs := by
  intro n later g args acts info row reach
  refine started n later g args acts info ?_ (inReach_within reach (List.suffix_cons _ _))
  obtain ⟨⟨n', sub, changed⟩, ready, own, ran, given⟩ := row
  refine ⟨⟨n', ?_, changed⟩, ready, own, ran, given⟩
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with one rest
    injection rest with two _
    rw [one, two] at changed
    exact absurd same changed
  · exact shorter

end DescribeProof

end Kernel
