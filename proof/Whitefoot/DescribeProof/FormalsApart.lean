import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Params
import Whitefoot.DescribeProof.RootsFrom
import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.StateProof.Follows

/-!
# An activation's own bindings are apart from its referents (part L8, #2010)

What a caller passes by reference lies outside the activation it calls, so no
root of a state that stands for no referent is at a place under the root of one a
reference parameter was given to refer to (`Separate`).

- `entry_separate`: at an activation's entry each binding is at its own root in
  the activation, and the store holds no reference of the activation's
  bindings into it (`EntryRecords.OutsideRefs`).
- `act_apart`, `step_apart`, `return_apart`: a transfer keeps it. A declared
  binding's place is fresh (`FreshPlacement`) and the whole of a root, and an
  atomic statement's object is at a store root of its own (`AtomicPlacement`);
  no other transfer places a root (`RootsMade.RootsFrom`).
- `standing_apart`: so it holds where a run of an execution stands.
- `Separate.beside`: a write at a root that stands for no referent reaches
  none (`FollowsProof.Beside`).
-/

namespace Kernel
namespace DescribeProof.FormalsApart

open StateProof RootsMade

variable {σ : StateSetting}

/-! ## Places apart from the referents -/

/-- The place of `r` is under another root of the store than the place of each root
the state observes a referent at. -/
def Off (st : State σ) (a : ArrivalAt σ) (r : String) : Prop :=
  ∀ p, a.place r = some p → ∀ x, HasRoot st x → (st.known.lookup x).isSome = true → ∀ q, a.place x = some q →
    p.root ≠ q.root

/-- Each root the state observes no referent at is apart from every observed
referent (`roots`), and so is the place of every name that stands for no referent
(`values`). The state observes a parameter's referent at the root of its name (`named`),
and any two states of objects that atomic statements opened are apart (`opened`). -/
structure Separate (st : State σ) (a : ArrivalAt σ) : Prop where
  roots : ∀ r, HasRoot st r → st.known.lookup r = none → Off st a r
  values : ∀ r, referentBinding r = none → Off st a r
  named : ∀ x d, st.known.lookup x = some d → x = referentName d.parameter
  opened : ∀ r r', HasRoot st r → HasRoot st r' → st.known.lookup r = none → st.known.lookup r' = none →
    referentBinding r ≠ none → referentBinding r' ≠ none → r ≠ r' → ∀ p q, a.place r = some p → a.place r' = some q →
      p.root ≠ q.root

theorem apart_of_root {p q : Place} (ne : p.root ≠ q.root) : p.overlaps q = false := by
  cases over : p.overlaps q with
  | false => rfl
  | true =>
    unfold Place.overlaps at over
    rw [Bool.or_eq_true] at over
    rcases over with under | under
    · exact absurd (covers_iff.1 under).1.symm ne
    · exact absurd (covers_iff.1 under).1 ne

theorem own_apart {act : ActId} {r : String} {q : Place} (outside : outsideAct act q = true) :
    (Place.binding act r).root ≠ q.root := by
  intro eq
  have eq : q.root = .binding act r := eq.symm
  unfold outsideAct at outside
  rw [eq] at outside
  simp at outside

theorem Separate.within {S T : State σ} {a b : ArrivalAt σ} (h : Separate S a) (from_ : RootsWithin S T)
    (place : b.place = a.place) : Separate T b := by
  have off : ∀ r, Off S a r → Off T b r := by
    intro r apart p hp x has known q hq
    rw [place] at hp hq
    rw [from_.known] at known
    rcases from_.roots x has with old | ⟨_, none_⟩
    · exact apart p hp x old known q hq
    · rw [none_] at known
      cases known
  refine ⟨fun r has unknown => off r ?_, fun r own => off r (h.values r own),
    fun x d found => h.named x d (by rw [← from_.known]; exact found),
    fun r r' has has' none_ none' ref ref' ne p q hp hq => ?_⟩
  · rcases from_.roots r has with old | ⟨own, _⟩
    · exact h.roots r old (by rw [← from_.known]; exact unknown)
    · exact h.values r own
  · rw [from_.known] at none_ none'
    rw [place] at hp hq
    rcases from_.roots r has with old | ⟨own, _⟩
    · rcases from_.roots r' has' with old' | ⟨own, _⟩
      · exact h.opened r r' old old' none_ none' ref ref' ne p q hp hq
      · exact absurd own ref'
    · exact absurd own ref

theorem Separate.along {S T : State σ} {a b : ArrivalAt σ} (h : Separate S a) (from_ : RootsFrom S T)
    (place : b.place = a.place) : Separate T b := h.within from_.toRootsWithin place

/-- A state that differs in one root, which it observes no referent at, keeps
the roots apart where that root's place is apart from the referents. -/
theorem Separate.placed {S T : State σ} {a b : ArrivalAt σ} {root : String} (h : Separate S a)
    (known : ∀ x, x ≠ root → T.known.lookup x = S.known.lookup x) (unknown : T.known.lookup root = none)
    (roots : ∀ r, HasRoot T r → r = root ∨ HasRoot S r ∨ ValueRoot T r)
    (place : ∀ r, r ≠ root → b.place r = a.place r)
    (new : HasRoot T root ∨ referentBinding root = none → ∀ p, b.place root = some p → ∀ x, HasRoot S x →
      (S.known.lookup x).isSome = true → ∀ q, a.place x = some q → p.root ≠ q.root)
    (state : HasRoot T root → ∀ p, b.place root = some p → ∀ x, HasRoot S x → ∀ q, a.place x = some q →
      p.root ≠ q.root) : Separate T b := by
  have formal : ∀ x, HasRoot T x → (T.known.lookup x).isSome = true →
      x ≠ root ∧ HasRoot S x ∧ (S.known.lookup x).isSome = true := by
    intro x has some_
    have ne : x ≠ root := by
      intro eq
      rw [eq, unknown] at some_
      cases some_
    refine ⟨ne, ?_, by rw [← known x ne]; exact some_⟩
    rcases roots x has with eq | old | ⟨_, none_⟩
    · exact absurd eq ne
    · exact old
    · rw [none_] at some_
      cases some_
  have off : ∀ r, (r ≠ root → Off S a r) → (r = root → HasRoot T root ∨ referentBinding root = none) → Off T b r := by
    intro r old here p hp x has some_ q hq
    obtain ⟨ne, hasS, someS⟩ := formal x has some_
    rw [place x ne] at hq
    by_cases eq : r = root
    · exact new (here eq) p (by rw [← eq]; exact hp) x hasS someS q hq
    · rw [place r eq] at hp
      exact old eq p hp x hasS someS q hq
  refine ⟨fun r has none_ => off r (fun ne => ?_) fun eq => .inl (by rw [← eq]; exact has),
    fun r own => off r (fun _ => h.values r own) fun eq => .inr (by rw [← eq]; exact own),
    fun x d found => ?_, fun r r' has has' none_ none' ref ref' ne p q hp hq => ?_⟩
  · rcases roots r has with eq | old | ⟨own, _⟩
    · exact absurd eq ne
    · exact h.roots r old (by rw [← known r ne]; exact none_)
    · exact h.values r own
  · have ne : x ≠ root := by
      intro eq
      rw [eq, unknown] at found
      cases found
    exact h.named x d (by rw [← known x ne]; exact found)
  · have older : ∀ y, HasRoot T y → referentBinding y ≠ none → y ≠ root → HasRoot S y := by
      intro y has ref ne
      rcases roots y has with eq | old | ⟨own, _⟩
      · exact absurd eq ne
      · exact old
      · exact absurd own ref
    by_cases eq : r = root
    · have ne' : r' ≠ root := fun e => ne (eq.trans e.symm)
      rw [place r' ne'] at hq
      rw [eq] at has hp
      exact state has p hp r' (older r' has' ref' ne') q hq
    · rw [place r eq] at hp
      by_cases eq' : r' = root
      · rw [eq'] at has' hq
        exact (state has' q hq r (older r has ref eq) p hp).symm
      · rw [place r' eq'] at hq
        exact h.opened r r' (older r has ref eq) (older r' has' ref' eq') (by rw [← known r eq]; exact none_)
          (by rw [← known r' eq']; exact none') ref ref' ne p q hp hq

/-! ## Acts -/

theorem placed_none {act : Act σ} (keeps : keepsRoots act = true) : FormsProof.placed act = none := by
  cases act <;> first | rfl | cases keeps

theorem act_apart (laws : StateLaws σ) {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation}
    (wf : st.WellFormed = true) (formed : act.formedIn st = true) (taken : ActTaken σ st v a b act)
    (h : Separate st a) : Separate (st.perform act) b := by
  obtain ⟨_, _, others⟩ := FormsProof.act_keeps taken
  by_cases keeps : keepsRoots act = true
  · exact h.along (act_from laws wf formed keeps) (funext fun r => others r (by
      rw [placed_none keeps]
      intro e
      cases e))
  have wf' := (Identities.perform_ok laws wf formed).2
  cases act with
  | declare x root y ver =>
    obtain ⟨p, place, _, _, _, _, _, fresh, _, _, whole, _⟩ := taken
    obtain ⟨_, _, _, hroots, _, _, hknown, hnames⟩ := declare_state formed
    have none_ : (st.perform (.declare x root y ver)).formal? root = none := by
      unfold State.formal?
      rw [hnames]
      simp
    have off : ∀ q, b.place root = some q → ∀ z, HasRoot st z → ∀ q', a.place z = some q' → q.root ≠ q'.root := by
      intro q hq z ⟨u, mem⟩ q' hq' same
      rw [place] at hq
      cases hq
      have under : p.covers q' = true := covers_iff.2 ⟨same.symm, by rw [whole]; exact List.nil_prefix⟩
      have apart := fresh (z, u) mem q' hq'
      rw [overlaps_comm] at apart
      exact Bool.false_ne_true ((Bool.or_eq_false_iff.1 apart).1.symm.trans under)
    refine h.placed (root := root) (fun r _ => by rw [hknown]) ((Iterations.formal?_known wf' root).symm.trans none_)
      (fun r ⟨u, mem⟩ => ?_)
      (fun r ne => others r fun e => ne (Option.some.inj (show some root = some r from e)).symm)
      (fun _ q hq z has _ q' hq' => off q hq z has q' hq') fun _ => off
    rw [hroots] at mem
    rcases List.mem_cons.1 mem with eq | old
    · cases eq
      exact .inl rfl
    · exact .inr (.inl ⟨u, (List.mem_filter.1 old).1⟩)
  | atomic root ver ty site =>
    obtain ⟨p, ⟨place, apart⟩, _⟩ := taken
    obtain ⟨hknown, hroots, _⟩ := atomic_from st root ver ty site
    have off : ∀ q, b.place root = some q → ∀ z, HasRoot st z → ∀ q', a.place z = some q' → q.root ≠ q'.root := by
      intro q hq z ⟨u, mem⟩ q' hq'
      rw [place] at hq
      cases hq
      have one := List.all_eq_true.1 (show st.roots.all _ = true from apart) (z, u) mem
      dsimp only at one
      rw [hq', Bool.and_eq_true] at one
      have ne : q'.root ≠ p.root := by simpa using one.1
      exact ne.symm
    exact h.placed (root := root) (fun r ne => by rw [hknown]; exact StateProof.lookup_filter_ne root r ne _)
      (by rw [hknown]; exact lookup_off _ fun e mem => by simpa using (List.mem_filter.1 mem).2) hroots
      (fun r ne => others r fun e => ne (Option.some.inj (show some root = some r from e)).symm)
      (fun _ q hq z has _ q' hq' => off q hq z has q' hq') fun _ => off
  | leave root =>
    have same := taken.1
    have gone : ¬ HasRoot (st.perform (.leave root)) root := by
      intro ⟨u, mem⟩
      have mem : (root, u) ∈ st.roots.filter (·.1 != root) := mem
      have off := (List.mem_filter.1 mem).2
      simp at off
    refine h.placed (root := root) (fun r ne => StateProof.lookup_filter_ne root r ne st.known)
      (show (st.known.filter (·.1 != root)).lookup root = none from
        lookup_off _ fun e mem => by simpa using (List.mem_filter.1 mem).2)
      (fun r ⟨u, mem⟩ => .inr (.inl ⟨u, (List.mem_filter.1 (show (r, u) ∈ st.roots.filter (·.1 != root) from mem)).1⟩))
      (fun r _ => congrArg (·.place r) same)
      (fun has q hq z hz some_ q' hq' => ?_) fun has => absurd has gone
    rcases has with has | own
    · exact absurd has gone
    · exact h.values root own q ((congrArg (·.place root) same).symm.trans hq) z hz some_ q' hq'
  | _ => exact (keeps rfl).elim

/-- Acts that some valuation is admitted after keep the entry store, and keep
the roots apart. -/
theorem acts_apart (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) :
    st.WellFormed = true → st.actsFormed acts = true → (∃ w, out w) →
      b.entry = a.entry ∧ (Separate st a → Separate (st.applyAll acts) b) := by
  induction acts generalizing st a prior with
  | nil =>
    cases taken
    exact fun _ _ _ => ⟨rfl, id⟩
  | cons act acts ih =>
    obtain ⟨_, _, head, rest⟩ := FormsProof.taken_split [act] taken
    intro wf formed ⟨w, hw⟩
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := (Identities.perform_ok laws wf formed.1).2
    obtain ⟨u, admitted, _⟩ := Identities.acts_keep laws rest wf' formed.2 w hw
    obtain ⟨_, _, _, _, _, one, _⟩ := FormsProof.from_one head u admitted
    obtain ⟨entry, separate⟩ := ih rest wf' formed.2 ⟨w, hw⟩
    exact ⟨entry.trans (FormsProof.act_keeps one).1, fun h => separate (act_apart laws wf formed.1 one h)⟩

/-! ## Transfers -/

section Code

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- The transfer into a point that has a state is formed with the states of its
next-header inputs. -/
theorem formed_nexts (formed : CodeFormed σ c derives) {q : SPt} {T : State σ} (state : stateAt c derives q = some T) :
    Into.formedIn derives (stateAt c derives)
      ((SymCode.nextInputs c q).filterMap fun (p, acts) => (stateAt c derives p).map (·.applyAll acts))
      (SymCode.into c q) = true := by
  have here := formed.2 q (Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  exact here.2

/-- The state on entering a loop has no root that a next iteration's has not,
and observes the same referents. -/
theorem entering_from {h : HeaderInfo} {E N : State σ} {nexts : List (State σ)} (formed : h.formedIn E nexts = true)
    (mem : N ∈ nexts) : RootsWithin N E := by
  have ok := HeaderSummary.headerFormed_of formed
  refine ⟨(JoinStages.sameFormals_eq (ok.formals N mem)).symm, fun r ⟨u, hm⟩ => ?_⟩
  obtain ⟨_, _, _, found, _⟩ := ok.incoming N mem r u hm
  exact .inl (hasRoot_of found)

/-- One transfer of a run keeps the entry store, and keeps the roots apart. -/
theorem step_apart (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    (own : ∀ q p acts h, SymCode.into c q = .header p acts h → HeaderCounters.OwnCounter h) {p q : SPt}
    {a b : ArrivalAt σ} {prior after : SValuation → Prop} {T : State σ} (step : SymStep c derives p a prior q b after)
    (state : stateAt c derives q = some T) (some_ : ∃ v, after v ∧ CoversUnder σ T b v) :
    b.entry = a.entry ∧ ((∀ st, stateAt c derives p = some st → Separate st a) → Separate T b) := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  obtain ⟨back, _⟩ := FormsProof.formed_into formed state
  have formedIn := formed_nexts formed state
  subst eq
  obtain ⟨w, from_, covers⟩ := some_
  obtain ⟨_, _, _, headerWF, _, invariantWF, joinWF⟩ := transfersExtend σ derives laws
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    obtain ⟨entry, separate⟩ := acts_apart laws taken (wf _ _ at_) formedIn ⟨w, from_⟩
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn).2
    exact ⟨entry, fun h => (separate (h st at_)).along (measures_from laws grown) rfl⟩
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : joinFormed j fs sts = true :=
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joined).1).1
      rw [Option.some.injEq] at made
      subst made
      have formedEach : ∀ y ∈ inputs, ∀ s, stateAt c derives y.1 = some s → s.actsFormed y.2 = true := by
        intro y hy s hs'
        have one := List.all_eq_true.1 each y hy
        change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [hs'] at one
        exact one
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact (Identities.acts_ok laws y.2 s0 (wf _ _ h0) (formedEach y hy s0 h0)).2
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have possible := FormsProof.input_possible laws joined wfs place covers (by simp)
      obtain ⟨u, hu, _⟩ := from_
      obtain ⟨entry, separate⟩ := acts_apart laws taken (wf _ _ at_)
        (formedEach _ (List.mem_of_getElem? input) st at_) ⟨u, hu⟩
      exact ⟨entry, fun h => (separate (h st at_)).along
        ((join_from laws joined wfs place possible).trans (measures_from laws (joinWF j fs sts joined wfs).1)) rfl⟩
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    have counter := own _ _ _ _ into
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, _⟩ := from_
    obtain ⟨entry, separate⟩ := acts_apart laws taken (wf _ _ at_) formedIn.1.1.1 ⟨u, hu⟩
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1.1).2
    have entered := headerWF (st.applyAll acts) info _ grown formedIn.1.1.2
    exact ⟨entry, fun h => (separate (h st at_)).along
      ((header_from laws derives grown formedIn.1.1.2 counter).trans (measures_from laws entered.2.2.2.2.2)) rfl⟩
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    have counter := own _ _ _ _ into
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, _⟩ := from_
    obtain ⟨entry, separate⟩ := acts_apart laws taken (wf _ _ at_) (back _ _ next st at_) ⟨u, hu⟩
    have enters := (Identities.acts_ok laws eacts est (wf _ _ entering) formedIn.1.1.1).2
    have entered := headerWF (est.applyAll eacts) info _ enters formedIn.1.1.2
    have again : RootsWithin (st.applyAll acts) (est.applyAll eacts) :=
      entering_from formedIn.1.1.2 (List.mem_filterMap.2 ⟨(p, acts), next, by
        show (stateAt c derives p).map (·.applyAll acts) = _
        rw [at_]
        rfl⟩)
    exact ⟨entry, fun h => (separate (h st at_)).within
      (again.trans ((header_from laws derives enters formedIn.1.1.2 counter).trans
        (measures_from laws entered.2.2.2.2.2)).toRootsWithin) rfl⟩
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, _⟩ := from_
    obtain ⟨entry, separate⟩ := acts_apart laws taken (wf _ _ at_) formedIn.1.1 ⟨u, hu⟩
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1).2
    exact ⟨entry, fun h => (separate (h st at_)).along
      ((invariant_from laws derives grown inv site).trans
        (measures_from laws (invariantWF (st.applyAll acts) inv site grown).2)) rfl⟩

/-- A call's return keeps the caller's entry store, and keeps its roots
apart. -/
theorem return_apart (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt}
    {a a1 a2 b : ArrivalAt σ} {prior args after : SValuation → Prop} {T : State σ}
    (back : SymReturn c derives p a prior a1 args a2 q b after) (state : stateAt c derives q = some T)
    (some_ : ∃ v, after v) :
    b.entry = a.entry ∧ ((∀ st, stateAt c derives p = some st → Separate st a) → Separate T b) := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  have formedIn := formed_nexts formed state
  subst eq
  obtain ⟨w, from_⟩ := some_
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result into at_ taken returned _ _ _ rest =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨formedPre, formedCall⟩, formedPost⟩ := formedIn
    have grown := (Identities.acts_ok laws pre st (wf _ _ at_) formedPre).2
    have called := ((transfersExtend σ derives laws).2.2.2.2.1 (st.applyAll pre) info grown formedCall).2
    have after_ := (Identities.acts_ok laws post _ called formedPost).2
    obtain ⟨_, ⟨⟨v1, hv1, covers1, _⟩, _, _⟩, _⟩ := Identities.acts_keep laws rest called formedPost w from_
    obtain ⟨entry1, separate1⟩ := acts_apart laws taken (wf _ _ at_) formedPre ⟨v1, hv1⟩
    obtain ⟨entry2, separate2⟩ := acts_apart laws rest called formedPost ⟨w, from_⟩
    obtain ⟨entry, place, _⟩ := (returned v1 hv1 covers1).1.1
    exact ⟨entry2.trans (entry.trans entry1), fun h =>
      (separate2 ((separate1 (h st at_)).along (call_from laws grown formedCall) place)).along
        (measures_from laws after_) rfl⟩

end Code

/-! ## An activation's entry -/

theorem addMapped_from (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : RootsFrom st (st.addMapped id s m src route) := by
  unfold State.addMapped
  split
  · exact addRead_from _ _ _ _ _ _
  · exact .refl st

/-- The entry state has the roots of the parameters and their referents. -/
theorem entry_from (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    RootsFrom (entryRoots σ sig) (stateAtEntry σ sig) := by
  rw [stateAtEntry_eq]
  have read := from_quiet (Extend.valuesFor_inv laws (Extend.wellFormed_iff.1 (entryRoots_wellFormed laws formed))
    (entryNames σ sig) (entryRoots σ sig).rootVer (some (entryUses σ sig))).quiet
  refine (read.trans (foldl_from (fun s a => ?_) _ _)).trans (foldl_from (fun s a => ?_) _ _)
  · obtain ⟨_, _⟩ := a
    exact addMapped_from _ _ _ _ _ _
  · obtain ⟨_, _⟩ := a
    exact addMapped_from _ _ _ _ _ _

/-- Where a store holds no reference of an activation's bindings into the
activation, a reference one of them holds there was captured outside it. -/
theorem captured_outside {s : Store} {act : ActId} {y : String} {h : Held} {ty : σ.Ty} {mode : Option RangeMode}
    {q : Place} (outside : EntryRecords.OutsideRefs s act) (get : s.root? (.binding act y) = some h)
    (typed : captureTyped σ ty mode s q h = true) : outsideAct act q = true := by
  cases h with
  | owned _ => cases typed
  | ref q0 ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    have all := (outside y _ [q0] get rfl).1
    rw [typed.1.2]
    exact List.all_eq_true.1 all q0 List.mem_cons_self
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
    have all := (outside y _ es get rfl).2
    rw [typed.1.1.1.2]
    exact List.all_eq_true.1 all b.toPlace (by simp [Held.support, RefSupport.places, Held.base])

theorem listed_known {β : Type} {k : String} {b : β} : ∀ l : List (String × β), (k, b) ∈ l →
    (l.lookup k).isSome = true
  | [], mem => by cases mem
  | (y, c) :: l, mem => by
    rw [List.lookup_cons]
    cases same : k == y with
    | true => rfl
    | false =>
      rcases List.mem_cons.1 mem with eq | later
      · cases eq
        simp at same
      · exact listed_known l later

theorem entry_separate {sig : EntrySig σ} {a : ArrivalAt σ} {act : ActId} (arrival : EntryArrival σ sig a)
    (places : a.place = placesAt a.entry [] act referentBinding) (outside : EntryRecords.OutsideRefs a.entry act)
    (own : ∀ p ∈ sig.params, referentBinding p.1 = none) : Separate (entryRoots σ sig) a := by
  obtain ⟨formed, same, _, params, _⟩ := arrival
  have shape := entryRoots_shape formed
  have place : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r) := by
    intro r none_
    rw [places]
    unfold placesAt
    rw [none_]
  have out : ∀ x, ((entryRoots σ sig).known.lookup x).isSome = true → ∀ q, a.place x = some q →
      outsideAct act q = true := by
    intro x known q at_
    obtain ⟨d, found⟩ := Option.isSome_iff_exists.1 known
    have mem := mem_of_lookup _ found
    rw [shape.known] at mem
    obtain ⟨⟨y, ty, isRef⟩, hm, eq⟩ := List.mem_map.1 mem
    obtain ⟨hp, ref⟩ := List.mem_filter.1 hm
    have hp := List.mem_reverse.1 hp
    have ref : isRef = true := ref
    subst ref
    have eq : referentName y = x := congrArg Prod.fst eq
    obtain ⟨p, h, hplace, get, _, _, refs⟩ := params y ty true hp
    obtain ⟨_, q', rty, hq', _, typed⟩ := refs rfl
    rw [eq, at_] at hq'
    cases hq'
    rw [place y (own _ hp)] at hplace
    cases hplace
    rw [← same] at get
    exact captured_outside outside get typed
  have off : ∀ r, referentBinding r = none → Off (entryRoots σ sig) a r := by
    intro r none_ p hp x _ known q hq
    rw [place r none_] at hp
    cases hp
    exact own_apart (out x known q hq)
  have plain : ∀ r, HasRoot (entryRoots σ sig) r → (entryRoots σ sig).known.lookup r = none →
      referentBinding r = none := by
    intro r ⟨ver, mem⟩ unknown
    rw [shape.roots] at mem
    obtain ⟨⟨y, ty, isRef⟩, hm, here⟩ := List.mem_flatMap.1 mem
    have hp := List.mem_reverse.1 hm
    cases isRef with
    | false =>
      simp only [paramRoots, List.mem_singleton, Prod.mk.injEq] at here
      rw [here.1]
      exact own _ hp
    | true =>
      simp only [paramRoots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at here
      rcases here with here | here
      · rw [here.1]
        exact own _ hp
      · have known : (referentName y, formalReads σ sig y) ∈ (entryRoots σ sig).known := by
          rw [shape.known]
          exact List.mem_map.2 ⟨(y, ty, true), List.mem_filter.2 ⟨hm, rfl⟩, rfl⟩
        have some_ := listed_known _ known
        rw [← here.1, unknown] at some_
        cases some_
  refine ⟨fun r has unknown => off r (plain r has unknown), off, fun x d found => ?_,
    fun r _ has _ none_ _ ref _ _ _ _ _ _ => absurd (plain r has none_) ref⟩
  have mem := mem_of_lookup _ found
  rw [shape.known] at mem
  obtain ⟨⟨y, ty, isRef⟩, _, eq⟩ := List.mem_map.1 mem
  cases eq
  rfl

/-! ## A run of an execution -/

section Runs

variable {R : Reader} {src : SourceProgram}

/-- What the runs of an accepted program's symbolic code are known to have:
each state is well formed and covers the arrivals that reach it. -/
structure RunsKnown (R : Reader) (src : SourceProgram) : Prop where
  laws : StateLaws (R.setting src)
  reads : R.Reads src
  formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)
  states : ∀ p st, R.stateAt src p = some st → st.WellFormed = true
  covered : ∀ p a inputs, R.Run src p a inputs → ∃ st v, R.stateAt src p = some st ∧ inputs v ∧
    CoversUnder (R.setting src) st a v

theorem runsKnown (covered : StepStaysCovered) (formed : AcceptedCodeFormed) {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : StaticPremises w permits src env start received) : RunsKnown R src where
  laws := h.laws
  reads := h.reads
  formed := formed R src h.accepts h.reads
  states := Formed.accepted_wellFormed R src h.accepts h.reads h.laws
  covered := fun p a inputs run => by
    obtain ⟨st, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a inputs
      h.laws h.sound h.accepts.headers (formed R src h.accepts h.reads) run
    exact ⟨st, v, state, holds, covers⟩

theorem traced_apart (know : RunsKnown R src) {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (traced : R.Traced src s act ms p a inputs) :
    EntryRecords.OutsideRefs a.entry act → ∀ T, R.stateAt src p = some T → Separate T a := by
  induction traced with
  | entry ms p sig a into arrival at_ =>
    intro outside T state
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
    rw [into] at made
    simp only [transferRule, Option.some.injEq] at made
    subst made
    subst eq
    obtain ⟨_, _, _, _, places⟩ := at_
    obtain ⟨f, hf, found⟩ := HeaderCounters.entry_own know.reads into
    obtain ⟨sig', found', _, names, _⟩ := know.reads.entry f hf
    rw [found] at found'
    cases found'
    have own : ∀ p ∈ sig.params, referentBinding p.1 = none := fun p mem =>
      (FormsProof.params_own know.reads hf p.1 (by rw [← names]; exact List.mem_map_of_mem mem)).1
    exact ((entry_separate arrival places outside own).along (entry_from know.laws arrival.1) rfl).along
      (measures_from know.laws (entryWellFormed _ know.laws sig arrival.1)) rfl
  | along ms p q a b before after _ step run ih =>
    intro outside T state
    obtain ⟨T', v, state', holds, covers⟩ := know.covered q b after run
    rw [state] at state'
    cases state'
    obtain ⟨entry, separate⟩ := step_apart know.laws know.formed know.states
      (fun _ _ _ _ into => HeaderCounters.header_own know.reads into) step state ⟨v, holds, covers⟩
    exact separate (ih (by rw [← entry]; exact outside))
  | returned ms p q a b before after a1 args a2 earlier back _ ih =>
    intro outside T state
    obtain ⟨_, v, _, holds, _⟩ := know.covered q b after (return_run (traced_run earlier) back)
    obtain ⟨entry, separate⟩ := return_apart know.laws know.formed know.states back state ⟨v, holds⟩
    exact separate (ih (by rw [← entry]; exact outside))
  | later m ms p a inputs _ ih => exact ih
  | settles m prior f a inputs _ _ _ keeps _ _ ih =>
    intro outside T state
    exact (ih (by rw [← keeps.1]; exact outside) T state).along (.refl T) keeps.2.1

/-- Where a run of an activation stands, its own bindings are apart from the
places its reference parameters were given. -/
theorem standing_apart (know : RunsKnown R src) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (standing : R.Standing src m prior s act p a inputs) (outside : EntryRecords.OutsideRefs a.entry act)
    {T : State (R.setting src)} (state : R.stateAt src p = some T) : Separate T a := by
  obtain ⟨a0, traced, same | ⟨_, _, _, _, _, settles, _⟩⟩ := standing
  · rw [same] at outside ⊢
    exact traced_apart know traced outside T state
  · exact (traced_apart know traced (by rw [← settles.1]; exact outside) T state).along (.refl T) settles.2.1

end Runs

/-! ## A write at an own binding -/

/-- The places a captured reference holds are the place it was captured at or
under it. -/
theorem held_covered {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {p : Place} :
    ∀ {h : Held}, captureTyped σ ty mode s p h = true → ∀ q ∈ heldPlaces h, p.covers q = true
  | .owned _, h, _, _ => by cases h
  | .ref q0 _, h, q, mem => by
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.mem_singleton.mp mem, h.1.2]
    exact covers_self q0
  | .range b es _, h, q, mem => by
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    cases elem : σ.element ty with
    | none => simp [elem] at h
    | some el =>
      have each := h.2
      rw [elem] at each
      have each' : (es.all fun q => b.covers q && (ownedAt s q).any (fun w => typedHeld σ (.owned w) el)) = true := each
      rw [h.1.1.1.2]
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each' q mem)).1

theorem Separate.beside (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation} (h : Separate st a)
    (wf : st.WellFormed = true) (cover : CoversUnder σ st a v) (rooted : st.formalsRooted = true) :
    FollowsProof.Beside st a := by
  intro r ver mem none_ p hp root mem' d formal c cap e inside
  obtain ⟨x, o⟩ := root
  have formal : st.formal? x = some d := formal
  have unknown := (Iterations.formal?_known wf r).symm.trans none_
  obtain ⟨q, hq, agree⟩ := cover.2.2.2.1 (x, o) mem'
  dsimp only at hq agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨c', ty, F⟩ := Iterations.formalParts_of laws agree
  have held : a.capture d = some c' :=
    (Writes.parameters_held cover rooted mem' formal d.parameter List.mem_cons_self).2.trans F.parameter
  rw [cap] at held
  cases held
  have known : (st.known.lookup x).isSome = true := by
    rw [← Iterations.formal?_known wf x, formal]
    rfl
  have apart := h.roots r ⟨ver, mem⟩ unknown p hp x ⟨o, mem'⟩ known q hq
  exact apart_of_covers (apart_of_root apart.symm) (held_covered F.held e inside)

end DescribeProof.FormalsApart
end Kernel
