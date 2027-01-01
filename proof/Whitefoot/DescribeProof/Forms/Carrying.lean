module

public import Whitefoot.DescribeProof.Forms.Narrowing
public import Whitefoot.DescribeProof.SiteOnward

/-!
# An arrival along the whole way of an edge (part L8, #2026)

An edge's first acts lead to an arrival, and its leavings are taken over the
transfers of its way (`Legs`). Over the whole way the arrival goes on to the
edge's target, updating its history and choices as each transfer is taken
(`legs_way`): each arrival passed agrees with the moment (`Reader.ValidIn`), the
versions follow the store at the end, and a valuation there comes from one the
first acts leave, which covers their arrival. What a name stands for is kept
over a transfer, where a loop's header has the name (`LoopsHave`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

open StateProof FormsProof

variable {σ : StateSetting}

/-! ## Leavings alone -/

/-- Each of the acts is the leaving of a root. -/
def AllLeave (acts : List (Act σ)) : Prop := ∀ x ∈ acts, ∃ root, x = .leave root

theorem AllLeave.tail {x : Act σ} {acts : List (Act σ)} (all : AllLeave (x :: acts)) : AllLeave acts :=
  fun y mem => all y (List.mem_cons_of_mem x mem)

theorem leavesIn_all {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) : AllLeave gone := by
  induction h with
  | nil _ _ _ => exact fun _ mem => absurd mem List.not_mem_nil
  | cons _ root _ _ _ _ _ _ _ ih =>
    intro x mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨root, rfl⟩
    · exact ih x mem

/-- The leavings change no value and no other name of one. -/
theorem leaves_state : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ S : State σ,
    (S.applyAll gone).nodes = S.nodes ∧ (S.applyAll gone).aliases = S.aliases
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: gone, all, S => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    exact leaves_state all.tail (S.leave root)

theorem leaves_wellFormed : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S : State σ}, S.WellFormed = true →
    (S.applyAll gone).WellFormed = true
  | [], _, _, wf => wf
  | x :: gone, all, S, wf => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    exact leaves_wellFormed all.tail
      (Extend.wellFormed_iff.2 (Extend.leave_wf (Extend.wellFormed_iff.1 wf) root).2)

theorem leaves_covers : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S : State σ} {a : ArrivalAt σ} {v : SValuation},
    CoversUnder σ S a v → CoversUnder σ (S.applyAll gone) a v
  | [], _, _, _, _, h => h
  | x :: gone, all, S, a, v, h => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    exact leaves_covers all.tail (leave_covers_at root h)

theorem leaves_roots : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S : State σ},
    ∀ x ∈ (S.applyAll gone).roots, x ∈ S.roots
  | [], _, _, _, mem => mem
  | x :: gone, all, S, y, mem => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    exact (List.mem_filter.1 (show y ∈ S.roots.filter (·.1 != root) from
      leaves_roots all.tail (S := S.leave root) y mem)).1

/-- States with the same roots and reference parameters have the same after the
same leavings. -/
theorem leaves_same : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S T : State σ}, T.roots = S.roots →
    T.known = S.known →
    (T.applyAll gone).roots = (S.applyAll gone).roots ∧ (T.applyAll gone).known = (S.applyAll gone).known
  | [], _, _, _, roots, known => ⟨roots, known⟩
  | x :: gone, all, S, T, roots, known => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    refine leaves_same all.tail (S := S.leave root) (T := T.leave root) ?_ ?_
    · show T.roots.filter _ = S.roots.filter _
      rw [roots]
    · show T.known.filter _ = S.known.filter _
      rw [known]

theorem Narrows.leaves : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S T : State σ}, Narrows S T →
    Narrows (S.applyAll gone) (T.applyAll gone)
  | [], _, _, _, h => h
  | x :: gone, all, S, T, h => by
    obtain ⟨root, rfl⟩ := all x List.mem_cons_self
    exact Narrows.leaves all.tail (h.leave root)

theorem leave_comm (S : State σ) (x y : String) : (S.leave x).leave y = (S.leave y).leave x := by
  unfold State.leave
  simp only [List.filter_filter]
  congr 1 <;> exact List.filter_congr fun _ _ => Bool.and_comm _ _

/-- Leavings in another order lead to the same state. -/
theorem leaves_perm {gone gone' : List (Act σ)} (perm : gone.Perm gone') :
    AllLeave gone → ∀ S : State σ, S.applyAll gone = S.applyAll gone' := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | cons x _ ih => exact fun all S => ih all.tail (S.perform x)
  | swap x y l =>
    intro all S
    obtain ⟨r, rfl⟩ := all y List.mem_cons_self
    obtain ⟨r', rfl⟩ := all x (List.mem_cons_of_mem _ List.mem_cons_self)
    show ((S.leave r).leave r').applyAll l = ((S.leave r').leave r).applyAll l
    rw [leave_comm]
  | trans first _ ih ih' =>
    exact fun all S => (ih all S).trans (ih' (fun x mem => all x (first.mem_iff.2 mem)) S)

/-! ## What the leavings keep -/

/-- What a valuation keeps in a state it keeps in one with the same values. -/
theorem keeps_nodes {S T : State σ} (same : T.nodes = S.nodes) {u w : SValuation} (keeps : KeepsInputs S u w) :
    KeepsInputs T u w := by
  intro n mem
  rw [evalAll_of_nodes u same, evalAll_of_nodes w same]
  exact keeps n (same ▸ mem)

theorem content_keeps {S : State σ} {u w : SValuation} (keeps : KeepsInputs S u w) {y : String} {h : Held}
    (value : contentIn (evalAll σ u S) y = some h) : contentIn (evalAll σ w S) y = some h := by
  obtain ⟨n, mem, eq⟩ := node_of_content value
  rw [← eq] at value ⊢
  exact (keeps n mem).symm.trans value

theorem leaves_content {gone : List (Act σ)} (all : AllLeave gone) (S : State σ) (v : SValuation) (x : String) :
    contentIn (evalAll σ v (S.applyAll gone)) ((S.applyAll gone).canon x) = contentIn (evalAll σ v S) (S.canon x) := by
  obtain ⟨nodes, aliases⟩ := leaves_state all S
  rw [evalAll_of_nodes v nodes]
  unfold State.canon
  rw [aliases]

/-- A valuation the leavings admit comes from one admitted before them that
covers the arrival there, or there are none. -/
theorem leaves_back {S : State σ} {gone : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ S gone a b prior out) : AllLeave gone → ∀ w, out w →
      ∃ u, prior u ∧ KeepsInputs S u w ∧ (CoversUnder σ S a u ∨ (gone = [] ∧ u = w)) := by
  induction taken with
  | nil st a prior => exact fun _ w hw => ⟨w, hw, Identities.keeps_refl st w, .inr ⟨rfl, rfl⟩⟩
  | cons st act acts a a' a'' prior out _ _ ih =>
    intro all w hw
    obtain ⟨u, from_, keeps, _⟩ := ih all.tail w hw
    obtain ⟨root, rfl⟩ := all act List.mem_cons_self
    obtain ⟨v, hv, covers, keeps'⟩ := fromAct_keeps from_
    exact ⟨v, hv, Identities.keeps_trans keeps' (keeps_nodes (S := st.leave root) rfl keeps), .inl covers⟩
  | known st act acts a a' a'' prior x h out _ _ _ ih =>
    intro all w hw
    obtain ⟨u, ⟨from_, _⟩, keeps, _⟩ := ih all.tail w hw
    obtain ⟨root, rfl⟩ := all act List.mem_cons_self
    obtain ⟨v, hv, covers, keeps'⟩ := fromAct_keeps from_
    exact ⟨v, hv, Identities.keeps_trans keeps' (keeps_nodes (S := st.leave root) rfl keeps), .inl covers⟩

/-- The leavings are taken from a state with fewer roots that has each root whose
binding ends. -/
theorem leavesIn_down {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {gone : List (Act σ)}
    {a b : ArrivalAt σ} (h : LeavesIn act t ends S gone a b) : ∀ {T : State σ}, Narrows S T →
      (∀ x ∈ S.roots, Root.binding act x.1 ∈ ends → ∃ ver, (x.1, ver) ∈ T.roots) → LeavesIn act t ends T gone a b := by
  induction h with
  | nil S a valid => exact fun narrow kept => .nil _ a (valid_down narrow kept valid)
  | cons S root gone a hist b valid left _ ih =>
    intro T narrow kept
    refine .cons T root gone a hist b (valid_down narrow kept valid) (historyLeft_down narrow left)
      (ih (T := T.leave root) (narrow.leave root) fun x mem ended => ?_)
    obtain ⟨here, other⟩ := List.mem_filter.1 (show x ∈ S.roots.filter (·.1 != root) from mem)
    obtain ⟨ver, there⟩ := kept x here ended
    exact ⟨ver, List.mem_filter.2 ⟨there, other⟩⟩

/-- The versions follow the store no differently for another history. -/
theorem versions_history (S : State σ) (v : SValuation) (a : ArrivalAt σ) (h : σ.History) :
    versionsFollow σ S v { a with history := h } = versionsFollow σ S v a := rfl

/-- Where the versions follow the store after all the leavings under each
valuation admitted before them, they do under each one admitted after some. -/
theorem follow_on {act : ActId} {t : Array Event} {ends : List Root} {S : State σ} {now later : List (Act σ)}
    {a c : ArrivalAt σ} {out out1 : SValuation → Prop} (left : LeavesIn act t ends S now a c)
    (taken : ActsTaken σ S now a c out out1) (all : AllLeave later) (wf : (S.applyAll now).WellFormed = true)
    (versions : ∀ v, out v → CoversUnder σ S a v → versionsFollow σ ((S.applyAll now).applyAll later) v a = true) :
    ∀ u, out1 u → CoversUnder σ (S.applyAll now) c u →
      versionsFollow σ ((S.applyAll now).applyAll later) u c = true := by
  intro u hu cover
  obtain ⟨v, hv, keeps, before⟩ := leaves_back taken (leavesIn_all left) u hu
  have covered : CoversUnder σ S a v := by
    rcases before with covers | ⟨none_, same⟩
    · exact covers
    · subst none_
      subst same
      cases taken
      exact cover
  have follows := versions v hv covered
  rw [← versions_history _ v a c.history, ← leavesIn_same left] at follows
  have whole := leaves_wellFormed all wf
  exact follows_same whole whole (fun _ mem => mem) rfl rfl
    (keeps_nodes ((leaves_state all _).1.trans (leaves_state (leavesIn_all left) S).1) keeps) follows
    (leaves_covers all cover)

/-! ## One transfer -/

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- What `StartsPrecede.loops` gives of a transfer from `p` to `q` and a name:
where it is a loop's back edge, the state on entering the loop has what the name
stands for, as `holds_step` asks. -/
def LoopsHave (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p q : SPt) (x : String) : Prop :=
  ∀ e acts eacts info st est, SymCode.into c q = .header e eacts info → (p, acts) ∈ SymCode.nextInputs c q →
    stateAt c derives e = some est → stateAt c derives p = some st →
    (∀ n ∈ (est.applyAll eacts).nodes, n ∈ (st.applyAll acts).nodes) ∧
      (est.applyAll eacts).has ((est.applyAll eacts).canon x) = true ∧
        (est.applyAll eacts).canon x = (st.applyAll acts).canon x

/-- A point the code enters from one with a state has a state. -/
theorem enters_stated (stays : ∀ q, (∃ T, stateAt c derives q = some T) ∨ SymCode.into c q = .step q [])
    {p q : SPt} {acts : List (Act σ)} {st : State σ} (at_ : stateAt c derives p = some st)
    (enters : TransfersInto c p acts q) : ∃ T, stateAt c derives q = some T := by
  refine (stays q).elim id fun alone => ?_
  cases enters with
  | step into =>
    rw [alone] at into
    cases into
    exact ⟨st, at_⟩
  | join _ _ _ _ into _ => rw [alone] at into; cases into
  | headerEnter _ into => rw [alone] at into; cases into
  | headerNext _ _ _ into _ => rw [alone] at into; cases into
  | invariant _ _ into => rw [alone] at into; cases into

/-- An arrival whose acts are taken goes over a transfer into a point that is no
join as it is. -/
theorem enters_arrives (formed : CodeFormed σ c derives) {p q : SPt} {acts : List (Act σ)} {st T : State σ}
    (state : stateAt c derives q = some T) (enters : TransfersInto c p acts q)
    (plain : ∀ j fork ins, SymCode.into c q ≠ .join j fork ins) (a : ArrivalAt σ) (out : SValuation → Prop) :
    ∃ after, Arriving c derives p acts st a out q a after := by
  cases enters with
  | step into => exact ⟨_, .step into⟩
  | join _ _ _ _ into _ => exact absurd into (plain _ _ _)
  | headerEnter info into => exact ⟨_, .headerEnter info into⟩
  | headerNext e eacts info into next =>
    obtain ⟨est, entering⟩ := SiteSteps.header_entered formed into state
    exact ⟨_, .headerNext e eacts info est into next entering⟩
  | invariant inv site into => exact ⟨_, .invariant inv site into⟩

/-- Replay each choice in transfer order. Read markers leave the choices alone. -/
def TookThere (used : List (String × Nat)) (before after : String → Option Nat) : Prop :=
  after = used.foldl (fun t u x => if x == u.1 then some u.2 else t x) before

theorem took_events (log : List EdgeEvent) (before : String → Option Nat) :
    TookThere (chosenInputs log) before (SiteSteps.edgeValuation before log) := by
  induction log generalizing before with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | read _ => exact ih before
    | choose j i => exact ih (fun x => if x == j then some i else before x)

private theorem leaves_basis : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ s : State σ,
    basisContradictory σ (s.applyAll gone) = basisContradictory σ s
  | [], _, _ => rfl
  | a :: _, all, s => by
    obtain ⟨r, rfl⟩ := all a List.mem_cons_self
    exact leaves_basis all.tail (s.leave r)

private theorem leaves_choices {act : ActId} {t : Array Event} {ends : List Root} {S : State σ}
    {gone : List (Act σ)} {a b : ArrivalAt σ} (left : LeavesIn act t ends S gone a b)
    (took : String → Option Nat) :
    LeavesIn act t ends S gone { a with took } { b with took } := by
  induction left with
  | nil _ _ ok => exact .nil _ _ ok
  | cons _ root _ _ hist _ ok left _ ih => exact .cons _ root _ _ hist _ ok left ih

/-- Leaving a binding removes it on both sides of a join. The content
comparison for every surviving version uses the original valuation. -/
private theorem joined_left {S T : State σ} {u w : SValuation} (joined : JoinedContents S T u w)
    (root : String) : JoinedContents (S.leave root) (T.leave root) u w := by
  have formal : ∀ r d, (S.leave root).formal? r = some d → r ≠ root ∧ S.formal? r = some d := by
    intro r d hr
    by_cases eq : r = root
    · rw [eq, left_formal?] at hr
      cases hr
    · rw [leave_formal? eq] at hr
      exact ⟨eq, hr⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun r d hr => joined.entryTy r d (formal r d hr).2, ?_⟩
  · intro r
    by_cases eq : r = root
    · rw [eq, left_formal?, left_formal?]
    · rw [leave_formal? eq, leave_formal? eq, joined.carries.formal]
  · exact fun r d hr => joined.carries.capture r d (formal r d hr).2
  · intro r ver mem some_
    obtain ⟨here, other⟩ := List.mem_filter.mp (show (r, ver) ∈ S.roots.filter (·.1 != root) from mem)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨v, hv⟩ := joined.carries.rooted r ver here (Option.isSome_iff_exists.mpr ⟨d, (formal r d hd).2⟩)
    exact ⟨v, List.mem_filter.mpr ⟨hv, other⟩⟩
  · intro r ver mem
    obtain ⟨here, other⟩ := List.mem_filter.mp (show (r, ver) ∈ T.roots.filter (·.1 != root) from mem)
    obtain ⟨e, he, value⟩ := joined.value r ver here
    have ne : r ≠ root := by simpa using other
    exact ⟨e, (StateProof.lookup_filter_ne root r ne S.roots).trans he, value⟩

private theorem joined_leaves : ∀ {later : List (Act σ)}, AllLeave later →
    ∀ {S T : State σ} {u w : SValuation}, JoinedContents S T u w →
      JoinedContents (S.applyAll later) (T.applyAll later) u w
  | [], _, _, _, _, _, h => h
  | a :: _, all, _, _, _, _, h => by
    obtain ⟨r, rfl⟩ := all a List.mem_cons_self
    exact joined_leaves all.tail (joined_left h r)

private theorem join_pending (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    {p q fk : SPt} {j : String} {ins : List (SPt × List (Act σ))} {i : Nat} {acts : List (Act σ)}
    {st T : State σ} (at_ : stateAt c derives p = some st) (state : stateAt c derives q = some T)
    (into : SymCode.into c q = .join j fk ins) (input : ins[i]? = some (p, acts)) :
    (∀ x ∈ (st.applyAll acts).roots, ∃ ver, (x.1, ver) ∈ T.roots) ∧
    ∀ (a : ArrivalAt σ) (u : SValuation) (later : List (Act σ)), AllLeave later →
      let b := { a with took := fun x => if x == j then some i else a.took x }
      let w := u.atJoin (st.applyAll acts) a j i
      CoversUnder σ T b w → versionsFollow σ ((st.applyAll acts).applyAll later) u a = true →
        versionsFollow σ (T.applyAll later) w b = true := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨_, _, formedIn⟩ := formed_nexts formed state
  subst eq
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
    obtain ⟨joined, roots⟩ := (Bool.and_eq_true _ _).mp joined
    rw [Option.some.injEq] at made
    subst made
    have wfs : ∀ s ∈ sts, s.WellFormed = true := by
      intro s hs'
      obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from ins sts hs s hs'
      obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
      have one := List.all_eq_true.1 each y hy
      change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
      rw [h0] at one
      exact (FormsProof.Grows.acts laws (wf _ _ h0) one).two
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get ins sts hs i _ input
    replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
    rw [at_, Option.map_some, Option.some.injEq] at eq
    subst eq
    have same := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots _ (List.mem_of_getElem? place))).2
    rw [Bool.and_eq_true] at joined
    constructor
    · intro x hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp same x hx)
      exact ⟨v, by rw [(readMeasures_kept _).roots]; exact StateProof.mem_of_lookup _ hv⟩
    intro a u later all b w cover follows
    have unnamed : (st.applyAll acts).namesJoin j = false := by
      have formed_ := joined.1
      simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed_
      obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed_
      simpa using (names _ (List.mem_of_getElem? place)).1
    have contents := joined_leaves all (join_contents laws joined.1 (List.all_eq_true.mp joined.2) wfs place
      (b := b) (by simp [b]) (Identities.keeps_atJoin unnamed u a i) cover)
    refine follows_core (leaves_covers all cover) fun r d ver mem formal => ?_
    rw [contents.carries.formal r] at formal
    obtain ⟨e, root, value⟩ := contents.value r ver mem
    exact root_carried contents.carries (a := a) rfl formal
      (follows_root follows (StateProof.mem_of_lookup _ root)) fun _ _ => .inl value

theorem last_arrives (formed : CodeFormed σ c derives) {p q : SPt} {acts : List (Act σ)} {st T : State σ}
    (state : stateAt c derives q = some T) (enters : TransfersInto c p acts q) {used : Option (String × Nat)}
    (takes : TakesInput c p acts q used) (a : ArrivalAt σ) (out : SValuation → Prop) :
    ∃ took after, TookThere used.toList a.took took ∧ Arriving c derives p acts st a out q { a with took } after := by
  cases used with
  | none =>
    obtain ⟨after, goes⟩ := enters_arrives (st := st) formed state enters takes a out
    exact ⟨a.took, after, rfl, goes⟩
  | some x =>
    obtain ⟨j, i⟩ := x
    obtain ⟨fork, ins, into, input⟩ := takes
    exact ⟨_, _, rfl, .join j fork ins i into input⟩

theorem step_state (formed : CodeFormed σ c derives) {p q : SPt} {acts : List (Act σ)} {st T : State σ}
    (at_ : stateAt c derives p = some st) (state : stateAt c derives q = some T)
    (into : SymCode.into c q = .step p acts) : T = (st.applyAll acts).readMeasures := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  rw [into] at made
  simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
  rw [← eq, made]

/-- A valuation after a transfer whose acts end with the leavings `now` comes from
one the acts before those leave. It covers their arrival where the first covers
the one after the transfer, and what a name stands for is kept. -/
theorem transfer_back (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {made now : List (Act σ)}
    {st T : State σ} {a c' b : ArrivalAt σ} {out out1 after : SValuation → Prop} (at_ : stateAt c derives p = some st)
    (state : stateAt c derives q = some T) (goes : Arriving c derives p (made ++ now) st c' out1 q b after)
    (taken : ActsTaken σ (st.applyAll made) now a c' out out1) (all : AllLeave now)
    (possible : (∀ j fork ins, SymCode.into c q ≠ .join j fork ins) ∨ (∃ v, CoversUnder σ T b v) ∨
      basisContradictory σ ((st.applyAll made).applyAll now) = false) :
    ∀ w, after w → ∃ u, out u ∧ (CoversUnder σ T b w → CoversUnder σ (st.applyAll made) a u) ∧
      ∀ x h, LoopsHave c derives p q x →
        contentIn (evalAll σ u (st.applyAll made)) ((st.applyAll made).canon x) = some h →
          contentIn (evalAll σ w T) (T.canon x) = some h := by
  intro w from_
  have split_ := State.applyAll_append st made now
  have two := (enters_wellFormed laws formed wf at_ state (arriving_enters goes)).2
  rw [← split_] at possible
  obtain ⟨_, each⟩ := arriving_back laws formed wf at_ state goes possible
  obtain ⟨u1, hu1, covers1, carries⟩ := each w from_
  have back1 : CoversUnder σ T b w → CoversUnder σ ((st.applyAll made).applyAll now) c' u1 := by
    intro cover
    rw [← split_]
    rcases covers1 with covers1 | ⟨into, same, same'⟩
    · exact covers1
    · rw [step_state formed at_ state into, same] at cover
      rw [same']
      exact covers_down laws two cover
  obtain ⟨u, hu, keeps, covers⟩ := leaves_back taken all u1 hu1
  refine ⟨u, hu, fun cover => ?_, fun x h loops value => ?_⟩
  · have cover := back1 cover
    rcases covers with covers | ⟨none_, same⟩
    · exact covers
    · subst none_
      subst same
      cases taken
      exact cover
  · refine carries x h (fun e eacts info est into next entering =>
      loops e (made ++ now) eacts info st est into next entering at_) ?_
    rw [split_, leaves_content all]
    exact content_keeps keeps value

/-! ## The whole way -/

/-- The state at the end of an edge's way has no root that the edge's acts do
not leave. -/
theorem legs_narrows (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    (stays : ∀ q, (∃ T, stateAt c derives q = some T) ∨ SymCode.into c q = .step q []) {H : Prop}
    {End : List (String × Nat) → Prop} {p d : SPt} {made gone : List (Act σ)} (legs : Legs c H End p made gone d) :
    ∀ {st : State σ}, stateAt c derives p = some st → AllLeave gone →
      ∃ T, stateAt c derives d = some T ∧ Narrows ((st.applyAll made).applyAll gone) T := by
  induction legs with
  | last p made gone d used enters _ _ _ =>
    intro st at_ _
    obtain ⟨T, state⟩ := enters_stated stays at_ enters
    refine ⟨T, state, ?_⟩
    rw [← State.applyAll_append]
    exact enters_narrows laws formed wf at_ state enters
  | via p made now later q d _ enters _ _ _ _ _ ih =>
    intro st at_ all
    have all' : AllLeave later := fun x mem => all x (List.mem_append_right now mem)
    obtain ⟨U, there⟩ := enters_stated stays at_ enters
    obtain ⟨T, state, narrow⟩ := ih there all'
    refine ⟨T, state, ?_⟩
    rw [State.applyAll_append, ← State.applyAll_append st made now]
    exact ((enters_narrows laws formed wf at_ there enters).leaves all').trans narrow

section Way

variable {R : Reader} {src : SourceProgram} {act : ActId} {t : MomentView} {ends : List Root}

/-- After a transfer whose acts end with leavings the arrival agrees with the
moment, whichever inputs the joins took. -/
theorem valid_there {q : SPt} {S T : State (R.setting src)} {now : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} (state : R.stateAt src q = some T) (narrow : Narrows (S.applyAll now) T)
    (left : LeavesIn act t.trace ends S now a b) (placed : Reader.bindingsPlaced S act a = true)
    (holds : Reader.holdsAt S t.store a = true)
    (kept : ∀ x ∈ (S.applyAll now).roots, Root.binding act x.1 ∈ ends → ∃ ver, (x.1, ver) ∈ T.roots)
    (took : String → Option Nat) : R.ValidIn src act t ends q { b with took } := by
  intro T' state'
  obtain rfl := Option.some.inj (state.symm.trans state')
  have placed' : Reader.bindingsPlaced (S.applyAll now) act b = true := by
    rw [leavesIn_same left]
    exact List.all_eq_true.2 fun x mem => List.all_eq_true.1 placed x (leaves_roots (leavesIn_all left) x mem)
  have valid : Reader.validAt T act t.trace ends b = true := valid_down narrow kept (leavesIn_last left)
  have holds' : Reader.holdsAt T t.store b = true := holds_down narrow (leavesIn_holds left holds)
  exact ⟨placed_down narrow placed', valid, holds'⟩

/-- What the way of an edge comes to at its end `d`, from the arrival `a` its
first acts lead to in the state `S`, the valuations `out` being admitted there,
and the arrival `b` its leavings lead to.

- `way`: it is the way of a step, whose arrivals agree with the moment.
- `versions`: the versions follow the store at the end.
- `back`: a valuation that covers the last arrival comes from one that covers
  `a`, under which each name stands for the same where no header is passed.
- `first`: a name that stands for a value under every valuation after the first
  acts does so after the first transfer. -/
structure Carried (R : Reader) (src : SourceProgram) (act : ActId) (t : MomentView) (ends : List Root) (H : Prop)
    (p : SPt) (a0 : ArrivalAt (R.setting src)) (prior : SValuation → Prop) (S : State (R.setting src))
    (gone : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (out : SValuation → Prop) (d : SPt)
    (last : ArrivalAt (R.setting src)) (to_ : SValuation → Prop) : Prop where
  way : R.StepWay src (R.ValidIn src act t ends) p a0 prior d last to_
  versions : VersionsFollowStore (R.symbolic src) (R.derives src) d last to_
  back : ∀ T, R.stateAt src d = some T → ∀ w, to_ w → CoversUnder (R.setting src) T last w →
    ∃ u, out u ∧ CoversUnder (R.setting src) S a u ∧ (¬ H → ∀ x h,
      contentIn (evalAll (R.setting src) u S) (S.canon x) = some h →
        contentIn (evalAll (R.setting src) w T) (T.canon x) = some h)
  first : basisContradictory (R.setting src) (S.applyAll gone) = false →
    ∃ q b here, SymStep (R.symbolic src) (R.derives src) p a0 prior q b here ∧ R.ValidIn src act t ends q b ∧
      ((q = d ∧ b = last ∧ here = to_) ∨
        (q.tag ≠ "" ∧ R.StepWay src (R.ValidIn src act t ends) q b here d last to_)) ∧
      ∀ x h, LoopsHave (R.symbolic src) (R.derives src) p q x →
        (∀ v, out v → contentIn (evalAll (R.setting src) v S) (S.canon x) = some h) →
          NameHolds (R.symbolic src) (R.derives src) q here x h

theorem legs_way (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (wf : ∀ p st, R.stateAt src p = some st → st.WellFormed = true)
    (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (stays : ∀ q, (∃ T, R.stateAt src q = some T) ∨ SymCode.into (R.symbolic src) q = .step q []) {H : Prop}
    {End : List (String × Nat) → Prop} {p d : SPt} {made gone : List (Act (R.setting src))}
    (legs : Legs (R.symbolic src) H End p made gone d) :
    ∀ {st : State (R.setting src)} {a0 a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop},
      R.stateAt src p = some st → ActsTaken (R.setting src) st made a0 a prior out →
      LeavesIn act t.trace ends (st.applyAll made) gone a b →
      Reader.bindingsPlaced (st.applyAll made) act a = true → Reader.holdsAt (st.applyAll made) t.store a = true →
      (∀ T, R.stateAt src d = some T → ∀ x ∈ ((st.applyAll made).applyAll gone).roots,
        Root.binding act x.1 ∈ ends → ∃ ver, (x.1, ver) ∈ T.roots) →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll made) a v →
        versionsFollow (R.setting src) ((st.applyAll made).applyAll gone) v a = true) → a.saved = none →
      ∃ used took to_, End used ∧ TookThere used a.took took ∧
        Carried R src act t ends H p a0 prior (st.applyAll made) gone a out d { b with took } to_ := by
  induction legs with
  | last p made gone d used enters headed takes ends_ =>
    intro st a0 a b prior out at_ taken left placed holds kept versions clean
    have all := leavesIn_all left
    have split_ := State.applyAll_append st made gone
    obtain ⟨T, state⟩ := enters_stated stays at_ enters
    have narrow := enters_narrows laws formed wf at_ state enters
    have two := (enters_wellFormed laws formed wf at_ state enters).2
    rw [split_] at narrow two
    obtain ⟨out1, leaving⟩ := leaves_taken left (.refl _) out
    obtain ⟨took, after, there, goes⟩ := last_arrives (st := st) formed state enters takes b out1
    have valid := valid_there state narrow left placed holds (kept T state) took
    have step := goes.transfer at_ (taken.append leaving) ((congrArg (·.saved) (leavesIn_same left)).trans clean)
    refine ⟨used.toList, took, after, ends_, ?_, .last _ _ _ _ _ _ step valid, ?_, fun T' state' w from_ cover => ?_,
      fun basis => ⟨d, _, after, step, valid, .inl ⟨rfl, rfl, rfl⟩, fun x h loops given T' state' w from_ => ?_⟩⟩
    · rw [leavesIn_same left] at there
      exact there
    · refine versions_step laws formed wf (parts _ _) at_ goes ?_
      rw [split_]
      exact follow_on (later := []) left leaving (fun _ mem => absurd mem List.not_mem_nil) two versions
    · obtain rfl := Option.some.inj (state.symm.trans state')
      obtain ⟨u, hu, covers, values⟩ :=
        transfer_back laws formed wf at_ state goes leaving all (.inr (.inl ⟨w, cover⟩)) w from_
      exact ⟨u, hu, covers cover, fun none_ x h => values x h fun e _ eacts info _ _ into =>
        absurd (headed e eacts info into) none_⟩
    · obtain rfl := Option.some.inj (state.symm.trans state')
      obtain ⟨u, hu, _, values⟩ := transfer_back laws formed wf at_ state goes leaving all (.inr (.inr basis)) w from_
      exact values x h loops (given u hu)
  | via p made now later q d choice enters headed plain tagged after_ legs ih =>
    intro st a0 a b prior out at_ taken left placed holds kept versions clean
    have split_ := State.applyAll_append st made now
    rw [State.applyAll_append] at kept
    rw [State.applyAll_append (st.applyAll made) now later] at versions
    obtain ⟨c', leftNow, leftLater⟩ := leavesIn_split left
    have allNow := leavesIn_all leftNow
    have allLater := leavesIn_all leftLater
    obtain ⟨T, state⟩ := enters_stated stays at_ enters
    have narrow := enters_narrows laws formed wf at_ state enters
    have two := (enters_wellFormed laws formed wf at_ state enters).2
    rw [split_] at narrow two
    -- Each binding that ends is a root of the state on the way too.
    have keptThere : ∀ x ∈ ((st.applyAll made).applyAll now).roots, Root.binding act x.1 ∈ ends →
        ∃ ver, (x.1, ver) ∈ T.roots := by
      rcases after_ with none_ | chosen | ⟨inv, site, into⟩
      · subst none_
        intro x mem ended
        obtain ⟨D, stateD, narrowD⟩ := legs_narrows laws formed wf stays legs state allLater
        obtain ⟨ver, there⟩ := kept D stateD x mem ended
        exact narrowD.roots (x.1, ver) there
      · obtain ⟨⟨j, i⟩, rfl⟩ := Option.isSome_iff_exists.mp chosen
        obtain ⟨_, _, into, input⟩ := plain
        have roots := (join_pending laws formed wf at_ state into input).1
        rw [split_] at roots
        exact fun x hx _ => roots x hx
      · intro x mem _
        have same := (invariant_same laws formed wf at_ state into).1
        rw [split_] at same
        exact ⟨x.2, by rw [same]; exact mem⟩
    obtain ⟨out1, leaving⟩ := leaves_taken leftNow (.refl _) out
    have onward := follow_on leftNow leaving allLater two versions
    obtain ⟨current, after, changed, goes, follows⟩ : ∃ current after,
        TookThere choice.toList c'.took current ∧
        Arriving (R.symbolic src) (R.derives src) p (made ++ now) st c' out1 q { c' with took := current } after ∧
          ∀ w, after w → CoversUnder (R.setting src) T { c' with took := current } w →
            versionsFollow (R.setting src) (T.applyAll later) w { c' with took := current } = true := by
      cases choice with
      | some pair =>
        obtain ⟨j, i⟩ := pair
        obtain ⟨fk, ins, into, input⟩ := plain
        refine ⟨(fun x => if x == j then some i else c'.took x), _, rfl, .join j fk ins i into input, ?_⟩
        rintro w ⟨u, hu, cv, rfl⟩ cover
        refine (join_pending laws formed wf at_ state into input).2 c' u later allLater cover ?_
        rw [split_] at cv ⊢
        exact onward u hu cv
      | none =>
        refine ⟨c'.took, ?_⟩
        rcases after_ with none_ | chosen | ⟨inv, site, into⟩
        · subst none_
          obtain ⟨after, goes⟩ := enters_arrives (st := st) formed state enters plain c' out1
          refine ⟨after, rfl, goes, fun w from_ cover => ?_⟩
          refine versions_step laws formed wf (parts _ _) at_ goes ?_ T state w from_ cover
          rw [split_]
          exact onward
        · cases chosen
        · refine ⟨_, rfl, .invariant inv site into, fun w from_ cover => ?_⟩
          obtain ⟨u, hu, covers, keeps⟩ := from_
          obtain ⟨roots, known, nodes⟩ := invariant_same laws formed wf at_ state into
          rw [split_] at covers keeps roots known nodes
          obtain ⟨roots, known⟩ := leaves_same allLater roots known
          refine follows_same (leaves_wellFormed allLater two) (leaves_wellFormed allLater (wf _ _ state)) ?_ roots known
            (keeps_nodes (leaves_state allLater _).1 keeps) (onward u hu covers) (leaves_covers allLater cover)
          rw [(leaves_state allLater _).1, (leaves_state allLater _).1]
          exact nodes
    have valid := valid_there state narrow leftNow placed holds keptThere current
    have cleanNow : c'.saved = none := (congrArg (·.saved) (leavesIn_same leftNow)).trans clean
    have step := goes.transfer at_ (taken.append leaving) cleanNow
    obtain ⟨here, _, holds'⟩ := valid T state
    obtain ⟨used, took, to_, ends_, there, rest⟩ := ih (a := { c' with took := current }) (b := { b with took := current }) state (.nil T _ after)
      (leaves_choices (leavesIn_down leftLater narrow keptThere) current) here holds'
      (fun D stateD x mem ended => by
        obtain ⟨ver, before⟩ := (narrow.leaves allLater).roots x mem
        exact kept D stateD (x.1, ver) before ended) follows cleanNow
    refine ⟨choice.toList ++ used, took, to_, ends_, ?_, .more _ _ _ _ _ _ _ _ _ step valid tagged rest.way, rest.versions,
      fun D stateD w from_ cover => ?_,
      fun basis => ⟨q, _, after, step, valid, .inr ⟨tagged, rest.way⟩, fun x h loops given T' state' w from_ => ?_⟩⟩
    · unfold TookThere at changed there ⊢
      rw [List.foldl_append]
      have initial : c'.took = a.took := by rw [leavesIn_same leftNow]
      rw [initial] at changed
      rw [← changed]
      exact there
    · obtain ⟨u1, hu1, covers1, values1⟩ := rest.back D stateD w from_ cover
      obtain ⟨u, hu, covers, values⟩ :=
        transfer_back laws formed wf at_ state goes leaving allNow (.inr (.inl ⟨u1, covers1⟩)) u1 hu1
      exact ⟨u, hu, covers covers1, fun none_ x h value => values1 none_ x h (values x h
        (fun e _ eacts info _ _ into => absurd (headed e eacts info into) none_) value)⟩
    · obtain rfl := Option.some.inj (state.symm.trans state')
      rw [State.applyAll_append, leaves_basis allLater] at basis
      obtain ⟨u, hu, _, values⟩ := transfer_back laws formed wf at_ state goes leaving allNow (.inr (.inr basis)) w from_
      exact values x h loops (given u hu)

end Way

end DescribeProof.Formed

end Kernel
