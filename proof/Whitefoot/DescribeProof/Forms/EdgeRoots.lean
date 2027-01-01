module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.Forms.Carrying
public import Whitefoot.DescribeProof.Forms.EdgeEnd
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Forms.RootNames
public import Whitefoot.DescribeProof.StartedCalls

/-!
# The roots at the end of an edge (part L8, #2025)

`Closes` asks of the roots an edge's acts leave where they stand and which of
them the state at the next point has. An act gives the state only roots that are
bindings of their own, but at an atomic statement's first row (`closed_roots`).
So each root is at its own binding, or was a root at the row (`end_places`). The
state at the point the edge goes to has none but those the edge leaves
(`edge_next`), by the way of the code along the edge (`edge_legs`). The acts
before the roots leave begin a transfer of the code (`edge_on`), and after them
each root the edge leaves is there (`edge_present`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

/-! ## The first transfer of a way -/

section Legs

variable {σ : StateSetting} {c : SrcCode σ}

/-- A list of acts by which the code enters a point is one of its transfers, but
where nothing leads to the point and it goes on from itself. -/
theorem enters_transfer (derives : State σ → Obligation → Bool) {p q : SPt} {acts : List (Act σ)}
    (enters : TransfersInto c p acts q) :
    (q = p ∧ acts = []) ∨ (p, stateAt c derives p, acts) ∈ c.transfers derives := by
  have listed : ∀ i, (q, i) ∈ c.table → (p, acts) ∈ takes i → (p, stateAt c derives p, acts) ∈ c.transfers derives :=
    fun i mem taken => listed_transfer c derives (.inl ⟨(q, i), mem, taken⟩)
  cases enters with
  | step into =>
    have h : ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = .step p acts := into
    cases found : c.table.find? (·.1 == q) with
    | none =>
      rw [found] at h
      have h : (Into.step q [] : Into σ SPt) = .step p acts := h
      cases h
      exact .inl ⟨rfl, rfl⟩
    | some x =>
      rw [found] at h
      have name : x.1 = q := beq_iff_eq.1 (List.find?_some (p := fun y : SPt × Into σ SPt => y.1 == q) found)
      obtain ⟨y, i⟩ := x
      have name : y = q := name
      have same : i = .step p acts := h
      rw [name, same] at found
      exact .inr (listed _ (List.mem_of_find?_eq_some found) (List.mem_singleton.2 rfl))
  | join _ _ _ _ into input =>
    exact .inr (listed _ (into_mem into fun _ _ eq => by cases eq) (List.mem_of_getElem? input))
  | headerEnter _ into => exact .inr (listed _ (into_mem into fun _ _ eq => by cases eq) (List.mem_singleton.2 rfl))
  | headerNext _ _ _ _ next => exact .inr (transfer_next next)
  | invariant _ _ into => exact .inr (listed _ (into_mem into fun _ _ eq => by cases eq) (List.mem_singleton.2 rfl))

/-- Each root formed acts let leave is a root before them. -/
theorem leaves_present : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S : State σ}, S.actsFormed gone = true →
    ∀ root, .leave root ∈ gone → ∃ ver, (root, ver) ∈ S.roots
  | [], _, _, _, _, mem => by cases mem
  | x :: gone, all, S, formed, root, mem => by
    obtain ⟨r, rfl⟩ := all x List.mem_cons_self
    have formed : (((S.rootVer r).isSome && writableRoot r) && (S.leave r).actsFormed gone) = true := formed
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
    rcases List.mem_cons.1 mem with eq | mem
    · cases eq
      obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 one).1
      exact ⟨ver, StateProof.mem_of_lookup _ found⟩
    · obtain ⟨ver, there⟩ := leaves_present all.tail rest root mem
      exact ⟨ver, (List.mem_filter.1 (show (root, ver) ∈ S.roots.filter (·.1 != r) from there)).1⟩

/-- Each root that leaves on a way is a root after the acts it begins with. -/
theorem legs_present (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    (stays : ∀ q, (∃ T, stateAt c derives q = some T) ∨ SymCode.into c q = .step q []) {H : Prop}
    {End : List (String × Nat) → Prop} {p d : SPt} {made gone : List (Act σ)} (legs : Legs c H End p made gone d) :
    ∀ {st : State σ}, stateAt c derives p = some st → AllLeave gone →
      ∀ root, .leave root ∈ gone → ∃ ver, (root, ver) ∈ (st.applyAll made).roots := by
  have parts : ∀ {p q : SPt} {made now : List (Act σ)} {st T : State σ}, stateAt c derives p = some st →
      stateAt c derives q = some T → TransfersInto c p (made ++ now) q → (st.applyAll made).actsFormed now = true := by
    intro p q made now st T at_ there enters
    have all := (enters_wellFormed laws formed wf at_ there enters).1
    rw [FormsProof.actsFormed_append, Bool.and_eq_true] at all
    exact all.2
  induction legs with
  | last p made gone d used enters _ _ _ =>
    intro st at_ all root mem
    obtain ⟨T, there⟩ := enters_stated stays at_ enters
    exact leaves_present all (parts at_ there enters) root mem
  | via p made now later q d _ enters _ _ _ _ _ ih =>
    intro st at_ all root mem
    obtain ⟨T, there⟩ := enters_stated stays at_ enters
    have first : AllLeave now := fun x mem => all x (List.mem_append_left later mem)
    rcases List.mem_append.1 mem with mem | mem
    · exact leaves_present first (parts at_ there enters) root mem
    · obtain ⟨ver, left⟩ := ih there (fun x mem => all x (List.mem_append_right now mem)) root mem
      obtain ⟨ver', before⟩ := (enters_narrows laws formed wf at_ there enters).roots (root, ver) left
      rw [State.applyAll_append] at before
      exact ⟨ver', DescribeProof.Formed.leaves_roots first _ before⟩

end Legs

end DescribeProof.Formed

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof

/-! ## Which roots acts give -/

section Acts

variable {σ : StateSetting}

/-- A counted loop's test leaves the roots. -/
theorem binder_roots (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) (x upper : String) (inside : Bool)
    (site : String) : (st.binderEdge x upper inside site).roots = st.roots := by
  have values := Extend.valuesFor_inv laws (Extend.wellFormed_iff.1 wf) [x, upper] (fun _ => none) (some [])
  unfold State.binderEdge
  generalize st.valuesFor [x, upper] (fun _ => none) (some []) = r at values ⊢
  obtain ⟨T, m⟩ := r
  dsimp only
  split
  · rw [addFact_roots]
    exact values.quiet.roots
  · exact values.quiet.roots

/-- An act that opens no other place's root writes no effect. -/
theorem closed_no_effect {act : Act σ} (shut : Opening.opening act = false) : writesEffect act = false := by
  cases act <;> first | rfl | exact shut

/-- After acts that open no other place's root, each root is a binding of its own
or has the name of one that was there. -/
theorem closed_roots (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, Opening.Closed acts →
    st.WellFormed = true → st.actsFormed acts = true →
    ∀ r ∈ (st.applyAll acts).roots, referentBinding r.1 = none ∨ ∃ r' ∈ st.roots, r'.1 = r.1
  | [], _, _, _, _, r, mem => .inr ⟨r, mem, rfl⟩
  | act :: acts, st, closed, wf, formed, r, mem => by
    have formed' := formed
    simp only [State.actsFormed, Bool.and_eq_true] at formed'
    have whole : (st.perform act).WellFormed = true := acts_wellFormed (acts := [act]) laws wf (by
      simp only [State.actsFormed, formed'.1, Bool.and_self])
    rcases closed_roots laws (fun x mem => closed x (List.mem_cons_of_mem _ mem)) whole formed'.2 r mem with
      own | ⟨r', mem', eq⟩
    · exact .inl own
    rw [← eq]
    have shut := closed act List.mem_cons_self
    by_cases rootless : rooting act = false
    · exact .inr (act_roots rootless st r' mem')
    cases act with
    | declare x root v ver =>
      rcases declare_roots st x root v ver r' mem' with same | old
      · rw [same]
        refine .inl ?_
        simpa [Opening.opening] using shut
      · exact .inr ⟨r', old, rfl⟩
    | write => exact absurd shut rootless
    | through => exact absurd shut rootless
    | atomic => cases shut
    | constant => cases shut
    | leave root => exact .inr ⟨r', (List.mem_filter.1 (show r' ∈ st.roots.filter (·.1 != root) from mem')).1, rfl⟩
    | binder x upper inside site =>
      refine .inr ⟨r', ?_, rfl⟩
      rw [← binder_roots laws wf x upper inside site]
      exact mem'
    | _ => exact absurd rfl rootless

end Acts

section Edge

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs out : SValuation → Prop} {e : SymEdge (R.setting src)}
  {made : List (Act (R.setting src))} {roots : List String} {a : ArrivalAt (R.setting src)}

/-- The code has a way along the edge that takes the acts it begins with at its
first transfer, and the leaving of its roots in some order. -/
theorem edge_legs (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (acts : e.acts = made ++ roots.map Act.leave)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) :
    ∃ (H : Prop) (End : List (String × Nat) → Prop) (gone : List (Act (R.setting src))),
      gone.Perm (roots.map Act.leave) ∧ AllLeave gone ∧
        Legs (R.symbolic src) H End (SPt.of f.point) made gone (SPt.of e.dst) := by
  obtain ⟨hf, source, live⟩ := edge_live accepts reads h.caller h.state h.fn_ edge_ noExit
  have route := edge_route accepts reads hf live noCall
  rw [source] at route
  obtain ⟨gone, perm, legs⟩ := route_legs route made _ acts early
  refine ⟨_, _, gone, perm, fun x mem => ?_, legs⟩
  obtain ⟨root, _, eq⟩ := List.mem_map.1 (perm.mem_iff.1 mem)
  exact ⟨root, eq.symm⟩

/-- The acts an edge begins with begin a transfer of the code. -/
theorem edge_on (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (acts : e.acts = made ++ roots.map Act.leave)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) : OnEdge R src f st0 made := by
  obtain ⟨_, _, gone, _, _, legs⟩ := edge_legs h accepts reads edge_ noCall noExit acts early
  have one : ∀ {q : SPt} {now : List (Act (R.setting src))},
      TransfersInto (R.symbolic src) (SPt.of f.point) (made ++ now) q → OnEdge R src f st0 made := by
    intro q now enters
    rcases enters_transfer (R.derives src) enters with ⟨_, none_⟩ | mem
    · obtain ⟨after, _, _, mem⟩ := (h.listed accepts reads).2.1 e edge_
      rw [(List.append_eq_nil_iff.1 none_).1]
      exact ⟨after, mem⟩
    · rw [show stateAt (R.symbolic src) (R.derives src) (SPt.of f.point) = some st0 from h.state] at mem
      exact ⟨now, mem⟩
  cases legs with
  | last _ _ _ _ _ enters _ _ _ => exact one enters
  | via _ _ _ _ _ _ _ enters _ _ _ _ _ => exact one enters

/-- Each root an edge leaves is a root after the acts the edge begins with. -/
theorem edge_present (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (acts : e.acts = made ++ roots.map Act.leave)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) :
    ∀ x ∈ roots, ∃ ver, (x, ver) ∈ (st0.applyAll made).roots := by
  obtain ⟨_, _, gone, perm, all, legs⟩ := edge_legs h accepts reads edge_ noCall noExit acts early
  exact fun x mem => legs_present laws formed (accepted_wellFormed R src accepts reads laws)
    (stated_or_stays accepts reads) legs h.state all x (perm.mem_iff.2 (List.mem_map_of_mem mem))

/-- The state at the point an edge goes to has none but the roots the edge
leaves. -/
theorem edge_next (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (formed : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point) (noCall : e.call = none)
    (noExit : e.exit = none) (acts : e.acts = made ++ roots.map Act.leave)
    (early : ∀ root, .leave root ∈ made → ∀ pos, root ∉ rootsBefore fn pos) :
    ∃ T, R.stateAt src (SPt.of e.dst) = some T ∧ ∀ x ∈ T.roots, ∃ y ∈ (st0.applyAll e.acts).roots, y.1 = x.1 := by
  obtain ⟨_, _, gone, perm, all, legs⟩ := edge_legs h accepts reads edge_ noCall noExit acts early
  obtain ⟨T, state, narrow⟩ := legs_narrows laws formed (accepted_wellFormed R src accepts reads laws)
    (stated_or_stays accepts reads) legs h.state all
  refine ⟨T, state, fun x mem => ?_⟩
  obtain ⟨ver, there⟩ := narrow.roots x mem
  refine ⟨(x.1, ver), ?_, rfl⟩
  rw [acts, State.applyAll_append, ← leaves_perm perm all]
  exact there

/-- The acts an edge begins with open no other place's root, but at an atomic
statement's first row. -/
theorem made_closed (edge_ : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (away : prodAt fn.body f.point.pos = some "atomic_stmt" → f.point.phase ≠ 0) {rest : List (Act (R.setting src))}
    (acts : e.acts = made ++ rest) : Opening.Closed made := fun x mem =>
  Opening.symEdges_shut _ _ _ away e edge_ x (by rw [acts]; exact List.mem_append_left _ mem)

/-- Each root the acts leave is at its own binding, or outside the activation. -/
theorem end_places (h : Here R src m prior s f strand fn s0 st0 inputs) (kept : OthersKeep R src env m prior)
    {T : State (R.setting src)}
    (fromRow : ∀ r ∈ T.roots, referentBinding r.1 = none ∨ ∃ r' ∈ st0.roots, r'.1 = r.1)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r) :
    OwnPlaces f.readAct T a := by
  intro r mem p at_ x root
  rw [places] at at_
  rcases fromRow r mem with own | ⟨r', mem', eq⟩
  · rw [reading_place own] at at_
    obtain rfl := Option.some.inj at_
    exact (Root.binding.inj root).2
  · rw [← eq] at at_ ⊢
    have is := kept.placed s f h.ready st0 h.state r' mem' p at_ (.inl ⟨x, root⟩)
    rw [is] at root
    exact (Root.binding.inj root).2

end Edge

end FormsProof

end Kernel
