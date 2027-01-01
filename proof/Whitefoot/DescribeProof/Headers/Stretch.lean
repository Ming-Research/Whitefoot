module

public import Whitefoot.DescribeProof.Headers.Along
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.StateProof.ValuesFor
public import Whitefoot.StateProof.Header.Kept

/-!
# Presence from a visit to a back edge (part L8, #2265)

The list of observations of a reference parameter can select different places
at different indices. Whether it is empty depends only on the declaration.
This lets the proof use the call's protection of observed referents throughout
an iteration without identifying the indices.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.HeaderPlaces FormsProof _root_.Kernel.DescribeProof.Formed
open StateProof.Extend (wellFormed_iff)

variable {σ : StateSetting} {r old : String} {pj : Option String} {cs : List ChangedPlace} {plain : Prop}

theorem Visible.of_subset {E T : State σ} {a b : ArrivalAt σ} (visible : Visible E a r plain)
    (wf : E.WellFormed = true) (sub : ∀ x ∈ T.known, x ∈ E.known) : Visible T b r plain := by
  intro d formal
  obtain ⟨no, some_⟩ := visible d (PointValues.formal_of_known wf (sub _ (Growing.known_of_formal formal)))
  refine ⟨no, ?_⟩
  intro empty
  apply some_
  simpa only [FormalReads.regions, List.append_eq_nil_iff, List.map_eq_nil_iff] using empty

theorem acts_know (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, Extend.WF st →
    st.actsFormed acts = true → ∀ x ∈ (st.applyAll acts).known, x ∈ st.known
  | [], _, _, _, _, mem => mem
  | act :: acts, st, wf, formed, x, mem => by
    obtain ⟨one, rest⟩ := RootTypes.formed_cons formed
    exact perform_known laws wf one x (acts_know laws (acts := acts) (RootTypes.perform_wf laws wf one) rest x mem)

open StateProof.Iterations in
/-- Where a header's listed versions keep presence up to a back edge, a root it does not
replace has parts there just where it had them on entering the loop. -/
theorem stay_of_good (laws : StateLaws σ) {E S : State σ} {i : HeaderInfo} {nexts : List (State σ)}
    (wfE : E.WellFormed = true) (wf : S.WellFormed = true) (kept : i.keptByNexts E nexts = true) (mem : S ∈ nexts)
    {b : ArrivalAt σ} {after : SValuation → Prop} (good : ∀ pj cs, PartsOnly cs → Good r pj cs old plain S b after)
    {v v0 : SValuation} (hv : after v) (cov : CoversUnder σ S b v) (link : KeepsInputs E v0 v)
    (spared : i.replacesBinding r = false) (root : E.rootVer r = some old) {now : String}
    (last : S.rootVer r = some now) :
    Stay plain (contentIn (evalAll σ v0 E) old) (contentIn (evalAll σ v S) now) := by
  obtain ⟨off, alone⟩ := Bool.or_eq_false_iff.1 spared
  have part : (i.placesOf r).any (·.whole) = false := by
    apply List.any_eq_false.2
    intro c hc whole
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨mem, name⟩ := List.mem_filter.1 hx
    exact List.any_eq_false.1 off x mem (Bool.and_eq_true_iff.2 ⟨name, whole⟩)
  obtain ⟨ok, _, listed⟩ := backedge_listed kept mem (takes_part kept mem alone part) root last
  have parts : PartsOnly (i.placesOf r) := by
    intro c hc
    exact ⟨Bool.eq_false_iff.2 (List.any_eq_false.1 part c hc), Bool.eq_false_iff.2 (List.any_eq_false.1 ok c hc)⟩
  have same := good _ _ parts v hv cov.1 cov.2.1 _ (fun _ _ h => h) now last
    (lists_of_lookup (wellFormed_iff.1 wf) listed)
  rw [content_carried wfE wf (backedge_nodes laws kept mem) link
    (RootKeys.version_has (wellFormed_iff.1 wfE) root)] at same
  exact same

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {act : ActId} {q e p y : SPt}
  {eacts acts : List (Act (R.setting src))} {i : HeaderInfo} {est st : State (R.setting src)}
  {a b previous : ArrivalAt (R.setting src)} {before after earlier : SValuation → Prop}
  {visited ms : List (Machine SourcePt)}

theorem return_good (h : StaticPremises w permits src env start received)
    (outer : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    {Q : State (R.setting src)} (stateQ : R.stateAt src q = some Q)
    (parts : PartsOnly cs) (hold : (est.applyAll eacts).has old = true)
    (visible : Visible (est.applyAll eacts) previous r plain)
    {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (here : p = q ∨ InBody R src q p)
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 y b after)
    (good : GoodAt R src r pj cs old plain p a before) : GoodAt R src r pj cs old plain y b after := by
  intro T stateT
  have code := acceptedCodeFormed R src h.accepts h.reads
  have forms := acceptedTransfersFormed R src h.accepts h.reads h.laws
  cases back with
  | mk _ _ pre post info S _ _ _ _ _ _ _ params result into state taken returned _ _ _ rest =>
    obtain ⟨okPre, okCall, okPost⟩ := forms.call _ _ _ _ _ _ into state
    have grown := body_grows h.accepts h.reads h.laws outer stateE state here
    have g := Grows.acts h.laws grown.two okPre
    have known : S.known = (est.applyAll eacts).known := by
      obtain ⟨f, hf, pos, eq, _⟩ := loop_header h.reads outer
      have atQ : q.fn = f.name := by rw [eq]
      have atP : p.fn = f.name := here.elim (fun e => e ▸ atQ) (fun l => l.1.1.trans atQ)
      obtain ⟨_, _, wf, formed, _⟩ := RootsLive.header_formed h outer stateE
      rw [same_known h.accepts h.reads h.laws hf atP atQ state stateQ, header_state h outer stateE stateQ]
      exact (RootsLive.header_keeps h.laws (R.derives src) wf formed).1.known
    have vis : Visible (S.applyAll pre) a1 r plain := visible.of_subset grown.one fun x mem => by
      rw [← known]
      exact acts_know h.laws (wellFormed_iff.1 grown.two) okPre x mem
    have mem := into_mem into (by intro _ _ eq; cases eq)
    have first : (p, stateAt (R.symbolic src) (R.derives src) p, pre) ∈ (R.symbolic src).transfers (R.derives src) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, List.mem_cons_self⟩))
    have last : (p, (stateAt (R.symbolic src) (R.derives src) p).map
        (fun t => callContinuation (R.setting src) (t.applyAll pre) info), post) ∈
        (R.symbolic src).transfers (R.derives src) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
        ⟨_, mem, List.mem_cons_of_mem _ List.mem_cons_self⟩))
    have held := has_grown grown hold
    have argsGood := acts_good h.laws parts taken (wellFormed_iff.1 grown.two) okPre held
      (no_effect h.accepts h.reads h.laws first) (good _ state)
    have out := call_good h.laws (wellFormed_iff.1 g.two) okCall parts (has_grown g held) vis
      (fun v hv cov => (returned v hv cov).1) argsGood
    obtain ⟨adds, called⟩ := Extend.callContinuation_wf h.laws (wellFormed_iff.1 g.two) okCall
    have present := adds.kept.has (has_grown g held)
    have postG := Grows.acts h.laws called.wellFormed okPost
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 stateT)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    subst eq
    exact measured_good h.laws postG.two (has_grown postG present)
      (acts_good h.laws parts rest called okPost present (no_effect h.accepts h.reads h.laws last) out)

/-- On any stretch up to the edge, the listed versions preserve presence. -/
theorem stretch_good (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a b before after)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a before)
    (parts : PartsOnly cs) (root : (est.applyAll eacts).rootVer r = some old)
    (visible : Visible (est.applyAll eacts) previous r plain) :
    Good r pj cs old plain (st.applyAll acts) b after := by
  have code := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨Q, _, stateQ, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) q previous earlier
    h.laws h.sound h.accepts.headers code (traced_run (since_visit since))
  obtain ⟨_, _, wf, formed, _⟩ := RootsLive.header_formed h into stateE
  have hold := RootKeys.version_has (wellFormed_iff.1 wf) root
  have startGood : GoodAt R src r pj cs old plain q previous earlier := by
    intro S here
    rw [header_state h into stateE here]
    intro v _ _ _ F kept n at_ L
    rcases header_split h.laws (R.derives src) parts wf formed kept at_ L (plain := plain) with
      rfl | ⟨ev, found, _, stay⟩
    · exact .refl _
    · rw [root] at found
      cases found
      exact stay v
  have inner := next_edge h.reads into next
  have good := (nested_induction h.reads into (GoodAt R src r pj cs old plain) startGood
    (fun from_ to_ step run ok visits => edge_good covered h into stateE parts hold from_ to_ step run ok visits)
    (fun from_ _ back _ ok => return_good h into stateE stateQ parts hold visible from_ back ok)
    (fun _ place took ok S at_ v hv ht hp => ok S at_ v hv (ht.trans took) (hp.trans place))
    (since_inside h.reads into since (.inr inner))).1
  have g := body_grows h.accepts h.reads h.laws into stateE state (.inr inner)
  exact acts_good h.laws parts taken (wellFormed_iff.1 g.two) ((formed_into code stateQ).1 p acts next st state)
    (has_grown g hold) (no_effect h.accepts h.reads h.laws (transfer_next next)) (good st state)

/-- Compare the versions at the first entry and the back edge, under
the valuations linked by the stretch. -/
theorem stretch_stay (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a b before after)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a before)
    {nexts : List (State (R.setting src))} (kept : i.keptByNexts (est.applyAll eacts) nexts = true)
    (mem : st.applyAll acts ∈ nexts) (wf : (st.applyAll acts).WellFormed = true)
    {v v0 : SValuation} (hv : after v) (cov : CoversUnder (R.setting src) (st.applyAll acts) b v)
    (link : KeepsInputs (est.applyAll eacts) v0 v)
    (spared : i.replacesBinding r = false) (root : (est.applyAll eacts).rootVer r = some old)
    {now : String} (last : (st.applyAll acts).rootVer r = some now)
    (visible : Visible (est.applyAll eacts) previous r plain) :
    Stay plain (contentIn (evalAll (R.setting src) v0 (est.applyAll eacts)) old)
      (contentIn (evalAll (R.setting src) v (st.applyAll acts)) now) := by
  exact stay_of_good h.laws (body_wf h.accepts h.reads h.laws into stateE) wf kept mem
    (fun _ _ parts => stretch_good covered h into stateE next state taken since parts root visible) hv cov link spared
    root last

end Kernel.DescribeProof.Headers
