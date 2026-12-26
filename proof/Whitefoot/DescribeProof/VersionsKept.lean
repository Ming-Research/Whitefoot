import Whitefoot.DescribeProof.AlikeContents
import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.StateProof.Extend.Join
import Whitefoot.StateProof.Header
import Whitefoot.StateProof.Header.Binder
import Whitefoot.StateProof.Join
import Whitefoot.StateProof.Measures

/-!
# The versions follow the store over a transfer (part L8, #2024)

Where the versions of the reference parameters' referents follow the store
after an edge's acts (`versionsFollow`), they follow it at the point the
transfer leads to (`versions_step`).

- `covers_down`: an arrival the state covers with the measures its relations
  read is covered by the state without them.
- `follows_core`: what a state whose versions follow the store hands to a
  later one: the same reference parameters with the same captures, each
  referent a root still (`Carries`), and of each referent's version either the
  older content, what the store holds, or a mix of the two.
- `carries_join`: a join's versions have the content of those of the input the
  arrival took (`JoinCovered.Take`), and a referent is a root of every input
  (`State.knownRooted`).
- `follows_header`: a loop's header keeps the version of a referent the loop
  does not write, takes what the store holds of one the loop replaces, and
  overlays the entering version with what the store holds at the places the
  loop changes. Over a back edge the last case is `HeaderPartsFollow`.
-/

namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-! ## A state without the measures its relations read -/

theorem measuresRead_kept : ∀ (n : Nat) (todo : List (String × String)) (st : State σ),
    Kept st (st.measuresRead n todo)
  | 0, _, st => Kept.refl st
  | _ + 1, [], st => Kept.refl st
  | n + 1, (y, m) :: todo, st => by
    unfold State.measuresRead
    split
    · have ne : ∀ x, st.unused ("measure " ++ (m ++ " of " ++ y)) ≠ entryVerName x := by
        have start : "measure ".toList = 'm' :: ['e', 'a', 's', 'u', 'r', 'e', ' '] := by decide
        exact unused_ne_entry st [] (c := 'm')
          (cs := ['e', 'a', 's', 'u', 'r', 'e', ' '] ++ (m ++ " of " ++ y).toList)
          (by rw [String.toList_append, start]; rfl) (by decide)
      exact (ValueActs.measureRead_spec st _ y m (unused_apart st _ []).2.1 ne).kept.trans (measuresRead_kept n _ _)
    · exact measuresRead_kept n todo st

theorem measuresRestated_kept (st : State σ) : Kept st st.measuresRestated := by
  unfold State.measuresRestated
  refine foldl_kept (fun s f => ?_) _ _
  split
  · dsimp only
    split
    · exact addFact_kept _ _ _ _ _ _
    · exact Kept.refl _
  · exact Kept.refl _

theorem readMeasures_kept (st : State σ) : Kept st st.readMeasures := by
  unfold State.readMeasures
  split
  · exact Kept.refl st
  · exact (measuresRead_kept _ _ st).trans (measuresRestated_kept _)

/-- A root that agrees with the stores in a larger state with the same names of
versions at entry agrees with them in the smaller. -/
theorem rootAgreement_down (v : SValuation) {st T : State σ} (hw : st.WellFormed = true)
    (hT : T.WellFormed = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) (kept : Kept st T) {root ver : String}
    (mem : (root, ver) ∈ st.roots) {entry now : Store} {p : Place}
    (h : RootAgreement T (evalAll σ v T) entry now root ver p) :
    RootAgreement st (evalAll σ v st) entry now root ver p := by
  have hver := wf_rootVer hw (root, ver) mem
  have ofVer : st.has ver = true ∨ T.has ver = false := .inl (has_of_isVer hver)
  have ofEntry : ∀ x, st.has (entryVerName x) = true ∨ T.has (entryVerName x) = false := by
    intro x
    cases hx : T.has (entryVerName x)
    · exact .inr rfl
    · exact .inl (kept.entry x hx)
  unfold RootAgreement at h ⊢
  rw [kept.formal?] at h
  cases formal : st.formal? root with
  | none =>
    rw [formal] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [← content_cases v hw hT sub ofVer]; exact h1,
      fun h' ty at_ hty => h2 h' ty at_ (by rw [tyOf_cases hw hT sub ofVer]; exact hty), fun has => ?_⟩
    obtain ⟨h4, h5⟩ := h3 (has_of_sub sub has)
    exact ⟨by rw [← content_cases v hw hT sub (ofEntry root)]; exact h4,
      fun h' ty at_ hty => h5 h' ty at_ (by rw [tyOf_cases hw hT sub (ofEntry root)]; exact hty)⟩
  | some d =>
    rw [formal] at h
    obtain ⟨isEntry, capture⟩ := wf_known hw (root, d) (known_of_formal formal)
    refine formalAgreement_of_lookups (st := T) (st' := st) ?_ ?_ ?_ ?_ ?_ ?_ ?_ isEntry hver h
    · intro x _
      exact ⟨tyOf_cases hw hT sub (ofEntry x), content_cases v hw hT sub (ofEntry x)⟩
    · exact content_cases v hw hT sub (.inl (has_of_isVal capture))
    · exact content_cases v hw hT sub (ofEntry d.parameter)
    · exact contentValue_cases v hw hT sub (ofEntry root)
    · exact contentValue_cases v hw hT sub ofVer
    · exact tyOf_cases hw hT sub (ofEntry root)
    · exact tyOf_cases hw hT sub ofVer

/-- An arrival the state covers with the measures its relations read is covered
by the state without them, under the same valuation. -/
theorem covers_down (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (cover : CoversUnder σ st.readMeasures a v) : CoversUnder σ st a v := by
  have more := StateProof.measuresCover laws hw
  have kept := readMeasures_kept st
  obtain ⟨took, place, chooses, roots, facts⟩ := cover
  refine ⟨took, place, choosesIn_of_extends more.2.1.1 trivial chooses, fun r mem => ?_,
    factsHold_of_extends hw more.1 more.2.1.1 trivial facts⟩
  obtain ⟨p, at_, agree⟩ := roots r (by rw [kept.roots]; exact mem)
  exact ⟨p, at_, rootAgreement_down v hw more.1 more.2.1.1.1 kept mem agree⟩

/-! ## What a later state takes of the versions -/

/-- A later state has the same reference parameters, their captures hold the
same in both, and each referent that was a root still is one. -/
structure Carries (S T : State σ) (mS mT : List (String × Option Held)) : Prop where
  formal : ∀ r, T.formal? r = S.formal? r
  capture : ∀ r d, S.formal? r = some d → contentIn mT d.capture = contentIn mS d.capture
  rooted : ∀ r e, (r, e) ∈ S.roots → (S.formal? r).isSome = true → ∃ ver, (r, ver) ∈ T.roots

theorem Carries.captures {S T : State σ} {mS mT : List (String × Option Held)} (c : Carries S T mS mT) :
    ∀ x ∈ capturesOf S mS, x ∈ capturesOf T mT := by
  intro x mem
  obtain ⟨⟨r, e⟩, root, eq⟩ := List.mem_filterMap.1 mem
  obtain ⟨d, formal, eq⟩ := Option.bind_eq_some_iff.1 eq
  obtain ⟨h, content, eq⟩ := Option.map_eq_some_iff.1 eq
  obtain ⟨ver, root'⟩ := c.rooted r e root (by rw [formal]; rfl)
  refine List.mem_filterMap.2 ⟨(r, ver), root', ?_⟩
  show (T.formal? r).bind _ = some x
  rw [c.formal r, formal, Option.bind_some, c.capture r d formal, content, Option.map_some, eq]

/-- A root's content follows the store by `SlotAlike`. -/
theorem slot_follows (free : Path → Bool) (x y : Option Owned) :
    (match x, y with
      | some x, some y => ownedAlike free [] x y
      | none, none => true
      | _, _ => free []) = true ↔ SlotAlike free [] x y := by
  cases x <;> cases y <;> simp [SlotAlike]

/-- A referent whose later version mixes the earlier one's content and what the
store holds follows the store as the earlier one did. -/
theorem root_carried {S T : State σ} {mS mT : List (String × Option Held)} (c : Carries S T mS mT)
    {a b : ArrivalAt σ} (store : b.store = a.store) {r e ver : String} {d : FormalReads}
    (formal : S.formal? r = some d) (follows : rootFollows σ S a mS (capturesOf S mS) r e = true)
    (mix : ∀ h, contentIn mS d.capture = some h →
      OMix (contentValue mS e) (captureContents a.store h) (contentValue mT ver)) :
    rootFollows σ T b mT (capturesOf T mT) r ver = true := by
  unfold rootFollows at follows ⊢
  rw [formal] at follows
  rw [c.formal r, formal]
  dsimp only at follows ⊢
  rw [c.capture r d formal]
  cases content : contentIn mS d.capture with
  | none =>
    rw [content] at follows
    cases follows
  | some h =>
    rw [content] at follows
    dsimp only at follows ⊢
    rw [store]
    refine (slot_follows _ _ _).2 (slot_mix (fun q free => ?_) ((slot_follows _ _ _).1 follows) (mix h content))
    cases below : h.placeBelow q with
    | none =>
      rw [below] at free
      cases free
    | some p =>
      rw [below] at free
      simp only [Option.any_some, List.any_eq_true] at free ⊢
      obtain ⟨x, mem, covers⟩ := free
      obtain ⟨y, among, inside⟩ := List.mem_flatMap.1 mem
      exact ⟨x, List.mem_flatMap.2 ⟨y, c.captures y among, inside⟩, covers⟩

theorem sameHeld_self (h : Option Held) : sameHeld h h = true := by
  cases h with
  | none => rfl
  | some h => exact held_same_refl h

/-- The versions follow the store in a state that covers the arrival, where
each referent's does: any other root holds its version's content. -/
theorem follows_core {T : State σ} {b : ArrivalAt σ} {w : SValuation} (cover : CoversUnder σ T b w)
    (each : ∀ r d ver, (r, ver) ∈ T.roots → T.formal? r = some d →
      rootFollows σ T b (evalAll σ w T) (capturesOf T (evalAll σ w T)) r ver = true) :
    versionsFollow σ T w b = true := by
  unfold versionsFollow
  dsimp only
  refine List.all_eq_true.2 fun x mem => ?_
  obtain ⟨r, ver⟩ := x
  dsimp only
  cases formal : T.formal? r with
  | some d => exact each r d ver mem formal
  | none =>
    obtain ⟨p, at_, agree⟩ := cover.2.2.2.1 (r, ver) mem
    dsimp only at at_ agree
    unfold RootAgreement at agree
    rw [formal] at agree
    obtain ⟨now, typed, entered⟩ := agree
    have fine : ∀ {h : Option Held} {ty : Option σ.Ty} {m : String},
        (∀ x t, h = some x → ty = some t → typedHeld σ x t = true) → typedProblem σ h ty m = [] := by
      intro h ty m all
      cases h with
      | none => rfl
      | some x =>
        cases ty with
        | none => rfl
        | some t =>
          show problemUnless (typedHeld σ x t) m = []
          rw [all x t rfl rfl]
          rfl
    have ordinary : ordinaryRootProblems σ T b (evalAll σ w T) r ver p = [] := by
      unfold ordinaryRootProblems
      rw [← now, sameHeld_self, fine typed]
      cases has : T.has (entryVerName r) with
      | false => rfl
      | true =>
        obtain ⟨here, typed'⟩ := entered has
        rw [← here, sameHeld_self, fine typed']
        rfl
    unfold rootFollows
    rw [formal]
    dsimp only
    unfold rootProblems
    rw [at_]
    dsimp only
    unfold placedRootProblems
    rw [formal]
    dsimp only
    rw [ordinary]
    rfl

/-- What one root of a state whose versions follow the store does. -/
theorem follows_root {S : State σ} {v : SValuation} {a : ArrivalAt σ} (h : versionsFollow σ S v a = true)
    {r e : String} (mem : (r, e) ∈ S.roots) :
    rootFollows σ S a (evalAll σ v S) (capturesOf S (evalAll σ v S)) r e = true :=
  List.all_eq_true.1 h (r, e) mem

/-- A larger state's contents under a valuation that keeps the smaller one's
inputs are the smaller one's. -/
theorem content_carried {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w) {y : String}
    (has : S.has y = true) : contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := by
  obtain ⟨n, mem, rfl⟩ := node_of_has has
  rw [content_sub w hS hT sub n mem, keeps n mem]

/-- A state with the nodes, the roots and the reference parameters of a smaller
one follows the store as it does. -/
theorem follows_same {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots) (known : T.known = S.known) {v w : SValuation}
    (keeps : KeepsInputs S v w) {a : ArrivalAt σ} (follows : versionsFollow σ S v a = true)
    (cover : CoversUnder σ T a w) : versionsFollow σ T w a = true := by
  have carries : Carries S T (evalAll σ v S) (evalAll σ w T) := by
    refine ⟨JoinCovered.formal_same hS hT known, fun r d formal => ?_, fun r e mem _ => ⟨e, by rw [roots]; exact mem⟩⟩
    exact content_carried hS hT sub keeps (has_of_isVal (wf_known hS (r, d) (known_of_formal formal)).2)
  refine follows_core cover fun r d ver mem formal => ?_
  rw [roots] at mem
  rw [carries.formal r] at formal
  refine root_carried carries rfl formal (follows_root follows mem) fun h _ => .inl ?_
  unfold contentValue
  rw [content_carried hS hT sub keeps (has_of_isVer (wf_rootVer hS (r, ver) mem))]

/-! ## A join -/

open JoinStages JoinCovered in
/-- A root of a join has, at the input the arrival took, a version of the same
content. -/
theorem take_root {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {st first J : State σ}
    {v : SValuation} (h : Take j fork inputs i k st first J v) {rv : String × String} (mem : rv ∈ J.roots) :
    ∃ e, (rv.1, e) ∈ st.roots ∧ contentIn (evalAll σ v J) rv.2 = contentIn (evalAll σ v st) e := by
  have hw := h.wf st h.mem
  rw [h.grows.roots] at mem
  rcases joinVersions_roots j inputs _ _ h.baseHas rv mem with ⟨q, hq, eq⟩ | ⟨hm, hno⟩
  · obtain ⟨e, hr⟩ := h.rootJoined q hq
    refine ⟨e, ?_, ?_⟩
    · rw [eq]
      exact mem_of_lookup _ hr.root
    · rw [eq, ← content_cases v hw h.jwf h.sub (.inl hr.version)]
      exact hr.content
  · have hver : st.rootVer rv.1 = some rv.2 := by
      cases hall : (liveInputs σ inputs).all fun (_, s) => s.rootVer rv.1 == some rv.2 with
      | true => exact beq_iff_eq.1 (List.all_eq_true.1 hall (i, st) h.taken)
      | false =>
        have hj : rv ∈ joinedRoots (liveInputs σ inputs) first :=
          List.mem_filter.2 ⟨hm, by show (!_) = true; rw [hall]; rfl⟩
        exact absurd rfl (hno rv hj)
    have hem : (rv.1, rv.2) ∈ st.roots := mem_of_lookup _ hver
    exact ⟨rv.2, hem, content_cases v hw h.jwf h.sub (.inl (has_of_isVer (wf_rootVer hw _ hem)))⟩

open JoinStages JoinCovered in
/-- A join keeps the referents' roots, as each input has them. -/
theorem take_carries {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {st first J : State σ}
    {v : SValuation} (h : Take j fork inputs i k st first J v) (rooted : ∀ s ∈ inputs, s.knownRooted = true) :
    Carries st J (evalAll σ v st) (evalAll σ v J) := by
  have hw := h.wf st h.mem
  refine ⟨formal_same hw h.jwf h.known, fun r d formal => ?_, fun r e _ formal => ?_⟩
  · exact content_cases v hw h.jwf h.sub (.inl (has_of_isVal (wf_known hw (r, d) (known_of_formal formal)).2))
  · obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
    have known := known_of_formal formal
    have each : ∀ s ∈ inputs, (s.rootVer r).isSome = true := by
      intro s hs
      refine List.all_eq_true.1 (rooted s hs) (r, d) ?_
      rw [h.formed.known s hs, ← h.formed.known st h.mem]
      exact known
    obtain ⟨ver, hver⟩ := Option.isSome_iff_exists.1 (each first h.firstMem)
    have common : (r, ver) ∈ commonRoots (liveInputs σ inputs) first := by
      refine List.mem_filter.2 ⟨mem_of_lookup _ hver, List.all_eq_true.2 fun x hx => ?_⟩
      exact each x.2 (List.mem_of_getElem? (mem_liveInputs (i := x.1) (s := x.2) hx))
    have has : (baseOf j fork inputs first).rootVer r ≠ none := lookup_ne_none (x := r) (b := ver) _ common
    have kept := joinVersions_keeps j inputs r (joinedRoots (liveInputs σ inputs) first) _ has
    cases found : (versionsOf j fork inputs first).rootVer r with
    | none => exact absurd found kept
    | some ver' => exact ⟨ver', by rw [h.grows.roots]; exact mem_of_lookup _ found⟩

/-- Over a join the versions follow the store as they did in the state of the
input the arrival took. -/
theorem follows_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (rooted : ∀ s ∈ inputs, s.knownRooted = true)
    (wfs : ∀ s ∈ inputs, s.WellFormed = true) {i : Nat} {st : State σ} (input : inputs[i]? = some st)
    {a b : ArrivalAt σ} (store : b.store = a.store) (took : b.took j = some i) {v w : SValuation}
    (keeps : KeepsInputs st v w) (follows : versionsFollow σ st v a = true)
    (cover : CoversUnder σ (join σ j fork inputs).readMeasures b w) :
    versionsFollow σ (join σ j fork inputs).readMeasures w b = true := by
  have parts := JoinStages.joinFormed_parts formed
  obtain ⟨hJ, extends_⟩ := Extend.wholeExtends σ laws j fork inputs formed wfs
  have quiet := Extend.join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (Extend.wellFormed_iff.1 hJ)
  have hJoin := quiet.2.wellFormed
  have mine : w.took j = some i := by rw [cover.1]; exact took
  -- The basis does not leave this input out: the covered arrival took it.
  have possible : basisContradictory σ st = false := by
    have chooses : w.choosesIn (join σ j fork inputs) :=
      choosesIn_of_extends (StateProof.measuresCover laws hJoin).2.1.1 trivial cover.2.2.1
    obtain ⟨k, hk, here⟩ := chooses _ (JoinStages.join_head (j := j) (fork := fork) parts.nonempty) rfl
    obtain ⟨⟨k', s⟩, hm, hk'⟩ := List.mem_map.1 hk
    obtain ⟨hs, off⟩ := JoinStages.mem_joinRemaining.1 hm
    have hk' : k' = k := hk'
    have same : k = i := Option.some.inj (here.symm.trans mine)
    rw [hk', same, input] at hs
    cases hs
    exact off
  have hrem := JoinStages.mem_joinRemaining.2 ⟨input, possible⟩
  have hlive := JoinStages.liveInputs_remaining hrem
  obtain ⟨k, first, hm, _, hgv, hnn, _⟩ := JoinStages.join_grows (j := j) (fork := fork) parts.nonempty
  have hfirst := JoinStages.mem_joinRemaining.1 (by rw [← hlive]; exact hm)
  have take : JoinCovered.Take j fork inputs i k st first (joinWhole σ j fork inputs) w :=
    { laws := laws, formed := parts, wf := wfs, input := input, took := mine
      taken := by rw [hlive]; exact hrem
      live := hm, jwf := hJ, sub := (extends_ i st input (.inl possible)).1
      firstSub := (extends_ k first hfirst.1 (.inl hfirst.2)).1, grows := hgv, named := hnn }
  have more := StateProof.measuresCover laws hJoin
  have kept := readMeasures_kept (join σ j fork inputs)
  have sub : ∀ n ∈ (joinWhole σ j fork inputs).nodes, n ∈ (join σ j fork inputs).readMeasures.nodes :=
    fun n mem => more.2.1.1.1 n (quiet.1.adds.nodes n mem)
  have roots : (join σ j fork inputs).readMeasures.roots = (joinWhole σ j fork inputs).roots :=
    kept.roots.trans quiet.1.roots
  have known : (join σ j fork inputs).readMeasures.known = (joinWhole σ j fork inputs).known :=
    kept.known.trans quiet.1.known
  have hst := wfs st (List.mem_of_getElem? input)
  have old := take_carries take rooted
  have under : ∀ {y : String}, st.has y = true → contentIn (evalAll σ w st) y = contentIn (evalAll σ v st) y :=
    fun has => content_carried hst hst (fun _ h => h) keeps has
  have carries : Carries st (join σ j fork inputs).readMeasures (evalAll σ v st)
      (evalAll σ w (join σ j fork inputs).readMeasures) := by
    refine ⟨JoinCovered.formal_same hst more.1 (known.trans take.known), fun r d formal => ?_, fun r e mem formal => ?_⟩
    · have has := has_of_isVal (wf_known hst (r, d) (known_of_formal formal)).2
      rw [content_cases w hst more.1 (fun n mem => sub n (take.sub n mem)) (.inl has)]
      exact under has
    · rw [roots]
      exact old.rooted r e mem formal
  refine follows_core cover fun r d ver mem formal => ?_
  rw [roots] at mem
  rw [carries.formal r] at formal
  obtain ⟨e, root, content⟩ := take_root take mem
  refine root_carried carries store formal (follows_root follows root) fun h _ => .inl ?_
  unfold contentValue
  rw [content_cases w hJ more.1 sub (.inl (has_of_isVer (wf_rootVer hJ (r, ver) mem))), content,
    under (has_of_isVer (wf_rootVer hst (r, e) root))]

/-! ## A loop's header -/

/-- A header's counted binder leaves the reference parameters and, where `other`
says that a root is not the binder's, the root's versions. -/
theorem headerValues_kept (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} (w : Extend.WF (headerSummaries entering h)) {r : String}
    {other : Prop} (apart : other → ∀ b, h.counted = some b → r ≠ b.root) :
    (headerValues σ derives entering h).known = (headerSummaries entering h).known ∧
      (other → ∀ ver, (r, ver) ∈ (headerValues σ derives entering h).roots ↔ (r, ver) ∈ (headerSummaries entering h).roots) := by
  unfold headerValues
  dsimp only
  generalize headerSummaries entering h = st at w ⊢
  split
  · next b counted =>
    have hq := (Extend.valuesFor_inv laws w [b.lower, b.upper] (fun _ => none) (some [])).quiet
    generalize st.valuesFor [b.lower, b.upper] (fun _ => none) (some []) = q at hq ⊢
    obtain ⟨t, m⟩ := q
    dsimp only at hq ⊢
    have same : t.known = st.known ∧ (other → ∀ ver, (r, ver) ∈ t.roots ↔ (r, ver) ∈ st.roots) :=
      ⟨hq.known, fun _ ver => by rw [hq.roots]⟩
    split
    · split
      · next lo hi _ _ _ ty _ =>
        have base : ∀ names, ({ ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot
            b.root b.ver with names := names } : State σ).known = st.known ∧
              (other → ∀ ver, (r, ver) ∈ ({ ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot
                b.root b.ver with names := names } : State σ).roots ↔ (r, ver) ∈ st.roots) := by
          intro names
          refine ⟨?_, fun is ver => ?_⟩
          · show ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).known = st.known
            rw [Extend.addNode_known, addValue_known]
            exact hq.known
          · show (r, ver) ∈ (b.root, b.ver) ::
              ((t.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).roots.filter (·.1 != b.root) ↔ _
            rw [addNode_roots, addValue_roots, hq.roots, List.mem_cons, List.mem_filter]
            constructor
            · rintro (eq | ⟨mem, _⟩)
              · exact absurd (congrArg Prod.fst eq) (apart is b counted)
              · exact mem
            · exact fun mem => .inr ⟨mem, by simpa using apart is b counted⟩
        split
        · rw [addFact_known, addFact_known, addFact_roots, addFact_roots]
          exact base _
        · rw [addFact_known, addFact_roots]
          exact base _
      · exact same
    · exact same
  · exact ⟨rfl, fun _ _ => Iff.rfl⟩

/-- A header's invariants add values and facts. -/
theorem header_quiet (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {h : HeaderInfo}
    {entering : State σ} (w : Extend.WF (headerValues σ derives entering h)) :
    Extend.Quiet (headerValues σ derives entering h) (header σ derives entering h) := by
  unfold header
  dsimp only
  split
  · have hQ := Extend.valuesFor_inv laws w ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups
      (fun _ => none) (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses))
    generalize (headerValues σ derives entering h).valuesFor
      ((h.invariants.map HeaderInvariant.stated).flatMap Stated.names).eraseDups (fun _ => none)
      (some ((h.invariants.map HeaderInvariant.stated).flatMap Stated.readUses)) = R at hQ ⊢
    obtain ⟨s, m⟩ := R
    dsimp only
    refine hQ.quiet.trans (Extend.factsWF_foldl hQ.wf _ fun t _ wt a _ => ?_).1.quiet
    obtain ⟨c, i⟩ := a
    exact Extend.addMapped_wf wt _ _ _ _ none (Or.inl rfl)
  · exact Extend.Quiet.refl _

/-- What this part reads of a formed header's state `T`: it is well formed, has
the nodes of the header's versions and summaries, the entering state's
reference parameters, and at each referent the root the versions and summaries
give it. -/
structure HeaderMade (entering : State σ) (h : HeaderInfo) (T : State σ) : Prop where
  wf : T.WellFormed = true
  sub : ∀ n ∈ (headerSummaries entering h).nodes, n ∈ T.nodes
  enters : ∀ n ∈ entering.nodes, n ∈ T.nodes
  known : T.known = entering.known
  roots : ∀ r d, entering.formal? r = some d → ∀ ver, (r, ver) ∈ T.roots ↔ (r, ver) ∈ (headerSummaries entering h).roots

theorem header_made (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hE : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) :
    HeaderMade entering h (header σ derives entering h).readMeasures := by
  have w := Extend.wellFormed_iff.1 hE
  have ok := Extend.headerOk_of formed
  have h1 := Extend.headerSummaries_made laws w ok
  have h2 := Extend.headerValues_wf laws derives w ok
  have h3 := header_quiet laws derives h2.2
  have h4 := (Extend.header_wf laws derives h2.2).2.wellFormed
  have more := StateProof.measuresCover laws h4
  have kept := readMeasures_kept (header σ derives entering h)
  have sub : ∀ n ∈ (headerSummaries entering h).nodes, n ∈ (header σ derives entering h).readMeasures.nodes :=
    fun n mem => more.2.1.1.1 n (h3.adds.nodes n (h2.1.nodes n mem))
  have summed : (headerSummaries entering h).known = entering.known :=
    headerSummaries_keeps State.known Extend.addNode_known addFact_known (fun _ _ _ => rfl) entering h
  refine ⟨more.1, sub, fun n mem => sub n (h1.rooted.adds.nodes n mem), ?_, fun r d formal ver => ?_⟩
  · refine kept.known.trans (h3.known.trans (Eq.trans ?_ summed))
    exact (headerValues_kept laws derives h1.wf (r := "") (other := False) False.elim).1
  · have other : ∀ b, h.counted = some b → r ≠ b.root :=
      fun b counted => ok.binder b counted (r, d) (known_of_formal formal)
    rw [kept.roots, h3.roots]
    exact (headerValues_kept laws derives h1.wf (other := True) fun _ => other).2 trivial ver

/-- The overlay of a root's changed places mixes the two contents. -/
theorem headerOverlay_mix (projected : Bool) (o x : Owned) (ty : σ.Ty) : ∀ (pats : List ChangedPlace) (y : Owned),
    Mix o x y → Mix o x (headerOverlay σ projected y x ty pats)
  | [], _, h => h
  | c :: pats, y, h => headerOverlay_mix projected o x ty pats _ ((overlayPlace_mix projected y x ty c).trans h)

open StateProof.Iterations StateProof.HeaderSummary in
/-- What the store holds of a referent the loop writes, at an arrival the
input's state covers: what the capture there holds. -/
theorem root_content (laws : StateLaws σ) {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (parts : HeaderParts entering h nexts) (hE : entering.WellFormed = true) (shares : SharesRoots entering input)
    {a : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ input a v) {r e : String} {d : FormalReads}
    (formal : entering.formal? r = some d) (mem : (r, e) ∈ input.roots) {c : Held}
    (content : contentIn (evalAll σ v input) d.capture = some c) :
    rootContent entering a r = (captureContents a.store c).map Held.owned := by
  have same := JoinCovered.formal_same hE shares.wf shares.known
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, e) mem
  unfold RootAgreement at agree
  dsimp only at agree
  rw [same r, formal] at agree
  obtain ⟨c', ty, F⟩ := formalParts_of laws agree
  obtain rfl : c' = c := Option.some.inj (F.capture.symm.trans content)
  obtain ⟨⟨ver, root⟩, none_, _⟩ := parts.params (r, d) (known_of_formal formal) d.parameter List.mem_cons_self
  obtain ⟨ver', root', _⟩ := shares.roots (d.parameter, ver) root
  have at_entry := entry_held cover root' ((same _).trans none_) (has_of_content F.parameter)
  have captured : a.capture d = some c' := by
    unfold ArrivalAt.capture
    rw [← at_entry]
    exact F.parameter
  unfold rootContent
  rw [formal]
  dsimp only
  rw [captured, Option.bind_some]

open StateProof.Iterations StateProof.HeaderSummary in
/-- Over an edge into a loop's header the versions follow the store. `input` is
the state the arrival came from, which has the entering state's values and
gives a referent the loop does not write the version it has on entering
(`HeaderInfo.keptByNexts`). `parts` says it of the referents the loop writes in
part. -/
theorem follows_header (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {entering input : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hE : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (shares : SharesRoots entering input)
    (rooted : entering.knownRooted = true) (values : ∀ n ∈ entering.nodes, n ∈ input.nodes)
    (unwritten : ∀ r e, (r, e) ∈ entering.roots → (entering.formal? r).isSome = true → r ∉ h.overlayRoots →
      (r, e) ∈ input.roots)
    {a : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ input a v)
    (follows : versionsFollow σ input v a = true) (keeps : KeepsInputs entering v w)
    (own : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2)
    (after : CoversUnder σ (header σ derives entering h).readMeasures a w)
    (inPart : ∀ r d ver, entering.formal? r = some d → r ∈ h.overlayRoots →
      (∀ c ∈ h.writes, c.1 = r → c.2.whole = false) → (r, ver) ∈ (header σ derives entering h).readMeasures.roots →
      w.own (versionName h r) = rootContent entering a r →
        rootFollows σ (header σ derives entering h).readMeasures a
          (evalAll σ w (header σ derives entering h).readMeasures)
          (capturesOf (header σ derives entering h).readMeasures
            (evalAll σ w (header σ derives entering h).readMeasures)) r ver = true) :
    versionsFollow σ (header σ derives entering h).readMeasures w a = true := by
  have made := header_made laws derives hE formed
  have parts := headerParts_of laws formed
  generalize (header σ derives entering h).readMeasures = T at made after inPart ⊢
  have same := JoinCovered.formal_same hE shares.wf shares.known
  have older : ∀ {y : String}, entering.has y = true →
      contentIn (evalAll σ w T) y = contentIn (evalAll σ v input) y := by
    intro y has
    rw [content_carried hE made.wf made.enters keeps has, content_cases v hE shares.wf values (.inl has)]
  have summed : ∀ r ver, (r, ver) ∈ T.roots → ∀ d, entering.formal? r = some d →
      (r, ver) ∈ (headerSummaries entering h).roots := fun r ver mem d formal => (made.roots r d formal ver).1 mem
  have carries : Carries input T (evalAll σ v input) (evalAll σ w T) := by
    refine ⟨fun r => ?_, fun r d formal => ?_, fun r e _ formal => ?_⟩
    · rw [JoinCovered.formal_same hE made.wf made.known, same]
    · rw [same] at formal
      exact older (has_of_isVal (wf_known hE (r, d) (known_of_formal formal)).2)
    · obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
      rw [same] at formal
      have has := HeaderBinder.headerSummaries_hasRoot (h := h)
        (List.all_eq_true.1 rooted (r, d) (known_of_formal formal))
      obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 has
      exact ⟨ver, (made.roots r d formal ver).2 (mem_of_lookup _ found)⟩
  refine follows_core after fun r d ver mem formal => ?_
  rw [carries.formal r] at formal
  have formalE : entering.formal? r = some d := by rw [← same]; exact formal
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    cases found : h.summaries.any (·.1 == r) with
    | false => rfl
    | true =>
      obtain ⟨⟨r', ls⟩, hm, eq⟩ := List.any_eq_true.1 found
      have eq : r' = r := beq_iff_eq.1 eq
      subst eq
      unfold HeaderInfo.formedIn at formed
      simp only [Bool.and_eq_true] at formed
      obtain ⟨⟨⟨⟨⟨⟨⟨_, c8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
      have one := List.all_eq_true.1 c8 (r', ls) hm
      simp only [Bool.and_eq_true] at one
      rw [formalE] at one
      cases one.1.1.2
  rcases root_cases hE parts (summed r ver mem d formalE) unsummarized with
    ⟨root, unchanged⟩ | ⟨written, ev, ty, root, typed, named, node⟩
  · -- The loop does not write the referent.
    have apart : r ∉ h.overlayRoots := by
      intro written
      obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 written).1)
      have : x.2 ∈ patterns h r := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩, rfl⟩
      rw [show patterns h r = [] from unchanged] at this
      cases this
    refine root_carried carries rfl formal
      (follows_root follows (unwritten r ver root (by rw [formalE]; rfl) apart)) fun _ _ => .inl ?_
    unfold contentValue
    rw [older (has_of_isVer (wf_rootVer hE (r, ver) root))]
  · have named : ver = versionName h r := named
    have value : w.own (versionName h r) = rootContent entering a r := by
      refine own (versionName h r, _) (List.mem_filterMap.2 ⟨r, written, ?_⟩)
      show (if (entering.rootVer r).isNone = true then none else _) = _
      rw [show entering.rootVer r = some ev from root]
      rfl
    have node' := made.sub _ node
    cases whole : (patterns h r).any (·.whole) with
    | false =>
      refine inPart r d ver formalE written (fun c hc eq => ?_) mem value
      exact Bool.eq_false_iff.2 (List.any_eq_false.1 whole c.2
        (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, beq_iff_eq.2 eq⟩, rfl⟩))
    | true =>
      -- The loop replaces the whole of it, so the version is what the store holds.
      obtain ⟨e, before, _⟩ := shares.roots (r, ev) (mem_of_lookup _ root)
      refine root_carried carries rfl formal (follows_root follows before) fun c content => .inr (.inl ?_)
      apply contentValue_map
      rw [named, header_own made.wf w node' whole, value]
      exact root_content laws parts hE shares cover formalE before content

open StateProof.Iterations StateProof.HeaderSummary in
/-- On entering the loop, the referents it writes in part follow the store too:
their versions overlay the version on entering with what the store holds. -/
theorem enters_inPart (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hE : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (rooted : entering.knownRooted = true)
    {a : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ entering a v)
    (follows : versionsFollow σ entering v a = true) (keeps : KeepsInputs entering v w) {r ver : String}
    {d : FormalReads} (formal : entering.formal? r = some d) (written : r ∈ h.overlayRoots)
    (inPart : ∀ c ∈ h.writes, c.1 = r → c.2.whole = false)
    (mem : (r, ver) ∈ (header σ derives entering h).readMeasures.roots)
    (value : w.own (versionName h r) = rootContent entering a r) :
    rootFollows σ (header σ derives entering h).readMeasures a
      (evalAll σ w (header σ derives entering h).readMeasures)
      (capturesOf (header σ derives entering h).readMeasures
        (evalAll σ w (header σ derives entering h).readMeasures)) r ver = true := by
  have made := header_made laws derives hE formed
  have parts := headerParts_of laws formed
  generalize (header σ derives entering h).readMeasures = T at made mem ⊢
  have shares : SharesRoots entering entering := ⟨hE, rfl, fun rv hrv => ⟨rv.2, hrv, rfl⟩, fun _ _ _ _ => rfl⟩
  have older : ∀ {y : String}, entering.has y = true →
      contentIn (evalAll σ w T) y = contentIn (evalAll σ v entering) y :=
    fun has => content_carried hE made.wf made.enters keeps has
  have carries : Carries entering T (evalAll σ v entering) (evalAll σ w T) := by
    refine ⟨JoinCovered.formal_same hE made.wf made.known, fun r d formal => ?_, fun r e _ formal => ?_⟩
    · exact older (has_of_isVal (wf_known hE (r, d) (known_of_formal formal)).2)
    · obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
      have has := HeaderBinder.headerSummaries_hasRoot (h := h)
        (List.all_eq_true.1 rooted (r, d) (known_of_formal formal))
      obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 has
      exact ⟨ver, (made.roots r d formal ver).2 (mem_of_lookup _ found)⟩
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    have := (List.mem_filter.1 written).2
    simpa using this
  rcases root_cases hE parts ((made.roots r d formal ver).1 mem) unsummarized with
    ⟨_, unchanged⟩ | ⟨_, ev, ty, root, typed, named, node⟩
  · obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 written).1)
    have : x.2 ∈ patterns h r := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩, rfl⟩
    rw [show patterns h r = [] from unchanged] at this
    cases this
  · have named : ver = versionName h r := named
    have before : (r, ev) ∈ entering.roots := mem_of_lookup _ root
    have node' := made.sub _ node
    have hasEv := has_of_isVer (wf_rootVer hE (r, ev) before)
    have typed' : T.tyOf ev = some ty := (tyOf_cases hE made.wf made.enters (.inl hasEv)).trans typed
    have partial_ : ¬ (patterns h r).any (·.whole) = true := by
      intro some_
      obtain ⟨c, hc, whole⟩ := List.any_eq_true.1 some_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hx, eq⟩ := List.mem_filter.1 hx
      rw [inPart x hx (beq_iff_eq.1 eq)] at whole
      cases whole
    refine root_carried carries rfl formal (follows_root follows before) fun c content => ?_
    have stored := value.trans (root_content laws parts hE shares cover formal before content)
    have entered : contentValue (evalAll σ w T) ev = contentValue (evalAll σ v entering) ev := by
      unfold contentValue
      rw [older hasEv]
    rw [named, ← entered]
    cases old : contentValue (evalAll σ w T) ev with
    | none =>
      left
      rw [← old]
      unfold contentValue
      rw [header_entering made.wf w node' partial_ (.inl old)]
    | some o =>
      cases now : captureContents a.store c with
      | none =>
        left
        rw [← old]
        unfold contentValue
        rw [header_entering made.wf w node' partial_ (.inr fun x eq => ?_)]
        rw [stored, now] at eq
        cases eq
      | some x =>
        rw [now, Option.map_some] at stored
        refine .inr (.inr ⟨o, x, headerOverlay σ (entering.projectionOf r).isSome o x ty (patterns h r), rfl, rfl, ?_,
          headerOverlay_mix _ o x ty (patterns h r) o (.left o x)⟩)
        unfold contentValue
        rw [header_over made.wf w node' partial_ old typed' stored]

/-! ## One transfer -/

/-- A local invariant adds values and a fact. -/
theorem invariant_quiet (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (st : State σ)
    (inv : LocalInvariant) (site : String) (hw : st.WellFormed = true) :
    Extend.Quiet st (st.localInvariant derives inv site) ∧ (st.localInvariant derives inv site).WellFormed = true := by
  have w := Extend.wellFormed_iff.1 hw
  unfold State.localInvariant
  split
  · dsimp only
    have h := Extend.valuesFor_inv laws w (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses) = r at h ⊢
    obtain ⟨t, m⟩ := r
    dsimp only
    have h2 := Extend.addMapped_wf h.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)
    exact ⟨h.quiet.trans h2.1.quiet, h2.2.wellFormed⟩
  · exact ⟨Extend.Quiet.refl st, hw⟩

/-- What an edge between two points does by the code: its acts and the point it
comes from, in the rule of the point it leads to. -/
def EdgeActs (c : SrcCode σ) (p q : SPt) (acts : List (Act σ)) : Prop :=
  SymCode.into c q = .step p acts ∨ (∃ (j : String) (f : SPt) (ins : List (SPt × List (Act σ))) (i : Nat),
      SymCode.into c q = .join j f ins ∧ ins[i]? = some (p, acts)) ∨
    (∃ h, SymCode.into c q = .header p acts h) ∨ (p, acts) ∈ SymCode.nextInputs c q ∨
      ∃ inv site, SymCode.into c q = .invariant p acts inv site

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- The transfer into a point that has a state is formed over the states its
back edges bring, each among `nexts`. -/
theorem formed_nexts (formed : CodeFormed σ c derives) {q : SPt} {T : State σ} (state : stateAt c derives q = some T) :
    ∃ nexts, (∀ p acts st, (p, acts) ∈ SymCode.nextInputs c q → stateAt c derives p = some st →
      st.applyAll acts ∈ nexts) ∧ Into.formedIn derives (stateAt c derives) nexts (SymCode.into c q) = true := by
  have here := formed.2 q (DescribeProof.Formed.states_fed c derives q T state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  refine ⟨_, fun p acts st mem at_ => ?_, here.2⟩
  refine List.mem_filterMap.2 ⟨(p, acts), mem, ?_⟩
  show (stateAt c derives p).map _ = _
  rw [at_]
  rfl

/-- What `HeaderPartsFollow` says of one header point of the code. -/
def PartsFollow (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p q : SPt) : Prop :=
  ∀ e eacts acts h est st T, SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q →
    stateAt c derives e = some est → stateAt c derives p = some st → stateAt c derives q = some T →
    ∀ r d ver, (est.applyAll eacts).formal? r = some d → r ∈ h.overlayRoots →
      (∀ c ∈ h.writes, c.1 = r → c.2.whole = false) → (r, ver) ∈ T.roots →
    ∀ (a : ArrivalAt σ) v w, CoversUnder σ (st.applyAll acts) a v → versionsFollow σ (st.applyAll acts) v a = true →
      KeepsInputs (est.applyAll eacts) v w → w.own (h.name ++ " " ++ r) = rootContent (est.applyAll eacts) a r →
      CoversUnder σ T a w →
      rootFollows σ T a (evalAll σ w T) (capturesOf T (evalAll σ w T)) r ver = true

/-- What a transfer from `p` to `q` makes of the arrival `a'` and the valuations
`out` that the acts of its edge leave in the state `st` there: `SymStep`, after
its acts. -/
inductive Over (c : SrcCode σ) (derives : State σ → Obligation → Bool) (p q : SPt) (st : State σ)
    (acts : List (Act σ)) (a' : ArrivalAt σ) (out : SValuation → Prop) : ArrivalAt σ → (SValuation → Prop) → Prop
  | step : SymCode.into c q = .step p acts → Over c derives p q st acts a' out a' out
  | join (j : String) (fork : SPt) (inputs : List (SPt × List (Act σ))) (i : Nat) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) →
      Over c derives p q st acts a' out { a' with took := fun x => if x == j then some i else a'.took x }
        (fun w => ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) a' v ∧ w = v.atJoin (st.applyAll acts) a' j i)
  | headerEnter (h : HeaderInfo) : SymCode.into c q = .header p acts h →
      Over c derives p q st acts a' out a' (FromHeader (st.applyAll acts) (st.applyAll acts) h a' out)
  | headerNext (e : SPt) (eacts : List (Act σ)) (h : HeaderInfo) (est : State σ) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q → stateAt c derives e = some est →
      Over c derives p q st acts a' out a' (FromHeader (est.applyAll eacts) (st.applyAll acts) h a' out)
  | invariant (inv : LocalInvariant) (site : String) : SymCode.into c q = .invariant p acts inv site →
      Over c derives p q st acts a' out a' (FromInput (st.applyAll acts) a' out)

/-- A transfer takes the acts of its edge and goes on from there. -/
theorem over_of_step {p q : SPt} {a b : ArrivalAt σ} {prior after : SValuation → Prop}
    (step : SymStep c derives p a prior q b after) :
    ∃ st acts a' out, stateAt c derives p = some st ∧ EdgeActs c p q acts ∧ ActsTaken σ st acts a a' prior out ∧
      Over c derives p q st acts a' out b after := by
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken => exact ⟨st, acts, _, _, at_, .inl into, taken, .step into⟩
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    exact ⟨st, acts, a', out, at_, .inr (.inl ⟨j, fork, inputs, i, into, input⟩), taken, .join j fork inputs i into input⟩
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    exact ⟨st, acts, _, out, at_, .inr (.inr (.inl ⟨info, into⟩)), taken, .headerEnter info into⟩
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    exact ⟨st, acts, _, out, at_, .inr (.inr (.inr (.inl next))), taken, .headerNext e eacts info est into next entering⟩
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    exact ⟨st, acts, _, out, at_, .inr (.inr (.inr (.inr ⟨inv, site, into⟩))), taken, .invariant inv site into⟩

/-- Acts taken along an edge and what its transfer makes of them are a step. -/
theorem Over.symStep {p q : SPt} {st : State σ} {acts : List (Act σ)} {a a' b : ArrivalAt σ}
    {prior out after : SValuation → Prop} (over : Over c derives p q st acts a' out b after)
    (at_ : stateAt c derives p = some st) (taken : ActsTaken σ st acts a a' prior out) :
    SymStep c derives p a prior q b after := by
  cases over with
  | step into => exact .step p q acts st a a' prior out into at_ taken
  | join j fork inputs i into input => exact .join q j fork inputs i p acts st a a' prior out into input at_ taken
  | headerEnter info into => exact .headerEnter q p acts info st a a' prior out into at_ taken
  | headerNext e eacts info est into next entering =>
    exact .headerNext q p e acts eacts info st est a a' prior out into next entering at_ taken
  | invariant inv site into => exact .invariant q p acts inv site st a a' prior out into at_ taken

/-- The versions follow the store after a transfer, where they do after the
acts of its edge, as `versions_step` says. -/
theorem versions_over (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} (parts : PartsFollow c derives p q)
    {st : State σ} {acts : List (Act σ)} {a' b : ArrivalAt σ} {out after : SValuation → Prop}
    (at_ : stateAt c derives p = some st) (over : Over c derives p q st acts a' out b after)
    (follows : ∀ v, out v → CoversUnder σ (st.applyAll acts) a' v → versionsFollow σ (st.applyAll acts) v a' = true) :
    VersionsFollowStore c derives q b after := by
  intro T state w from_ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨back, _⟩ := formed_into formed state
  obtain ⟨nexts, among, formedIn⟩ := formed_nexts formed state
  subst eq
  cases over with
  | step into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have two := (Grows.acts laws (wf _ _ at_) formedIn).two
    have more := StateProof.measuresCover laws two
    have kept := readMeasures_kept (st.applyAll acts)
    exact follows_same two more.1 more.2.1.1.1 kept.roots kept.known (fun _ _ => rfl)
      (follows w from_ (covers_down laws two cover)) cover
  | join j fork inputs i into input =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted)) = true := joined
      rw [Bool.and_eq_true] at joined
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
        obtain ⟨y, hy, eq⟩ := mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact (Grows.acts laws (wf _ _ h0) (formedEach y hy s0 h0)).two
      obtain ⟨t, eq, place⟩ := mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      have unnamed : (st.applyAll acts).namesJoin j = false := by
        have formed_ := joined.1
        simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed_
        obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed_
        simpa using (names _ (List.mem_of_getElem? place)).1
      obtain ⟨u, hu, covers, rfl⟩ := from_
      refine follows_join laws joined.1 (List.all_eq_true.1 joined.2) wfs place (a := a')
        (b := { a' with took := fun x => if x == j then some i else a'.took x }) rfl (by simp)
        (Identities.keeps_atJoin unnamed u a' i) (follows u hu covers) cover
  | headerEnter info into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, covers, kept, _, own⟩ := from_
    have two := (Grows.acts laws (wf _ _ at_) formedIn.1.1.1).two
    have follows := follows u hu covers
    have rooted : (st.applyAll acts).knownRooted = true := ((Bool.and_eq_true _ _).mp formedIn.2.2).1
    exact follows_header laws derives two formedIn.1.1.2
      ⟨two, rfl, fun rv hrv => ⟨rv.2, hrv, rfl⟩, fun _ _ _ _ => rfl⟩ rooted (fun _ h => h) (fun _ _ h _ _ => h) covers
      follows kept own cover fun r d ver formal written inPart mem value =>
        enters_inPart laws derives two formedIn.1.1.2 rooted covers follows kept formal written inPart mem value
  | headerNext e eacts info est into next entering =>
    have follow := parts e eacts acts info est st _ into next entering at_ state
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, covers, kept, _, own⟩ := from_
    have two := (Grows.acts laws (wf _ _ at_) (back _ _ next st at_)).two
    have enters := (Grows.acts laws (wf _ _ entering) formedIn.1.1.1).two
    have follows := follows u hu covers
    have member := among p acts st next at_
    obtain ⟨rooted, keeps⟩ := (Bool.and_eq_true _ _).mp formedIn.2.2
    obtain ⟨unwritten, nodes⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 keeps _ member)
    have headed := Iterations.headerParts_of laws formedIn.1.1.2
    refine follows_header laws derives enters formedIn.1.1.2
      ⟨two, headed.known _ member, headed.roots _ member, fun k hk x hx => (headed.params k hk x hx).2.2 _ member⟩
      rooted (fun n mem => ?_) (fun r ver mem formal apart => ?_) covers follows kept own cover
      fun r d ver formal written inPart mem value =>
        follow r d ver formal written inPart mem _ u w covers follows kept value cover
    · rw [← Bounds.nodes_same_eq laws _ _ nodes] at mem
      exact List.mem_of_mem_drop mem
    · have one := List.all_eq_true.1 unwritten (r, ver) mem
      obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
      have known : (est.applyAll eacts).known.any (·.1 == r) = true :=
        List.any_eq_true.2 ⟨(r, d), known_of_formal formal, by simp⟩
      simp only [known, Bool.or_eq_true, List.contains_iff_mem, Bool.not_true] at one
      rcases one with (one | one) | one
      · exact absurd one apart
      · cases one
      · exact one
  | invariant inv site into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, covers, kept⟩ := from_
    have two := (Grows.acts laws (wf _ _ at_) formedIn.1.1).two
    obtain ⟨quiet, three⟩ := invariant_quiet laws derives (st.applyAll acts) inv site two
    have more := StateProof.measuresCover laws three
    have measured := readMeasures_kept ((st.applyAll acts).localInvariant derives inv site)
    exact follows_same two more.1 (fun n mem => more.2.1.1.1 n (quiet.adds.nodes n mem))
      (measured.roots.trans quiet.roots) (measured.known.trans quiet.known) kept
      (follows u hu covers) cover

/-- Where the versions follow the store after the acts of the edge a transfer
takes, they follow it at the point it leads to. -/
theorem versions_step (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} (parts : PartsFollow c derives p q)
    {a b : ArrivalAt σ} {prior after : SValuation → Prop} (step : SymStep c derives p a prior q b after)
    (acted : ∀ st acts a' out, stateAt c derives p = some st → EdgeActs c p q acts →
      ActsTaken σ st acts a a' prior out → ∀ v, out v → CoversUnder σ (st.applyAll acts) a' v →
        versionsFollow σ (st.applyAll acts) v a' = true) : VersionsFollowStore c derives q b after := by
  obtain ⟨st, acts, a', out, at_, edge, taken, over⟩ := over_of_step step
  exact versions_over laws formed wf parts at_ over (acted st acts a' out at_ edge taken)

end FormsProof

end Kernel
