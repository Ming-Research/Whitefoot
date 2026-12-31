module

public import Whitefoot.CoverCheck
public import Whitefoot.StateProof.Header
public import Whitefoot.StateProof.Extend.Header
public import Whitefoot.StateProof.Extend.Join

/-!
# A loop header's summaries agree with every arrival (#1744)

`headerSummariesAgree_of` proves `HeaderSummariesAgree` from `HeaderExtends`,
part (c) of "Piece 8 split (item 901)" in
`research/investigations/spec-redesign/LEAN-L8.md`, and `headerSummariesAgree`
gives it the proof of `HeaderExtends`.

- What the proof reads of `HeaderInfo.formedIn` is `HeaderFormed`, and only
  `headerFormed_of` unfolds that check: the names a header gives are distinct
  and new to the state it enters, a summarized root has a version of a
  reference's type there, in each next-header input too, and is no formal's
  referent, and the root of each of its locations has a version.
- The lists of those names and the step of `headerSummaries` are
  `StateProof/Extend/Header.lean`'s.
- `summariesShape` says what the folds of `headerBases` and `headerSummaries`
  make: every new node has one of those names, each summary's inputs are
  nodes that are values of their own, a summarized root's one version holds
  the summary's value, every other root has the version `headerBases` gives
  it, and each new fact is a type fact of a summary.
- The valuation is `HeaderInfo.atArrival` of the arrival's own
  `SummaryInputs`. Its two batches name only new nodes, so the entering
  state keeps its values (`atArrival_inputs`).
- `summaryAgreement` says that a summary holds the stored reference. Its type
  is the one the incoming state gives the root, for a dead holder too, and the
  root's version at entry is the entering state's.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderSummary

open Growing Extend

variable {σ : StateSetting}

/-! ## Lists and names -/

/-- A pair's key gives its value where every pair of that key has the value. -/
theorem lookup_agreed {β : Type} {x : String} {b : β} : ∀ {l : List (String × β)}, (x, b) ∈ l →
    (∀ y ∈ l, y.1 = x → y.2 = b) → l.lookup x = some b
  | [], h, _ => absurd h List.not_mem_nil
  | (k, c) :: l, h, ha => by
    rw [List.lookup_cons]
    cases hk : x == k with
    | true => exact congrArg some (ha (k, c) List.mem_cons_self (beq_iff_eq.1 hk).symm)
    | false =>
      rcases List.mem_cons.1 h with h | h
      · cases h
        simp at hk
      · exact lookup_agreed h fun y hy => ha y (List.mem_cons_of_mem _ hy)

theorem append_inj_right {a b : String} (c : String) (h : a ++ c = b ++ c) : a = b := by
  have h1 := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h1
  exact String.toList_injective (List.append_cancel_right h1)

/-- The name of the version a header gives a root. -/
abbrev versionName (h : HeaderInfo) (r : String) : String := h.name ++ " " ++ r

theorem versionName_inj (h : HeaderInfo) {r r' : String} (e : versionName h r = versionName h r') : r = r' :=
  JoinStages.joinedVer_inj (j := h.name) e

theorem summaryName_inj (h : HeaderInfo) {r r' : String} (e : h.summaryName r = h.summaryName r') : r = r' :=
  versionName_inj h (append_inj_right " summary" e)

/-! ## What the formation check gives -/

/-- What the proof reads of `HeaderInfo.formedIn`. -/
structure HeaderFormed (h : HeaderInfo) (st : State σ) (nexts : List (State σ)) : Prop where
  nodup : (versionNames h ++ h.indices ++ captureNames h ++ summaryNames h).Nodup
  fresh : ∀ x ∈ versionNames h ++ h.indices ++ captureNames h ++ summaryNames h, st.fresh x = true
  typed : ∀ r ts, (r, ts) ∈ h.summaries → (∃ ty, st.versionType r [] = some ty) ∧ st.formal? r = none
  formals : ∀ s ∈ nexts, s.sameFormals st = true
  incoming : ∀ s ∈ nexts, ∀ r ver, (r, ver) ∈ st.roots → ∃ ver' ty ty', s.rootVer r = some ver' ∧
    st.tyOf ver = some ty ∧ s.tyOf ver' = some ty' ∧ σ.sameTy ty ty' = true
  referent : ∀ r ts, (r, ts) ∈ h.summaries → ((st.versionType r []).bind σ.referent).isSome = true
  located : ∀ r ts, (r, ts) ∈ h.summaries → ∀ l ∈ ts, ∃ ver, st.rootVer l.root = some ver

theorem headerFormed_of {st : State σ} {h : HeaderInfo} {nexts : List (State σ)} (hf : h.formedIn st nexts = true) :
    HeaderFormed h st nexts := by
  unfold HeaderInfo.formedIn at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, _⟩, _⟩, _⟩, c6⟩, _⟩, c8⟩, _⟩, _⟩, _⟩, c12⟩, _⟩, _⟩ := hf
  refine ⟨(List.nodup_append.1 (noRepeat_iff.1 c1)).1,
    fun x hx => List.all_eq_true.1 c2 x (List.mem_append_left _ hx), fun r ts hp => ?_, fun s hs => ?_,
    fun s hs r ver hr => ?_, fun r ts hp => ?_, fun r ts hp l hl => ?_⟩
  · have h1 := List.all_eq_true.1 c8 (r, ts) hp
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨h2, h3⟩, _⟩, _⟩ := h1
    refine ⟨?_, Option.isNone_iff_eq_none.1 h3⟩
    cases ht : st.versionType r [] with
    | none =>
      rw [ht] at h2
      cases h2
    | some ty => exact ⟨ty, rfl⟩
  · have h1 := List.all_eq_true.1 c6 s hs
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 c12 s hs) (r, ver) hr
    dsimp only at h1
    cases hv : s.rootVer r with
    | none =>
      rw [hv] at h1
      simp at h1
    | some ver' =>
      cases ht : st.tyOf ver with
      | none =>
        rw [hv, ht] at h1
        simp at h1
      | some ty =>
        rw [hv, ht] at h1
        simp only [Bool.and_eq_true] at h1
        cases ht' : s.tyOf ver' with
        | none =>
          rw [ht'] at h1
          simp at h1
        | some ty' =>
          rw [ht'] at h1
          exact ⟨ver', ty, ty', rfl, rfl, ht', h1.2⟩
  · have h1 := List.all_eq_true.1 c8 (r, ts) hp
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1
  · have h1 := List.all_eq_true.1 c8 (r, ts) hp
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.1 h1.2 l hl
    unfold State.versionType at h2
    cases hv : st.rootVer l.root with
    | none =>
      rw [hv] at h2
      cases h2
    | some ver => exact ⟨ver, rfl⟩

/-- The names of different kinds a header gives, and those of different
roots, are different. -/
structure Apart (h : HeaderInfo) : Prop where
  roots : (h.summaries.map (·.1)).Nodup
  overlay : ∀ r ∈ h.summaries.map (·.1), r ∉ h.overlayRoots
  index : ∀ x ∈ h.indices, x ∉ versionNames h ∧ x ∉ captureNames h ∧ x ∉ summaryNames h
  capture : ∀ x ∈ captureNames h, x ∉ versionNames h ∧ x ∉ summaryNames h
  version : ∀ x ∈ versionNames h, x ∉ summaryNames h

theorem HeaderFormed.apart {h : HeaderInfo} {st : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts) :
    Apart h := by
  obtain ⟨n3, _, d3⟩ := List.nodup_append.1 ok.nodup
  obtain ⟨n2, _, d2⟩ := List.nodup_append.1 n3
  obtain ⟨n1, _, d1⟩ := List.nodup_append.1 n2
  have n1' : (h.overlayRoots ++ h.summaries.map (·.1)).Nodup :=
    List.Pairwise.of_map (S := (· ≠ ·)) (fun r => h.name ++ " " ++ r)
      (fun _ _ ne eq => ne (congrArg (fun r => h.name ++ " " ++ r) eq)) n1
  obtain ⟨_, n0, d0⟩ := List.nodup_append.1 n1'
  refine ⟨n0, fun r hr ho => d0 r ho r hr rfl, fun x hx => ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩,
    fun x hx => ⟨fun hy => ?_, fun hy => ?_⟩, fun x hx hy => ?_⟩
  · exact d1 x hy x hx rfl
  · exact d2 x (List.mem_append_right _ hx) x hy rfl
  · exact d3 x (List.mem_append_left _ (List.mem_append_right _ hx)) x hy rfl
  · exact d2 x (List.mem_append_left _ hy) x hx rfl
  · exact d3 x (List.mem_append_right _ hx) x hy rfl
  · exact d3 x (List.mem_append_left _ (List.mem_append_left _ hx)) x hy rfl

section Names

variable {h : HeaderInfo} {r : String} {ts : List HeaderLoc}

theorem version_mem (hp : (r, ts) ∈ h.summaries) : versionName h r ∈ versionNames h :=
  List.mem_map.2 ⟨r, List.mem_append_right _ (List.mem_map.2 ⟨(r, ts), hp, rfl⟩), rfl⟩

theorem summary_mem (hp : (r, ts) ∈ h.summaries) : h.summaryName r ∈ summaryNames h :=
  List.mem_map.2 ⟨(r, ts), hp, rfl⟩

theorem capture_mem (hp : (r, ts) ∈ h.summaries) {x : String} (hx : x ∈ h.choiceNames r ts) :
    x ∈ captureNames h :=
  List.mem_flatMap.2 ⟨(r, ts), hp, hx⟩

end Names

/-! ## The nodes a header adds -/

theorem addNode_new {st : State σ} {name : String} {k : NodeKind} {ty : σ.Ty} {x : String}
    (h : (st.addNode name k ty).has x = true) : x = name ∨ st.has x = true := by
  by_cases hx : x = name
  · exact Or.inl hx
  · refine Or.inr ?_
    unfold State.has at h ⊢
    rw [addNode_node?_ne st name k ty hx] at h
    exact h

/-- The state with an opaque input for each name, of the type `ty` gives it. -/
abbrev withParents (ty : String → σ.Ty) (l : List String) (st : State σ) : State σ :=
  l.foldl (fun s key => s.addNode key (.val .own) (ty key)) st

/-- The state with an opaque input for each name, all of one type. -/
abbrev withInputs (ty : σ.Ty) (l : List String) (st : State σ) : State σ :=
  l.foldl (fun s key => s.addNode key (.val .own) ty) st

/-- `U` is `T` with more nodes, each named in `N`. -/
structure Inputs (N : String → Prop) (T U : State σ) : Prop where
  kept : NodesKept T U
  names : ∀ x, U.has x = true → T.has x = true ∨ N x
  roots : U.roots = T.roots
  facts : U.facts = T.facts

theorem withParents_spec (ty : String → σ.Ty) : ∀ (l : List String) (T : State σ),
    Inputs (· ∈ l) T (withParents ty l T) ∧ ∀ x ∈ l, (withParents ty l T).has x = true
  | [], _ => ⟨⟨fun _ _ hn => hn, fun _ hx => Or.inl hx, rfl, rfl⟩, fun _ hx => absurd hx List.not_mem_nil⟩
  | k :: l, T => by
    obtain ⟨i, hi⟩ := withParents_spec ty l (T.addNode k (.val .own) (ty k))
    refine ⟨⟨fun x n hn => i.kept x n (addNode_kept T k _ (ty k) x n hn), fun x hx => ?_,
      i.roots.trans (addNode_roots T k _ (ty k)), i.facts.trans (addNode_facts T k _ (ty k))⟩, fun x hx => ?_⟩
    · rcases i.names x hx with h1 | h1
      · rcases addNode_new h1 with h2 | h2
        · exact Or.inr (h2 ▸ List.mem_cons_self)
        · exact Or.inl h2
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.1 hx with h1 | h1
      · rw [h1]
        exact i.kept.has (addNode_has T k _ (ty k))
      · exact hi x h1

theorem withInputs_spec (ty : σ.Ty) (l : List String) (T : State σ) :
    Inputs (· ∈ l) T (withInputs ty l T) ∧ ∀ x ∈ l, (withInputs ty l T).has x = true :=
  withParents_spec (fun _ => ty) l T

/-- A new input is a value of its own. -/
theorem withInputs_own (ty : σ.Ty) : ∀ (l : List String) (T : State σ) {x : String}, x ∈ l → T.has x = false →
    (withInputs ty l T).node? x = some ⟨x, .val .own, ty⟩
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | k :: l, T, x, h, hf => by
    by_cases hk : x = k
    · subst hk
      exact (withInputs_spec ty l (T.addNode x (.val .own) ty)).1.kept _ _ (addNode_node?_self T x _ ty hf)
    · refine withInputs_own ty l (T.addNode k (.val .own) ty) ((List.mem_cons.1 h).resolve_left hk) ?_
      cases hh : (T.addNode k (.val .own) ty).has x with
      | false => rfl
      | true =>
        rcases addNode_new hh with h1 | h1
        · exact absurd h1 hk
        · rw [hf] at h1
          cases h1

theorem rootVer_of_roots {st T : State σ} (h : T.roots = st.roots) (r : String) : T.rootVer r = st.rootVer r := by
  unfold State.rootVer
  rw [h]

/-! ### The backing versions and the summaries' subscripts -/

theorem headerBases_eq (st : State σ) (h : HeaderInfo) :
    headerBases st h =
      withInputs (σ.int 64 false) h.indices (h.overlayRoots.foldl (versionStep st h) st) := rfl

/-- What `headerBases` keeps of the entering state: its nodes and facts and
the versions of the summarized roots. -/
structure Based (h : HeaderInfo) (st0 T : State σ) : Prop where
  kept : NodesKept st0 T
  names : ∀ x, T.has x = true → st0.has x = true ∨ x ∈ h.overlayRoots.map (versionName h) ∨ x ∈ h.indices
  roots : ∀ r ∈ h.summaries.map (·.1), T.rootVer r = st0.rootVer r
  facts : T.facts = st0.facts

theorem Based.inputs {h : HeaderInfo} {st0 T U : State σ} {N : String → Prop} (b : Based h st0 T)
    (i : Inputs N T U) (hN : ∀ x, N x → x ∈ h.indices) : Based h st0 U := by
  refine ⟨fun x n hn => i.kept x n (b.kept x n hn), fun x hx => ?_,
    fun r hr => (rootVer_of_roots i.roots r).trans (b.roots r hr), i.facts.trans b.facts⟩
  rcases i.names x hx with h1 | h1
  · exact b.names x h1
  · exact Or.inr (Or.inr (hN x h1))

theorem versionStep_based {h : HeaderInfo} {st0 T : State σ} (ap : Apart h) (b : Based h st0 T) {r : String}
    (hr : r ∈ h.overlayRoots) : Based h st0 (versionStep st0 h T r) := by
  unfold versionStep
  cases hv : T.rootVer r with
  | none => exact b
  | some ev =>
    cases ht : T.tyOf ev with
    | none =>
      dsimp only
      rw [ht]
      exact b
    | some ty =>
      dsimp only
      rw [ht]
      refine ⟨fun x n hn => addNode_kept T _ _ ty x n (b.kept x n hn), fun x hx => ?_, fun r' hr' => ?_, ?_⟩
      · rcases addNode_new (st := T) hx with h1 | h1
        · exact Or.inr (Or.inl (List.mem_map.2 ⟨r, hr, h1.symm⟩))
        · exact b.names x h1
      · have hne : r' ≠ r := fun he => ap.overlay r' hr' (he ▸ hr)
        rw [setRoot_rootVer_ne _ _ hne, addNode_rootVer]
        exact b.roots r' hr'
      · exact (addNode_facts T _ _ ty).trans b.facts

theorem headerBases_based {h : HeaderInfo} {st : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts) :
    Based h st (headerBases st h) := by
  rw [headerBases_eq]
  have b0 : Based h st st := ⟨fun _ _ hn => hn, fun _ hx => Or.inl hx, fun _ _ => rfl, rfl⟩
  have b1 : Based h st (h.overlayRoots.foldl (versionStep st h) st) :=
    foldl_inv (Based h st) _ (fun _ _ hr b => versionStep_based ok.apart b hr) _ b0
  exact b1.inputs (withInputs_spec (σ.int 64 false) h.indices _).1 fun _ hx => hx

theorem versionStep_names {h : HeaderInfo} {st0 T : State σ} {r x : String}
    (hx : (versionStep st0 h T r).has x = true) : T.has x = true ∨ x = versionName h r := by
  unfold versionStep at hx
  cases hv : T.rootVer r with
  | none =>
    rw [hv] at hx
    exact Or.inl hx
  | some ev =>
    rw [hv] at hx
    dsimp only at hx
    cases ht : T.tyOf ev with
    | none =>
      rw [ht] at hx
      exact Or.inl hx
    | some ty =>
      rw [ht] at hx
      dsimp only at hx
      exact (addNode_new (st := T) hx).symm

/-- Each subscript of the header's own is a value of `u64` of its own. -/
theorem headerBases_index {h : HeaderInfo} {st : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts)
    {key : String} (hk : key ∈ h.indices) :
    (headerBases st h).node? key = some ⟨key, .val .own, σ.int 64 false⟩ := by
  rw [headerBases_eq]
  refine withInputs_own _ _ _ hk ?_
  have b1 : ∀ x, (h.overlayRoots.foldl (versionStep st h) st).has x = true →
      st.has x = true ∨ x ∈ h.overlayRoots.map (versionName h) :=
    foldl_inv (fun T : State σ => ∀ x, T.has x = true → st.has x = true ∨ x ∈ h.overlayRoots.map (versionName h)) _
      (fun _ r hr b x hx => by
        rcases versionStep_names hx with h1 | h1
        · exact b x h1
        · exact Or.inr (List.mem_map.2 ⟨r, hr, h1.symm⟩)) _ (fun _ hx => Or.inl hx)
  cases hh : (h.overlayRoots.foldl (versionStep st h) st).has key with
  | false => rfl
  | true =>
    rcases b1 key hh with h1 | h1
    · rw [(fresh_parts (ok.fresh key (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hk))))).1] at h1
      cases h1
    · obtain ⟨r, hr, he⟩ := List.mem_map.1 h1
      exact absurd (List.mem_map.2 ⟨r, List.mem_append_left _ hr, he⟩) (ok.apart.index key hk).1

/-! ### The summaries -/

theorem summaryStep_eq {st0 T : State σ} {h : HeaderInfo} {r : String} {ts : List HeaderLoc} {ty : σ.Ty}
    (ht : (T.rootVer r).bind T.tyOf = some ty) :
    summaryStep st0 h T (r, ts) =
      ((((withInputs ty (h.choiceNames r ts) T).addValue (h.summaryName r)
        (.summary (h.targets (headerBases st0 h) r ts)) ty).addNode (versionName h r)
          (.ver (.value (h.summaryName r))) ty).setRoot r (versionName h r)) := by
  show (match (T.rootVer r).bind T.tyOf with
    | some ty => ((((withInputs ty (h.choiceNames r ts) T).addValue (h.summaryName r)
        (.summary (h.targets (headerBases st0 h) r ts)) ty).addNode (versionName h r)
          (.ver (.value (h.summaryName r))) ty).setRoot r (versionName h r))
    | none => T) = _
  rw [ht]

/-- A type fact of a root's summary. -/
def SummaryFact (h : HeaderInfo) (r : String) (ty : σ.Ty) (f : Fact) : Prop :=
  f.cond = [] ∧ f.source = .type ∧ f.route = none ∧ f.stated ∈ typeFacts σ (h.summaryName r) ty

/-- A root's summary is a value node with the header's targets, its version one
that holds it, and the root has that version alone. -/
structure Summarized (st0 : State σ) (h : HeaderInfo) (U : State σ) (r : String) (ts : List HeaderLoc)
    (ty : σ.Ty) : Prop where
  value : U.node? (h.summaryName r) =
    some ⟨h.summaryName r, .val (.summary (h.targets (headerBases st0 h) r ts)), ty⟩
  version : U.node? (versionName h r) = some ⟨versionName h r, .ver (.value (h.summaryName r)), ty⟩
  root : ∀ rv ∈ U.roots, rv.1 = r → rv.2 = versionName h r

/-- What one step of `headerSummaries` does. -/
structure Stepped (st0 : State σ) (h : HeaderInfo) (T U : State σ) (r : String) (ts : List HeaderLoc)
    (ty : σ.Ty) : Prop where
  kept : NodesKept T U
  names : ∀ x, U.has x = true → T.has x = true ∨ x ∈ h.choiceNames r ts ∨ x = h.summaryName r ∨
    x = versionName h r
  choices : ∀ x ∈ h.choiceNames r ts, U.has x = true ∧ (T.has x = false → U.node? x = some ⟨x, .val .own, ty⟩)
  done : Summarized st0 h U r ts ty
  roots : ∀ rv ∈ U.roots, rv ∈ T.roots ∨ rv.1 = r
  others : ∀ r', r' ≠ r → U.rootVer r' = T.rootVer r'
  facts : ∀ f ∈ U.facts, f ∈ T.facts ∨ SummaryFact h r ty f

theorem summaryStep_spec {st0 T : State σ} {h : HeaderInfo} {r : String} {ts : List HeaderLoc} {ty : σ.Ty}
    (ap : Apart h) (hp : (r, ts) ∈ h.summaries) (ht : (T.rootVer r).bind T.tyOf = some ty)
    (hs : T.has (h.summaryName r) = false) (hv : T.has (versionName h r) = false) :
    Stepped st0 h T (summaryStep st0 h T (r, ts)) r ts ty := by
  rw [summaryStep_eq ht]
  have own := fun x hx hf => withInputs_own ty (h.choiceNames r ts) T (x := x) hx hf
  obtain ⟨i, a⟩ := withInputs_spec ty (h.choiceNames r ts) T
  generalize withInputs ty (h.choiceNames r ts) T = A at i a own ⊢
  have hsA : A.has (h.summaryName r) = false := by
    cases hh : A.has (h.summaryName r) with
    | false => rfl
    | true =>
      rcases i.names _ hh with h1 | h1
      · rw [hs] at h1
        cases h1
      · exact absurd (summary_mem hp) (ap.capture _ (capture_mem hp h1)).2
  have hvB : (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).has (versionName h r) = false := by
    cases hh : (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).has (versionName h r) with
    | false => rfl
    | true =>
      rcases addValue_has hh with h1 | h1
      · exact absurd (h1 ▸ summary_mem hp) (ap.version _ (version_mem hp))
      · rcases i.names _ h1 with h2 | h2
        · rw [hv] at h2
          cases h2
        · exact absurd (version_mem hp) (ap.capture _ (capture_mem hp h2)).1
  have kB : NodesKept A (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty) := by
    intro x n hn
    have hne : x ≠ h.summaryName r := by
      intro he
      rw [← he, has_of_node? hn] at hsA
      cases hsA
    rw [addValue_node?_ne A _ _ ty hne]
    exact hn
  have nB : (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).node? (h.summaryName r) =
      some ⟨h.summaryName r, .val (.summary (h.targets (headerBases st0 h) r ts)), ty⟩ := by
    unfold State.node?
    rw [addValue_nodes]
    exact addNode_node?_self A _ _ ty hsA
  have fB : ∀ f ∈ (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).facts, f ∈ T.facts ∨ SummaryFact h r ty f := by
    intro f hf
    rcases addValue_facts_mem A _ _ ty hf with h1 | h1
    · rw [i.facts] at h1
      exact Or.inl h1
    · exact Or.inr h1
  have rB : (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).roots = T.roots :=
    (addValue_roots A _ _ ty).trans i.roots
  have wB : ∀ x, (A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty).has x = true →
      T.has x = true ∨ x ∈ h.choiceNames r ts ∨ x = h.summaryName r := by
    intro x hx
    rcases addValue_has hx with h1 | h1
    · exact Or.inr (Or.inr h1)
    · rcases i.names x h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
  generalize A.addValue (h.summaryName r) (.summary (h.targets (headerBases st0 h) r ts)) ty = B at hvB kB nB fB rB wB ⊢
  have kC := addNode_kept B (versionName h r) (.ver (.value (h.summaryName r))) ty
  refine ⟨fun x n hn => kC x n (kB x n (i.kept x n hn)), fun x hx => ?_, fun x hx => ?_,
    ⟨kC _ _ nB, addNode_node?_self B _ _ ty hvB, fun rv hrv he => ?_⟩, fun rv hrv => ?_, fun r' hr' => ?_,
    fun f hf => ?_⟩
  · rcases addNode_new (st := B) hx with h1 | h1
    · exact Or.inr (Or.inr (Or.inr h1))
    · rcases wB x h1 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
  · exact ⟨kC.has (kB.has (a x hx)), fun hf => kC _ _ (kB _ _ (own x hx hf))⟩
  · rcases List.mem_cons.1 hrv with h1 | h1
    · rw [h1]
    · have h2 := (List.mem_filter.1 h1).2
      rw [he] at h2
      simp at h2
  · rcases List.mem_cons.1 hrv with h1 | h1
    · exact Or.inr (by rw [h1])
    · have h2 := (List.mem_filter.1 h1).1
      rw [addNode_roots, rB] at h2
      exact Or.inl h2
  · rw [setRoot_rootVer_ne _ _ hr', addNode_rootVer]
    exact rootVer_of_roots rB r'
  · rw [setRoot_facts, addNode_facts] at hf
    exact fB f hf

/-- What the fold of `headerSummaries` over some of the summaries does. -/
structure Folded (st0 : State σ) (h : HeaderInfo) (l : List (String × List HeaderLoc)) (T U : State σ) : Prop where
  kept : NodesKept T U
  names : ∀ x, U.has x = true → T.has x = true ∨ x ∈ captureNames h ∨ x ∈ summaryNames h ∨ x ∈ versionNames h
  roots : ∀ rv ∈ U.roots, rv ∈ T.roots ∨ rv.1 ∈ l.map (·.1)
  others : ∀ r', r' ∉ l.map (·.1) → U.rootVer r' = T.rootVer r'
  done : ∀ r ts, (r, ts) ∈ l → (∀ x ∈ h.choiceNames r ts, U.has x = true) ∧
    ∃ ty, st0.versionType r [] = some ty ∧ Summarized st0 h U r ts ty
  own : (l.flatMap fun p => h.choiceNames p.1 p.2).Nodup → ∀ r ts, (r, ts) ∈ l → ∀ x ∈ h.choiceNames r ts,
    T.has x = false → ∀ ty, st0.versionType r [] = some ty → U.node? x = some ⟨x, .val .own, ty⟩
  facts : ∀ f ∈ U.facts, f ∈ T.facts ∨ ∃ r ts ty, (r, ts) ∈ l ∧ st0.versionType r [] = some ty ∧
    SummaryFact h r ty f

theorem summarySteps_folded {st0 : State σ} {h : HeaderInfo} (ap : Apart h) :
    ∀ (l : List (String × List HeaderLoc)) (T : State σ), (l.map (·.1)).Nodup → (∀ p ∈ l, p ∈ h.summaries) →
      (∀ p ∈ l, (∃ ty, st0.versionType p.1 [] = some ty ∧ (T.rootVer p.1).bind T.tyOf = some ty) ∧
        T.has (h.summaryName p.1) = false ∧ T.has (versionName h p.1) = false) →
      Folded st0 h l T (l.foldl (summaryStep st0 h) T)
  | [], T, _, _, _ => ⟨fun _ _ hn => hn, fun _ hx => Or.inl hx, fun _ hr => Or.inl hr,
      fun _ _ => rfl, fun _ _ hp => absurd hp List.not_mem_nil, fun _ _ _ hp => absurd hp List.not_mem_nil, fun _ hf => Or.inl hf⟩
  | (r, ts) :: l, T, hd, hm, hl => by
    rw [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hd
    have hp := hm (r, ts) List.mem_cons_self
    obtain ⟨⟨ty, h0, ht⟩, hs, hv⟩ := hl (r, ts) List.mem_cons_self
    have s := summaryStep_spec (st0 := st0) (ts := ts) ap hp ht hs hv
    generalize summaryStep st0 h T (r, ts) = V at s ⊢
    have hnext : ∀ p ∈ l, (∃ ty, st0.versionType p.1 [] = some ty ∧ (V.rootVer p.1).bind V.tyOf = some ty) ∧
        V.has (h.summaryName p.1) = false ∧ V.has (versionName h p.1) = false := by
      intro p hpl
      obtain ⟨r', ts'⟩ := p
      have hp' := hm (r', ts') (List.mem_cons_of_mem _ hpl)
      obtain ⟨⟨ty', h1, h2⟩, h3, h4⟩ := hl (r', ts') (List.mem_cons_of_mem _ hpl)
      dsimp only at h1 h2 h3 h4 ⊢
      have hne : r' ≠ r := fun he => hd.1 (he ▸ List.mem_map.2 ⟨(r', ts'), hpl, rfl⟩)
      refine ⟨⟨ty', h1, ?_⟩, ?_, ?_⟩
      · rw [s.others r' hne]
        cases hr : T.rootVer r' with
        | none =>
          rw [hr] at h2
          cases h2
        | some ver =>
          rw [hr] at h2
          exact s.kept.tyOf ty' h2
      · cases hh : V.has (h.summaryName r') with
        | false => rfl
        | true =>
          rcases s.names _ hh with h5 | h5 | h5 | h5
          · rw [h3] at h5
            cases h5
          · exact absurd (summary_mem hp') (ap.capture _ (capture_mem hp h5)).2
          · exact absurd (summaryName_inj h h5) hne
          · exact absurd (h5 ▸ summary_mem hp') (ap.version _ (version_mem hp))
      · cases hh : V.has (versionName h r') with
        | false => rfl
        | true =>
          rcases s.names _ hh with h5 | h5 | h5 | h5
          · rw [h4] at h5
            cases h5
          · exact absurd (version_mem hp') (ap.capture _ (capture_mem hp h5)).1
          · exact absurd (h5 ▸ summary_mem hp) (ap.version _ (version_mem hp'))
          · exact absurd (versionName_inj h h5) hne
    have ih := summarySteps_folded ap l V hd.2 (fun p hp => hm p (List.mem_cons_of_mem _ hp)) hnext
    refine ⟨fun x n hn => ih.kept x n (s.kept x n hn), fun x hx => ?_, fun rv hr => ?_, fun r' hr' =>
        (ih.others r' fun h1 => hr' (List.mem_cons_of_mem _ h1)).trans
          (s.others r' fun h1 => hr' (h1 ▸ List.mem_cons_self)), fun r' ts' hp' => ?_,
      fun hn r' ts' hp' x hx hf ty' hty' => ?_, fun f hf => ?_⟩
    · rcases ih.names x hx with h1 | h1
      · rcases s.names x h1 with h2 | h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl (capture_mem hp h2))
        · exact Or.inr (Or.inr (Or.inl (h2 ▸ summary_mem hp)))
        · exact Or.inr (Or.inr (Or.inr (h2 ▸ version_mem hp)))
      · exact Or.inr h1
    · rcases ih.roots rv hr with h1 | h1
      · rcases s.roots rv h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (h2 ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rcases List.mem_cons.1 hp' with he | hp'
      · cases he
        refine ⟨fun x hx => ih.kept.has (s.choices x hx).1, ty, h0,
          ih.kept _ _ s.done.value, ih.kept _ _ s.done.version, fun rv hr he => ?_⟩
        rcases ih.roots rv hr with h1 | h1
        · exact s.done.root rv h1 he
        · exact absurd (he ▸ h1) hd.1
      · exact ih.done r' ts' hp'
    · rw [List.flatMap_cons] at hn
      obtain ⟨_, hn, hd'⟩ := List.nodup_append.1 hn
      rcases List.mem_cons.1 hp' with he | hp'
      · cases he
        rw [h0] at hty'
        cases hty'
        exact ih.kept _ _ ((s.choices x hx).2 hf)
      · refine ih.own hn r' ts' hp' x hx ?_ ty' hty'
        have hc := capture_mem (hm (r', ts') (List.mem_cons_of_mem _ hp')) hx
        cases hh : V.has x with
        | false => rfl
        | true =>
          rcases s.names _ hh with h5 | h5 | h5 | h5
          · rw [hf] at h5
            cases h5
          · exact absurd rfl (hd' x h5 x (List.mem_flatMap.2 ⟨(r', ts'), hp', hx⟩))
          · exact absurd (h5 ▸ summary_mem hp) (ap.capture _ hc).2
          · exact absurd (h5 ▸ version_mem hp) (ap.capture _ hc).1
    · rcases ih.facts f hf with h1 | h1
      · rcases s.facts f h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨r, ts, ty, List.mem_cons_self, h0, h2⟩
      · obtain ⟨r', ts', ty', h2, h3⟩ := h1
        exact Or.inr ⟨r', ts', ty', List.mem_cons_of_mem _ h2, h3⟩

/-- The type `versionType` gives a root is its version's. -/
theorem version_of_type {st : State σ} {r : String} {ty : σ.Ty} (h : st.versionType r [] = some ty) :
    ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty := by
  unfold State.versionType at h
  cases hr : st.rootVer r with
  | none =>
    rw [hr] at h
    cases h
  | some ver =>
    refine ⟨ver, rfl, ?_⟩
    rw [hr, Option.bind_some] at h
    unfold State.tyOf
    cases hn : st.node? ver with
    | none =>
      rw [hn] at h
      cases h
    | some n =>
      rw [hn] at h
      obtain ⟨nm, kind, t⟩ := n
      cases kind with
      | val _ => cases h
      | ver _ => exact h

/-- What the state of a header's versions and summaries holds. -/
structure Shape (h : HeaderInfo) (st0 U : State σ) : Prop where
  inputs : ∀ r ts, (r, ts) ∈ h.summaries → ∀ key ∈ h.summaryName r :: h.choiceNames r ts, U.has key = true
  entry : ∀ x, U.has (entryVerName x) = true → st0.has (entryVerName x) = true
  done : ∀ r ts, (r, ts) ∈ h.summaries → ∃ ty, st0.versionType r [] = some ty ∧
    Summarized st0 h U r ts ty
  choices : ∀ r ts, (r, ts) ∈ h.summaries → ∀ x ∈ h.choiceNames r ts, ∀ ty, st0.versionType r [] = some ty →
    U.node? x = some ⟨x, .val .own, ty⟩
  indices : ∀ x ∈ h.indices, U.node? x = some ⟨x, .val .own, σ.int 64 false⟩
  bases : NodesKept (headerBases st0 h) U
  others : ∀ r, r ∉ h.summaries.map (·.1) → U.rootVer r = (headerBases st0 h).rootVer r
  summarized : ∀ r ∈ h.summaries.map (·.1), (headerBases st0 h).rootVer r = st0.rootVer r
  facts : ∀ f ∈ U.facts, f ∈ st0.facts ∨ ∃ r ts ty, (r, ts) ∈ h.summaries ∧ st0.versionType r [] = some ty ∧
    SummaryFact h r ty f

theorem summariesShape {h : HeaderInfo} {st : State σ} {nexts : List (State σ)} (ok : HeaderFormed h st nexts) :
    Shape h st (headerSummaries st h) := by
  have ap := ok.apart
  have b := headerBases_based ok
  have hnew : ∀ x, st.fresh x = true → x ∉ h.overlayRoots.map (versionName h) → x ∉ h.indices →
      (headerBases st h).has x = false := by
    intro x h1 h2 h3
    cases hh : (headerBases st h).has x with
    | false => rfl
    | true =>
      rcases b.names x hh with h5 | h5 | h5
      · rw [(fresh_parts h1).1] at h5
        cases h5
      · exact absurd h5 h2
      · exact absurd h5 h3
  have f := summarySteps_folded ap h.summaries (headerBases st h) ap.roots (fun _ hp => hp) (by
    intro p hp
    obtain ⟨r, ts⟩ := p
    have hr : r ∈ h.summaries.map (·.1) := List.mem_map.2 ⟨(r, ts), hp, rfl⟩
    have hv := version_mem hp
    have hs := summary_mem hp
    refine ⟨?_, hnew _ (ok.fresh _ (List.mem_append_right _ hs)) (fun hx => ?_) (fun hx => (ap.index _ hx).2.2 hs),
      hnew _ (ok.fresh _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv))))
        (fun hx => ?_) (fun hx => (ap.index _ hx).1 hv)⟩
    · obtain ⟨ty, hty⟩ := (ok.typed r ts hp).1
      obtain ⟨ver, h1, h2⟩ := version_of_type hty
      refine ⟨ty, hty, ?_⟩
      rw [b.roots r hr, h1]
      exact b.kept.tyOf ty h2
    · obtain ⟨r', hr', he⟩ := List.mem_map.1 hx
      exact ap.version _ (List.mem_map.2 ⟨r', List.mem_append_left _ hr', he⟩) hs
    · obtain ⟨r', hr', he⟩ := List.mem_map.1 hx
      have e : r' = r := versionName_inj h he
      exact ap.overlay r hr (e ▸ hr'))
  rw [← headerSummaries_eq] at f
  refine ⟨fun r ts hp key hk => ?_, fun x hx => ?_, fun r ts hp => (f.done r ts hp).2,
    fun r ts hp x hx => f.own (List.nodup_append.1 (List.nodup_append.1 ok.nodup).1).2.1 r ts hp x hx (hnew x
      (ok.fresh _ (List.mem_append_left _ (List.mem_append_right _ (capture_mem hp hx)))) (fun hv => ?_)
      fun hi => (ap.index _ hi).2.1 (capture_mem hp hx)),
    fun x hx => f.kept _ _ (headerBases_index ok hx), f.kept, f.others, b.roots, fun g hg => ?_⟩
  · rcases List.mem_cons.1 hk with hk | hk
    · obtain ⟨_, _, hd⟩ := (f.done r ts hp).2
      rw [hk]
      exact has_of_node? hd.value
    · exact (f.done r ts hp).1 key hk
  · have made : ∀ y ∈ versionNames h ++ h.indices ++ captureNames h ++ summaryNames h, y ≠ entryVerName x :=
      fun y hy => ne_entry_of_made (fresh_parts (ok.fresh y hy)).2.2.1 x
    rcases f.names _ hx with h1 | h1 | h1 | h1
    · rcases b.names _ h1 with h2 | h2 | h2
      · exact h2
      · obtain ⟨r', hr', he⟩ := List.mem_map.1 h2
        exact absurd rfl (made _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨r', List.mem_append_left _ hr', he⟩)))))
      · exact absurd rfl (made _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))))
    · exact absurd rfl (made _ (List.mem_append_left _ (List.mem_append_right _ h1)))
    · exact absurd rfl (made _ (List.mem_append_right _ h1))
    · exact absurd rfl (made _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))))
  · obtain ⟨r', hr', he⟩ := List.mem_map.1 hv
    exact (ap.capture _ (capture_mem hp hx)).1 (List.mem_map.2 ⟨r', List.mem_append_left _ hr', he⟩)
  · rcases f.facts g hg with h1 | h1
    · rw [b.facts] at h1
      exact Or.inl h1
    · exact Or.inr h1

/-! ## The valuation of an arrival -/

/-- The summaries' own values are supplied under their names and their
inputs' names. -/
theorem withSummaries_supply (h : HeaderInfo) (input : State σ) (a : ArrivalAt σ) (v : SValuation) :
    ∃ L, h.withSummaries input a v = v.supply L ∧ ∀ y ∈ L, y.1 ∈ captureNames h ++ summaryNames h := by
  refine ⟨_, rfl, fun y hy => ?_⟩
  obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨r, ts⟩ := p
  dsimp only at hy
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy]
    exact List.mem_append_right _ (summary_mem hp)
  refine List.mem_append_left _ ?_
  obtain ⟨l, hl, he⟩ := List.mem_map.1 hy
  rw [← he]
  exact capture_mem hp (List.mem_map.2 ⟨l, hl, rfl⟩)

theorem rootValues_mem {h : HeaderInfo} {st : State σ} {a : ArrivalAt σ} {y : String × Option Held}
    (hy : y ∈ h.rootValues st a) : ∃ r ∈ h.overlayRoots, y = (versionName h r, rootContent st a r) := by
  unfold HeaderInfo.rootValues at hy
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.1 hy
  refine ⟨r, hr, ?_⟩
  replace he : (if (st.rootVer r).isNone then none else some (h.name ++ " " ++ r, rootContent st a r)) = some y := he
  split at he
  · cases he
  · exact (Option.some.inj he).symm

/-- The valuation of an arrival gives the header the arrival's inputs, and
each summary input the value the incoming state gives it. -/
theorem atArrival_inputs {h : HeaderInfo} {st input : State σ} {nexts : List (State σ)} {a : ArrivalAt σ}
    {v : SValuation} (ok : HeaderFormed h st nexts) (indices : String → Option Held) (ht : v.took = a.took)
    (hp : v.place = a.place) :
    HeaderInputs σ st h a v (h.atArrival st input a v indices) ∧
      ∀ r ts, (r, ts) ∈ h.summaries → ∀ key ∈ h.choiceNames r ts,
        (h.atArrival st input a v indices).own key = (h.withSummaries input a v).own key := by
  have ap := ok.apart
  obtain ⟨L, hL, hkL⟩ := withSummaries_supply h input a v
  have hw : h.atArrival st input a v indices =
      (h.withSummaries input a v).supply (h.rootValues st a ++ h.indices.map fun key => (key, indices key)) := rfl
  have hversion : ∀ r ∈ h.overlayRoots, versionName h r ∈ versionNames h :=
    fun r hr => List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩
  have hkR : ∀ y ∈ h.rootValues st a ++ h.indices.map (fun key => (key, indices key)),
      y.1 ∈ versionNames h ∨ y.1 ∈ h.indices := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨r, hr, he⟩ := rootValues_mem hy
      rw [he]
      exact Or.inl (hversion r hr)
    · obtain ⟨key, hk, he⟩ := List.mem_map.1 hy
      rw [← he]
      exact Or.inr hk
  have hold : ∀ n ∈ st.nodes, ∀ x ∈ versionNames h ++ h.indices ++ captureNames h ++ summaryNames h, x ≠ n.name := by
    intro n hn x hx he
    have h1 := (fresh_parts (ok.fresh x hx)).1
    rw [he, has_of_mem hn] at h1
    cases h1
  rw [hw]
  refine ⟨⟨fun n hn => ?_, ?_, ?_, fun x hx => ?_⟩, fun r ts hr key hk => ?_⟩
  · rw [evalAll_supply, hL, evalAll_supply]
    · intro m hm
      refine Bounds.lookup_none_of _ fun y hy => hold m hm y.1 ?_
      rcases List.mem_append.1 (hkL y hy) with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h1
    · intro m hm
      refine Bounds.lookup_none_of _ fun y hy => hold m hm y.1 (List.mem_append_left _ (List.mem_append_left _ ?_))
      rcases hkR y hy with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ h1
  · rw [hL]
    exact ht
  · rw [hL]
    exact hp
  · refine supply_own _ (lookup_agreed (List.mem_append_left _ hx) fun y hy he => ?_)
    obtain ⟨r, hr, hxr⟩ := rootValues_mem hx
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨r', _, hyr⟩ := rootValues_mem hy
      rw [hxr, hyr] at he
      rw [hxr, hyr, versionName_inj h he]
    · obtain ⟨key, hk, hyk⟩ := List.mem_map.1 hy
      rw [← hyk, hxr] at he
      have e : key = versionName h r := he
      exact absurd (by rw [e]; exact hversion r hr) (ap.index key hk).1
  · have hc := capture_mem hr hk
    have hnone : (h.rootValues st a ++ h.indices.map fun key => (key, indices key)).lookup key = none := by
      refine Bounds.lookup_none_of _ fun y hy he => ?_
      rcases hkR y hy with h1 | h1
      · exact (ap.capture _ (he ▸ hc)).1 h1
      · exact (ap.index _ h1).2.1 (he ▸ hc)
    simp only [SValuation.supply, hnone, Option.getD_none]

/-! ## What an arrival gives a summarized root -/

theorem headerArrival_inputs {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    SummaryInputs σ entering input h v a := by
  cases ha <;> assumption

theorem headerArrival_source {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : HeaderArrival σ entering h nexts input a v) :
    input = entering ∨ input ∈ nexts := by
  cases ha
  · exact Or.inl rfl
  · exact Or.inr (by assumption)

/-- A summary holds the reference its root's place stores. -/
theorem summary_stored {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ts : List HeaderLoc} (hp : (r, ts) ∈ h.summaries) :
    ∃ p x, a.place r = some p ∧ a.store.get? p = some x ∧
      contentIn (evalAll σ w (headerSummaries st h)) (h.summaryName r) = some x := by
  unfold SummaryHolds summaryAgreement at hs
  have h1 := List.all_eq_true.1 hs (r, ts) hp
  dsimp only [Id.run, pure, bind] at h1
  cases hpl : a.place r with
  | none => simp [hpl] at h1
  | some p =>
    cases hst : a.store.get? p with
    | none => simp [hpl, hst] at h1
    | some x =>
      cases hty : (headerSummaries st h).tyOf (h.summaryName r) with
      | none => simp [hpl, hst, hty] at h1
      | some refTy =>
        cases hrf : σ.referent refTy with
        | none => simp [hpl, hst, hty, hrf] at h1
        | some ty =>
          cases hsame : sameHeld (some x) (contentIn (evalAll σ w (headerSummaries st h)) (h.summaryName r)) with
          | false => simp [hpl, hst, hty, hrf, hsame] at h1
          | true => exact ⟨p, x, rfl, hst, (sameHeld_eq hsame).symm⟩

/-- A root that is no formal's in a well-formed state is none in a state with
the same known formals. -/
theorem formal_none {st T : State σ} (w : WF st) (hk : T.known = st.known) {r : String}
    (h : st.formal? r = none) : T.formal? r = none := by
  have hl : st.known.lookup r = none := by
    unfold State.formal? at h
    split at h
    · next hc =>
      refine Bounds.lookup_none_of _ fun e he her => ?_
      have hu := (w.known e he).unnamed
      rw [her] at hu
      rw [hu, Bool.or_false, List.isEmpty_iff] at hc
      rw [hc] at he
      cases he
    · exact h
  unfold State.formal?
  split
  · rfl
  · rw [hk]
    exact hl

/-- The reference a summarized root's place stores is a value of its type. -/
theorem stored_typed {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v) {r : String}
    {ts : List HeaderLoc} (hp : (r, ts) ∈ h.summaries) {ty : σ.Ty} (hty : entering.versionType r [] = some ty)
    {p : Place} (hpl : a.place r = some p) {x : Held} (hx : a.store.get? p = some x) : typedHeld σ x ty = true := by
  obtain ⟨hl, hw, _, hf, _, harr⟩ := ha
  have ok := headerFormed_of hf
  obtain ⟨ver, hr, ht⟩ := version_of_type hty
  have hin : ∃ ver', input.rootVer r = some ver' ∧ input.tyOf ver' = some ty ∧ input.known = entering.known := by
    rcases headerArrival_source harr with he | hm
    · rw [he]
      exact ⟨ver, hr, ht, rfl⟩
    · obtain ⟨ver', t, t', h1, h2, h3, h4⟩ := ok.incoming input hm r ver (mem_of_lookup _ hr)
      rw [ht] at h2
      cases h2
      rw [← hl.same_ty ty t' h4] at h3
      exact ⟨ver', h1, h3, JoinStages.sameFormals_eq (ok.formals input hm)⟩
  obtain ⟨ver', h1, h2, h3⟩ := hin
  have hnone := formal_none (wellFormed_iff.1 hw) h3 (ok.typed r ts hp).2
  obtain ⟨p', hp', hag⟩ := (headerArrival_covers harr).2.2.2.1 (r, ver') (mem_of_lookup _ h1)
  dsimp only at hp' hag
  rw [hpl] at hp'
  cases hp'
  simp only [RootAgreement, hnone] at hag
  exact hag.2.1 x ty hx h2

/-- A summarized root's version at entry agrees with the entry store at every
arrival, as at the first. -/
theorem entry_agrees {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)} {input : State σ}
    {a : ArrivalAt σ} {v w : SValuation} (ha : ArrivesAtHeader σ entering h nexts input a v)
    (hk : KeepsInputs entering v w) {r : String} {ts : List HeaderLoc} (hp : (r, ts) ∈ h.summaries)
    {p : Place} (hpl : a.place r = some p) (he : entering.has (entryVerName r) = true) :
    a.entry.get? p = contentIn (evalAll σ w entering) (entryVerName r) ∧
      ∀ x ty, a.entry.get? p = some x → entering.tyOf (entryVerName r) = some ty → typedHeld σ x ty = true := by
  obtain ⟨_, _, _, hf, _, harr⟩ := ha
  have ok := headerFormed_of hf
  obtain ⟨⟨ty, hty⟩, hnone⟩ := ok.typed r ts hp
  obtain ⟨ver, hr, _⟩ := version_of_type hty
  obtain ⟨a0, v0, hc0, _, hk0, hplace, hentry, _⟩ := headerArrival_first harr
  obtain ⟨p', hp', hag⟩ := hc0.2.2.2.1 (r, ver) (mem_of_lookup _ hr)
  dsimp only at hp' hag
  rw [← hplace r (Or.inl ⟨ver, mem_of_lookup _ hr⟩), hpl] at hp'
  cases hp'
  simp only [RootAgreement, hnone] at hag
  obtain ⟨h1, h2⟩ := hag.2.2 he
  obtain ⟨n, hn, hne⟩ := node_of_has he
  have hc := (hk0 n hn).trans (hk n hn)
  rw [hne] at hc
  rw [hentry, ← hc]
  exact ⟨h1, h2⟩

end HeaderSummary

open HeaderSummary Extend Growing in
theorem summaryEvidence_at {σ : StateSetting} (hextends : HeaderExtends)
    {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a : ArrivalAt σ} {v : SValuation}
    (ha : ArrivesAtHeader σ entering h nexts input a v) (indices : String → Option Held)
    (hsum : SummaryHolds σ entering h (h.atArrival entering input a v indices) a) :
    let w := h.atArrival entering input a v indices
    HeaderInputs σ entering h a v w ∧ SummaryFrom σ entering input h v w a ∧ SummaryEvidence entering h a w := by
  dsimp only
  obtain ⟨hl, hw, _, hf, _, harr⟩ := id ha
  have ok := headerFormed_of hf
  have sh := summariesShape ok
  obtain ⟨hx, hw', _⟩ := hextends σ (fun _ _ => false) hl entering h nexts hw hf
  have hsub := hx.1.1
  have hc := headerArrival_covers harr
  obtain ⟨hinputs, hown⟩ := atArrival_inputs (input := input) ok indices hc.1 hc.2.1
  generalize h.atArrival entering input a v indices = w at hsum hinputs hown ⊢
  have content : ∀ r ts, (r, ts) ∈ h.summaries → ∀ ty, Summarized entering h (headerSummaries entering h) r ts ty →
      contentIn (evalAll σ w (headerSummaries entering h)) (versionName h r) =
        contentIn (evalAll σ w (headerSummaries entering h)) (h.summaryName r) := by
    intro r ts _ ty hd
    exact node_content hw' w (node?_mem hd.version).1
  refine ⟨hinputs, ⟨hsum, hown⟩, fun rv hrv hany => ?_, fun fact hm hnew => ?_⟩
  · obtain ⟨r, ver⟩ := rv
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.1 hany
    obtain ⟨r', ts⟩ := q
    have hr : r' = r := beq_iff_eq.1 hqr
    subst hr
    obtain ⟨ty, hty, hd⟩ := sh.done r' ts hq
    have hver : ver = versionName h r' := hd.root (r', ver) hrv rfl
    subst hver
    obtain ⟨p, x, hpl, hst, hcx⟩ := summary_stored hsum hq
    have hknown : (headerSummaries entering h).known = entering.known :=
      headerSummaries_keeps State.known addNode_known addFact_known (fun _ _ _ => rfl) entering h
    have hnone := formal_none (wellFormed_iff.1 hw) hknown (ok.typed r' ts hq).2
    refine ⟨p, hpl, ?_⟩
    simp only [RootAgreement, hnone]
    refine ⟨?_, fun y t hy ht => ?_, fun he => ?_⟩
    · rw [content r' ts hq ty hd, hcx]
      exact hst
    · rw [tyOf_of_node? hd.version] at ht
      cases ht
      exact stored_typed ha hq hty hpl hy
    · have he' := sh.entry r' he
      obtain ⟨n, hn, hne⟩ := node_of_has he'
      have hsame := content_sub w hw hw' hsub n hn
      have htype : (headerSummaries entering h).tyOf n.name = entering.tyOf n.name := by
        rw [tyOf_of_mem (wf_parts hw').1 (hsub n hn), tyOf_of_mem (wf_parts hw).1 hn]
      rw [hne] at hsame htype
      rw [hsame, htype]
      exact entry_agrees ha hinputs.1 hq hpl he'
  · rcases sh.facts fact hm with h1 | ⟨r, ts, ty, hp, hty, h2⟩
    · exact absurd h1 hnew
    · obtain ⟨ty', hty', hd⟩ := sh.done r ts hp
      rw [hty] at hty'
      cases hty'
      obtain ⟨_, x, _, _, hcx⟩ := summary_stored hsum hp
      exact typeFact_true hl hw' a (node?_mem hd.value).1 rfl (by
        show (contentIn (evalAll σ w (headerSummaries entering h)) (h.summaryName r)).isSome = true
        rw [hcx]
        rfl) h2.2.2.2

open HeaderSummary Extend Growing in
/-- STATE-5's summaries: at every arrival at a loop's header the summaries
hold the references stored there, and the facts they add hold. -/
theorem headerSummariesAgree_of (hextends : HeaderExtends) : HeaderSummariesAgree := by
  intro σ entering h nexts input a v ha
  obtain ⟨indices, hsum⟩ := headerArrival_inputs ha.2.2.2.2.2
  exact ⟨(summariesShape (headerFormed_of ha.2.2.2.1)).inputs, _,
    summaryEvidence_at hextends ha indices hsum⟩

end StateProof

theorem headerSummariesAgree : HeaderSummariesAgree := StateProof.headerSummariesAgree_of headerExtends

end Kernel
