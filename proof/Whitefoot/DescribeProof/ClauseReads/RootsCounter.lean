module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.DescribeProof.ClauseReads.RootsKept
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.Transfers

/-!
# A loop's counter after its header (part L8, #2028)

No body lists the read of a loop's counter by an invariant after the header:
the loop's own rule gives the counter its value there (`BinderHolds`,
`NextBinder`), and chapter 7 binds it later. So that value is found along the
run. The points after a header are invariant statements, and the way to them
makes no act (`Behind`, `counter_behind`), so each of their states has the
counter's name and root (`behind_names`), and each arrival there has the value
the header's arrival had (`counter_runs`).

`header_formed`, `header_made` and `invariant_made` give what formation and the
code's rules say of a header and of an invariant statement.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

open StateProof StateProof.Growing StateProof.HeaderBinder _root_.Kernel.DescribeProof.Formed

/-! ## The points after a header -/

/-- The points of a loop's header and of the invariant statements after it, to
which the code goes on without an act. -/
inductive Behind {σ : StateSetting} (c : SrcCode σ) (H : SPt) : SPt → Prop
  | header : Behind c H H
  | invariant (y p : SPt) (inv : LocalInvariant) (site : String) : SymCode.into c y = .invariant p [] inv site →
      Behind c H p → Behind c H y

/-- What the code makes at such a point: the header's rule, or that of an
invariant statement whose input is such a point. -/
theorem Behind.into {σ : StateSetting} {c : SrcCode σ} {H p : SPt} (h : Behind c H p) :
    p = H ∨ ∃ p0 inv site, SymCode.into c p = .invariant p0 [] inv site ∧ Behind c H p0 := by
  cases h with
  | header => exact .inl rfl
  | invariant _ p0 inv site into behind => exact .inr ⟨p0, inv, site, into, behind⟩

/-- A walk that starts after a header without an act passes such points. -/
theorem chain_behind {σ : StateSetting} {c : SrcCode σ} (keys : (c.table.map (·.1)).Nodup) (f : SourceFn)
    (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) {H : SPt} :
    ∀ (passed : List Passed) (start : SPt) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label (start, []) passed j pts).1, x ∈ c.table) → Behind c H start →
      ∀ x ∈ (passChain f inv base label (start, []) passed j pts).1,
        x ∈ pts ∨ ∃ p i site, x.2 = .invariant p [] i site ∧ Behind c H p
  | [], _, _, _, _, _, x, h => .inl (by simpa [passChain] using h)
  | .header _ :: _, _, _, _, _, _, x, h => .inl (by simpa [passChain] using h)
  | .invariant ipos :: rest, start, j, pts, whole, behind, x, h => by
    cases found : inv ipos with
    | none =>
      have step : passChain f inv base label (start, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label (start, []) rest (j + 1) pts := by
        simp only [passChain, found]
      rw [step] at h whole
      exact chain_behind keys f inv base label rest start (j + 1) pts whole behind x h
    | some i =>
      have step : passChain f inv base label (start, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, []) rest (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" },
              .invariant start [] i s!"invariant {ipos}")]) := by
        rw [passChain]
        simp only [found]
        rfl
      rw [step] at h whole
      have there : (({ base with tag := s!"{label} invariant {j}" } : SPt),
          (.invariant start [] i s!"invariant {ipos}" : Into σ SPt)) ∈
          (passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, []) rest (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" },
              .invariant start [] i s!"invariant {ipos}")])).1 := by
        obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, []) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" }, .invariant start [] i s!"invariant {ipos}")])
        rw [list]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      have into := into_entry keys (whole _ there)
      rcases chain_behind keys f inv base label rest _ (j + 1) _ whole (.invariant _ start i _ into behind) x h with
        h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · cases List.mem_singleton.1 h
          exact .inr ⟨start, i, _, rfl, behind⟩
      · exact .inr h

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- An invariant statement of a header's part is after the header, and the code
comes there without an act. -/
theorem counter_behind (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {settled : List (SPt × HeaderInfo)} {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry f = some sig)
    (table : (partOf R src f).table = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table)
    {q : SPos} {part : HeaderPart (R.setting src)} (hq : q ∈ fnLoops (R.params src) (R.stateParams src) (R.source src) f)
    (found : fnHeaderPart (R.params src) (R.stateParams src) (R.source src) f settled q = some part) {y p : SPt}
    {acts : List (Act (R.setting src))} {inv : LocalInvariant} {site : String}
    (mem : (y, .invariant p acts inv site) ∈ part.1) :
    acts = [] ∧ ∃ e eacts, SymCode.into (R.symbolic src) (headerPt f q) = .header e eacts part.2.2.1.2.1 ∧
      Behind (R.symbolic src) (headerPt f q) p := by
  have inTable : ∀ x ∈ part.1, x ∈ (R.symbolic src).table := by
    intro x hx
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    rw [table, buildFn_table _ _ _ f settled entry]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨part, List.mem_filterMap.2 ⟨q, hq, found⟩, hx⟩)))
  have keys := table_nodup R src reads
  obtain ⟨e0, _, _, rest, info, shape, _, _, own⟩ := headerPart_whole found
  have is : part.2.2.1.2.1 = info := by rw [own]
  rw [is]
  rw [shape] at mem inTable
  have into := into_entry keys (inTable _ (List.mem_append_left _ List.mem_cons_self))
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_cons.1 mem with same | mem
    · cases same
    · rcases chain_behind keys f ((R.stateParams src).localInvariant f) (headerPt f q) "header" rest (headerPt f q) 0 []
        (fun x hx => inTable x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) .header _ mem with
        no | ⟨p', i, site', eq, behind⟩
      · cases no
      · cases eq
        exact ⟨rfl, _, _, into, behind⟩
  · cases List.mem_singleton.1 mem

/-! ## What the code's rules give -/

/-- A point whose rule is not the default is in the code's table. -/
theorem into_listed (reads : R.Reads src) {q : SPt} {i : Into (R.setting src) SPt}
    (into : SymCode.into (R.symbolic src) q = i) (other : i ≠ .step q []) : (q, i) ∈ (R.symbolic src).table := by
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | some x =>
    have mem := List.mem_of_find?_eq_some found
    have key : x.1 = q := by simpa using List.find?_some found
    have here : SymCode.into (R.symbolic src) q = x.2 := into_entry (table_nodup R src reads) (key ▸ mem)
    rw [← into, here, ← key]
    exact mem
  | none =>
    refine absurd (into.symm.trans ?_) other
    show (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _
    rw [found]
    rfl

/-- The code's order has each point of its table. -/
theorem listed_order (accepts : R.Accepts src) (reads : R.Reads src) {x : SPt × Into (R.setting src) SPt}
    (mem : x ∈ (R.symbolic src).table) : x.1 ∈ SymCode.order (R.symbolic src) := by
  have fed := table_fed R src accepts reads
  exact (topo_spec _ (table_nodup R src reads)).2.2.2 x mem fun d hd => fed x mem d hd

/-- What formation gives of a loop's header: the states its inputs give, `nexts`
those of further iterations, are formed for it, know the places of each name its
relations read, and read the same roots by those names; and the header lists what
those of further iterations write. -/
theorem header_formed {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {q e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est) :
    ∃ nexts : List (State (R.setting src)),
      (∀ p acts st, (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → R.stateAt src p = some st →
        st.applyAll acts ∈ nexts) ∧
      (est.applyAll eacts).WellFormed = true ∧ i.formedIn (est.applyAll eacts) nexts = true ∧
      (∀ s ∈ est.applyAll eacts :: nexts, s.namedPlacesKnown (i.stated.flatMap Stated.readNames) = true) ∧
      (∀ s ∈ nexts, s.namedPlacesKnown i.endpoints = true ∧
        ∀ y, (y ∈ i.endpoints ∨ y ∈ i.stated.flatMap Stated.readNames ∧ i.counted.map (·.name) ≠ some y) →
          s.names.lookup y = (est.applyAll eacts).names.lookup y) ∧
      i.keptByNexts (est.applyAll eacts) nexts = true := by
  have mem := into_listed h.reads into fun eq => by cases eq
  have formed := (acceptedCodeFormed R src h.accepts h.reads).2 q (listed_order h.accepts h.reads mem)
  have wfE := accepted_wellFormed R src h.accepts h.reads h.laws e est stateE
  unfold SymCode.formedAt at formed
  dsimp only at formed
  rw [into, Bool.and_eq_true] at formed
  obtain ⟨nexts, is⟩ : ∃ nexts, nexts = (SymCode.nextInputs (R.symbolic src) q).filterMap
      fun (x : SPt × List (Act (R.setting src))) =>
        (stateAt (R.symbolic src) (R.derives src) x.1).map (·.applyAll x.2) := ⟨_, rfl⟩
  have here : Into.formedIn (R.derives src) (stateAt (R.symbolic src) (R.derives src)) nexts (.header e eacts i) =
      true := by
    rw [is]
    exact formed.2
  have state' : stateAt (R.symbolic src) (R.derives src) e = some est := stateE
  simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  obtain ⟨⟨⟨acts, formedIn⟩, _⟩, ⟨⟨known, next⟩, _⟩, listed⟩ := here
  refine ⟨nexts, fun p acts st mem state => ?_,
    applyAll_wellFormed (transfersExtend (R.setting src) (R.derives src) h.laws).2.1 eacts est wfE acts, formedIn,
    fun s hs => List.all_eq_true.1 known s (List.mem_cons_of_mem _ hs), fun s hs => ?_, listed⟩
  · rw [is]
    refine List.mem_filterMap.2 ⟨(p, acts), mem, ?_⟩
    show (stateAt (R.symbolic src) (R.derives src) p).map _ = _
    rw [show stateAt (R.symbolic src) (R.derives src) p = some st from state]
    rfl
  · have one := List.all_eq_true.1 next s hs
    simp only [Bool.and_eq_true] at one
    refine ⟨one.1, fun y hy => ?_⟩
    have at' := List.all_eq_true.1 one.2 y
      (List.mem_append.2 (hy.imp_right fun ⟨m, apart⟩ => List.mem_filter.2 ⟨m, bne_iff_ne.2 apart⟩))
    exact beq_iff_eq.1 at'

/-- A header's state is what its rule gives of the state that enters the loop. -/
theorem header_made {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {q e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateS : R.stateAt src q = some S) :
    ∃ est, R.stateAt src e = some est ∧
      S = (header (R.setting src) (R.derives src) (est.applyAll eacts) i).readMeasures := by
  have made := FormsProof.state_made (acceptedCodeFormed R src h.accepts h.reads).1 stateS
  rw [into] at made
  simp only [transfer, transferRule] at made
  cases at' : stateAt (R.symbolic src) (R.derives src) e with
  | none =>
    rw [at'] at made
    cases made
  | some est =>
    rw [at'] at made
    exact ⟨est, at', (Option.some.inj made).symm⟩

/-- So is an invariant statement's, of the state its input gives. -/
theorem invariant_made {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {q p : SPt}
    {acts : List (Act (R.setting src))} {inv : LocalInvariant} {site : String} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (stateS : R.stateAt src q = some S) :
    ∃ st, R.stateAt src p = some st ∧
      S = ((st.applyAll acts).localInvariant (R.derives src) inv site).readMeasures := by
  have made := FormsProof.state_made (acceptedCodeFormed R src h.accepts h.reads).1 stateS
  rw [into] at made
  simp only [transfer, transferRule] at made
  cases at' : stateAt (R.symbolic src) (R.derives src) p with
  | none =>
    rw [at'] at made
    cases made
  | some st =>
    rw [at'] at made
    exact ⟨st, at', (Option.some.inj made).symm⟩

/-! ## The counter along a run -/

/-- After a header each state reads the counter's name at the counter's root. -/
theorem behind_names {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {H e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {b : Counted}
    (into : SymCode.into (R.symbolic src) H = .header e eacts i) (hb : i.counted = some b) {p : SPt}
    (behind : Behind (R.symbolic src) H p) : ∀ S, R.stateAt src p = some S →
      S.names.lookup b.name = some b.root ∧ (S.rootVer b.root).isSome = true := by
  induction behind with
  | header =>
    intro S state
    obtain ⟨est, stateE, rfl⟩ := header_made h.static into state
    obtain ⟨_, _, wfE, formedIn, _⟩ := header_formed h.static into stateE
    exact (header_keeps h.laws (R.derives src) wfE formedIn).2 b hb
  | invariant y p inv site at' _ ih =>
    intro S state
    obtain ⟨st, stateP, rfl⟩ := invariant_made h.static at' state
    have wf : st.WellFormed = true := accepted_wellFormed R src h.accepts h.reads h.laws p st stateP
    have quiet := invariant_quiet h.laws (R.derives src) (st := st.applyAll []) inv site wf
    rw [quiet.names, quiet.rootVer]
    exact ih st stateP

/-- At each arrival of a run at a header or after it the counter's root holds a
value: the lower endpoint's on entering the loop, the next one on a further
iteration, and the other sources leave it as it was. -/
theorem counter_runs {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received)
    (covered : StepStaysCovered) {H e : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo} {b : Counted}
    (into : SymCode.into (R.symbolic src) H = .header e eacts i) (hb : i.counted = some b) {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (run : R.Run src p a inputs) :
    Behind (R.symbolic src) H p →
      ∃ q v, a.place b.root = some q ∧ a.store.get? q = some (.owned v) := by
  have other : ∀ {q : SPt} {k : Into (R.setting src) SPt}, SymCode.into (R.symbolic src) q = k →
      (∀ p acts info, k ≠ .header p acts info) → (∀ p acts inv site, k ≠ .invariant p acts inv site) →
      ¬ Behind (R.symbolic src) H q := by
    intro q k is header invariant behind
    rcases behind.into with rfl | ⟨_, _, _, at', _⟩
    · exact header _ _ _ (is.symm.trans into)
    · exact invariant _ _ _ _ (is.symm.trans at')
  induction run with
  | entry p sig a is _ =>
    exact fun behind => absurd behind (other is (fun _ _ _ eq => by cases eq) fun _ _ _ _ eq => by cases eq)
  | step p q acts st a a' prior out is =>
    exact fun behind => absurd behind (other is (fun _ _ _ eq => by cases eq) fun _ _ _ _ eq => by cases eq)
  | join q j fork inputs n p acts st a a' prior out is =>
    exact fun behind => absurd behind (other is (fun _ _ _ eq => by cases eq) fun _ _ _ _ eq => by cases eq)
  | continuation q p a a1 a2 a' prior args out _ back =>
    cases back with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ is =>
      exact fun behind => absurd behind (other is (fun _ _ _ eq => by cases eq) fun _ _ _ _ eq => by cases eq)
  | headerEnter q p acts i' st a a' prior out is state run taken binds _ _ _ reads _ _ _ =>
    intro behind
    rcases behind.into with rfl | ⟨_, _, _, at', _⟩
    · obtain ⟨he, ha, hi⟩ := Into.header.inj (into.symm.trans is)
      subst he ha hi
      obtain ⟨nexts, _, _, formedIn, _⟩ := header_formed h.static into state
      have listed : (e, some st, eacts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
        have listed := listed_transfer (R.symbolic src) (R.derives src) (p := e) (acts := eacts)
          (.inl ⟨_, into_listed h.reads into (fun eq => by cases eq), List.mem_singleton.2 rfl⟩)
        rw [show (statesOf (R.symbolic src) (R.derives src)).lookup e = some st from state] at listed
        rw [List.append_nil]
        exact listed
      obtain ⟨_, _, v, _, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound listed state run taken
      obtain ⟨rl, ru, vl, vu, tl, ok⟩ := countedOk_of h.laws formedIn hb
      obtain ⟨pl, place, _, typed⟩ := plain_agrees covers (formal?_of_name ok.nameLower) ok.verLower
      have ends : i.endpoints = [b.lower, b.upper] := by
        unfold HeaderInfo.endpoints
        rw [hb]
        rfl
      have reads := reads v covers
      rw [ends] at reads
      have held := heldAt_of_readsHeld covers (constant_none_of_bindingsApart ok.apart) reads
      obtain ⟨x, there⟩ := heldAt_content held List.mem_cons_self ok.nameLower ok.verLower place
      obtain ⟨_, _, _, rfl⟩ := int_of_range ok.range (typed _ _ there ok.tyLower)
      obtain ⟨p', q', at_, from_, same⟩ := binds b hb
      have from_ : a'.place rl = some q' := by simpa [ok.nameLower] using from_
      obtain rfl := Option.some.inj (place.symm.trans from_)
      exact ⟨p', _, at_, same.trans there⟩
    · exact absurd (is.symm.trans at') fun eq => by cases eq
  | headerNext q p e' acts eacts' i' st est prev a a' last prior out is _ _ _ _ _ _ unwritten _ next _ _ _ _ _ _ _ =>
    intro behind
    rcases behind.into with rfl | ⟨_, _, _, at', _⟩
    · obtain ⟨he, ha, hi⟩ := Into.header.inj (into.symm.trans is)
      subst he ha hi
      obtain ⟨p0, bits, sg, z, at_, _, there, _⟩ := next b hb
      exact ⟨p0, _, (unwritten.1 b.root (Or.inr ⟨b, hb, rfl⟩)).trans at_, there⟩
    · exact absurd (is.symm.trans at') fun eq => by cases eq
  | invariant q p acts inv site st a a' prior out is state run taken _ _ _ ih =>
    intro behind
    rcases behind.into with rfl | ⟨_, _, _, at', before⟩
    · exact absurd (is.symm.trans into) fun eq => by cases eq
    · have same := at'.symm.trans is
      cases same
      cases taken
      exact ih before
  | others p a a' inputs run entry place took untouched ih =>
    intro behind
    obtain ⟨q, v, at_, there⟩ := ih behind
    obtain ⟨S, val, state, admits, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) p a inputs
      h.laws h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) run
    obtain ⟨name, root⟩ := behind_names h.static into hb behind S state
    obtain ⟨ver, root⟩ := Option.isSome_iff_exists.1 root
    have mem : q ∈ coverPlaces (R.setting src) S val a := by
      unfold coverPlaces
      refine List.mem_flatMap.2 ⟨(b.root, ver), _root_.Kernel.StateProof.mem_of_lookup _ root, ?_⟩
      dsimp only
      rw [formal?_of_name name, at_]
      exact List.mem_singleton.2 rfl
    have same := List.all_eq_true.1 (untouched S state val admits covers).1 q mem
    exact ⟨q, v, by rw [place]; exact at_, (sameHeld_eq same).symm.trans there⟩

end DescribeProof.RootsLive
end Kernel
