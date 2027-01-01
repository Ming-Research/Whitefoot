module

public import Whitefoot.DescribeProof.Forms.Routes
public import Whitefoot.DescribeProof.ClauseReads.RootsLive
public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.DescribeProof.VersionsKept

/-!
# The record keeps the edge a join took (part L8, #2020)

Each intermediate join selects a slot before its read. Reconstruct the
selected symbolic inputs from the path back to the source, and compare
their ordered updates with the machine record.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.Headers

open RootsLive _root_.Kernel.DescribeProof.Formed

/-! ## The joins of a function's code -/

section Function

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- A point some edges arrive at past no header has a step and no join, or a
join with an input for each edge. -/
theorem joined_join {chains : List (EdgeChain σ)} {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    (r.2.2 = none ∧ ∃ p acts, r.1.2 = .step p acts) ∨ ∃ (j : String) (fk : SPt) (es : List (SymEdge σ)),
      r.1.2 = .join j fk ((chains.filter fun (e, _, _, hdr) => e.dst == t && hdr.isNone).map (·.2.2.1)) ∧
        r.2.2 = some (t, j, es) := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact .inl ⟨rfl, _, _, rfl⟩
  · split at h
    · cases h
      exact .inr ⟨_, _, _, rfl, rfl⟩
    · cases h

end Function

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The run admits a valuation at the arrival, under which the state at the
point covers it. -/
def Valued (R : Reader) (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) : Prop :=
  ∃ st v, R.stateAt src p = some st ∧ inputs v ∧ CoversUnder (R.setting src) st a v

/-- Where a run admits a valuation after a transfer it admits one before it,
and the transfer takes the joins as they are, but for its own where it is into
one. -/
theorem step_back {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) (valued : Valued R src q b after) :
    Valued R src p a before ∧
      ((b.took = a.took ∧ ∀ j fk ins, SymCode.into (R.symbolic src) q ≠ .join j fk ins) ∨
        ∃ j fk ins i acts, SymCode.into (R.symbolic src) q = .join j fk ins ∧ ins[i]? = some (p, acts) ∧
          b.took = fun x => if x == j then some i else a.took x) := by
  obtain ⟨T, v, stateT, holds, covers⟩ := valued
  have code := acceptedCodeFormed R src h.accepts h.reads
  cases step with
  | step _ _ acts st _ _ _ _ into state taken =>
    have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
    have made := FormsProof.state_made code.1 stateT
    rw [into] at made
    simp only [transfer, transferRule, state', Option.map_some, Option.some.injEq] at made
    subst made
    have formed := code.2 q (states_fed (R.symbolic src) (R.derives src) q _ stateT).1
    unfold SymCode.formedAt at formed
    dsimp only at formed
    rw [into, Bool.and_eq_true] at formed
    have formed := formed.2
    simp only [Into.formedIn, state', Option.map_some, Option.getD_some] at formed
    have wf := FormsProof.acts_wellFormed h.laws (accepted_wellFormed R src h.accepts h.reads h.laws p st state) formed
    obtain ⟨⟨v0, holds0, covers0⟩, _, took, _⟩ :=
      FormsProof.acts_back taken ⟨v, holds, FormsProof.covers_down h.laws wf covers⟩
    exact ⟨⟨st, v0, state, holds0, covers0⟩, .inl ⟨took, fun _ _ _ eq => by rw [into] at eq; cases eq⟩⟩
  | join _ j fork inputs i _ acts st _ a' _ out into input state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    obtain ⟨⟨v0, holds0, covers0⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨u, holds, covers⟩
    refine ⟨⟨st, v0, state, holds0, covers0⟩, .inr ⟨j, fork, inputs, i, acts, into, input, ?_⟩⟩
    show (fun x => if x == j then some i else a'.took x) = _
    rw [took]
  | headerEnter _ _ acts i st _ _ _ out into state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    obtain ⟨⟨v0, holds0, covers0⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨u, holds, covers⟩
    exact ⟨⟨st, v0, state, holds0, covers0⟩, .inl ⟨took, fun _ _ _ eq => by rw [into] at eq; cases eq⟩⟩
  | headerNext _ _ e acts eacts i st est _ _ _ out into next entering state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    obtain ⟨⟨v0, holds0, covers0⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨u, holds, covers⟩
    exact ⟨⟨st, v0, state, holds0, covers0⟩, .inl ⟨took, fun _ _ _ eq => by rw [into] at eq; cases eq⟩⟩
  | invariant _ _ acts inv site st _ _ _ out into state taken =>
    obtain ⟨u, holds, covers, _⟩ := holds
    obtain ⟨⟨v0, holds0, covers0⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨u, holds, covers⟩
    exact ⟨⟨st, v0, state, holds0, covers0⟩, .inl ⟨took, fun _ _ _ eq => by rw [into] at eq; cases eq⟩⟩

/-- Where the way of a step begins at the source of an edge or on its walk, the
activation stood last at the edge's source. -/
theorem left_at {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} {start : SPt}
    (from_ : R.StartsFrom src prior s f start) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (on : start = SPt.of e.src ∨ OnWalk e start) : R.lastPoint src prior s f = some e.src := by
  obtain ⟨_, fn, caller, _⟩ := edge_at _ _ _ g (live_edge he).1
  have zero : ∀ {t : SourcePt}, t.caller = none → tagClass (SPt.of t).tag = 0 := fun plain =>
    (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain plain)).trans tagClass_empty
  have own : start.fn = g.name := by
    rcases on with same | ⟨t, same, _⟩ <;> rw [same] <;> exact fn
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := h.reads.entry g hg
  have here : ∀ i, SymCode.into (R.symbolic src) start = i → i ≠ .step start [] →
      (start, i) ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).table := by
    intro i into other
    rw [← table]
    exact in_part h.reads hg (into_listed h.reads into other) own
  unfold Reader.StartsFrom at from_
  cases point : R.lastPoint src prior s f with
  | none =>
    rw [point] at from_
    obtain ⟨sg, into⟩ := from_
    have one := entry_class entry (here _ into fun eq => by cases eq)
    exfalso
    rcases on with same | on
    · rw [same, zero caller] at one
      cases one
    · rcases on.class with c' | c' <;> rw [one] at c' <;> cases c'
  | some l =>
    rw [point] at from_
    obtain ⟨made, earlier, g', left, is⟩ := last_left ex point
    have plain : l.caller = none := is ▸ Others.ready_plain (h.earlier ex left.1) left.2.1
    have same : SPt.of l = SPt.of e.src ∨ OnWalk e (SPt.of l) → l = e.src := by
      intro at'
      have same := at'.resolve_right fun on => by
        rcases on.class with c' | c' <;> rw [zero plain] at c' <;> cases c'
      exact of_inj plain caller (congrArg SPt.fn same) same
    rcases from_ with begins | ⟨before, info, after, into⟩
    · rw [begins] at on
      rw [same on]
    · have mem := here _ into fun eq => by cases eq
      have walk := on.resolve_left fun same => continuation_class entry mem (by rw [same]; exact zero caller)
      rw [same (continuation_source entry he walk mem)]

open EdgeLayout SiteSteps

abbrev Taken := String → Option Nat

/-- Every set of visitors supporting a point of the prefix includes
an edge from the activation's actual previous statement. -/
def Seen (R : Reader) (src : SourceProgram) (l : Option SourcePt) (p : SPt) :=
  ∀ g ∈ (R.source src).fns, ∀ Q, Supports (R.params src) (R.stateParams src) (R.source src) g p Q →
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g, l = some e.src ∧ Q e

inductive Hop (R : Reader) (src : SourceProgram) (p : SPt) (a : Taken) (q : SPt) : Taken → Prop
  | step {acts} : SymCode.into (R.symbolic src) q = .step p acts → Hop R src p a q a
  | read {acts inv site} : SymCode.into (R.symbolic src) q = .invariant p acts inv site → Hop R src p a q a
  | enter {acts h} : SymCode.into (R.symbolic src) q = .header p acts h → Hop R src p a q a
  | next {e acts es h} : SymCode.into (R.symbolic src) q = .header e es h →
      (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → Hop R src p a q a
  | join {j fk ins} {i : Nat} {acts} : SymCode.into (R.symbolic src) q = .join j fk ins →
      ins[i]? = some (p, acts) → Hop R src p a q (fun x => if x == j then some i else a x)

inductive Past (R : Reader) (src : SourceProgram) (l : Option SourcePt) (init : Taken) : SPt → Taken → Prop
  | first {p : SPt} : (match l with
      | none => ∃ sig, SymCode.into (R.symbolic src) p = .entry sig
      | some t => p.tag = "" ∨ ∃ b info c, SymCode.into (R.symbolic src) p = .continuation (SPt.of t) b info c) →
      Past R src l init p init
  | more {p q a b} : Past R src l init p a → Seen R src l p → Hop R src p a q b → q.tag ≠ "" →
      Past R src l init q b

def Ended (R : Reader) (src : SourceProgram) (l : Option SourcePt) (init : Taken) (q : SPt) (b : Taken) :=
  ∃ p a, Past R src l init p a ∧ Seen R src l p ∧ Hop R src p a q b

theorem hop_back {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received)
    {p q a b before after} (step : SymStep (R.symbolic src) (R.derives src) p a before q b after)
    (valued : Valued R src q b after) : Valued R src p a before ∧ Hop R src p a.took q b.took := by
  obtain ⟨earlier, kind⟩ := step_back h step valued
  refine ⟨earlier, ?_⟩
  rcases kind with ⟨same, no⟩ | ⟨j, fk, ins, i, acts, into, slot, same⟩
  · rw [same]
    cases step with
    | step _ _ _ _ _ _ _ _ into _ _ => exact .step into
    | invariant _ _ _ _ _ _ _ _ _ _ into _ _ => exact .read into
    | headerEnter _ _ _ _ _ _ _ _ _ into _ _ => exact .enter into
    | headerNext _ _ _ _ _ _ _ _ _ _ _ _ into next _ _ _ => exact .next into next
    | join _ _ _ _ _ _ _ _ _ _ _ _ into _ _ _ => exact False.elim (no _ _ _ into)
  · rw [same]
    exact .join into slot

theorem way_last {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    {root : SPt} (from_ : R.StartsFrom src prior s f root) {initial inputs}
    {p z a b before after}
    (way : R.StepWay src (fun _ _ => True) p a before z b after) (plain : z.tag = "")
    (valued : Valued R src z b after)
    (chain : SymChain (R.symbolic src) (R.derives src) (fun q _ => q.tag ≠ "") root initial inputs p a before) :
    Valued R src p a before ∧ (Past R src (R.lastPoint src prior s f) initial.took p a.took →
      Ended R src (R.lastPoint src prior s f) initial.took z b.took) := by
  have seen : ∀ {p a before}, SymChain (R.symbolic src) (R.derives src) (fun q _ => q.tag ≠ "")
      root initial inputs p a before → Seen R src (R.lastPoint src prior s f) p := by
    intro p a before path g hg Q supported
    obtain ⟨e, he, on, ok⟩ := (way_back h.reads hg (fun _ _ tag => tag) path supported).some
    exact ⟨e, he, left_at h ex from_ hg he on, ok⟩
  induction way with
  | here _ _ _ tag _ => exact absurd plain tag
  | last p q a b before after step _ =>
    obtain ⟨va, hop⟩ := hop_back h.toStaticPremises step valued
    exact ⟨va, fun past => ⟨p, _, past, seen chain, hop⟩⟩
  | more p q r a b d before here after step _ tag _ ih =>
    obtain ⟨vb, finish⟩ := ih plain valued (chain.snoc step tag)
    obtain ⟨va, hop⟩ := hop_back h.toStaticPremises step vb
    exact ⟨va, fun past => finish (.more past (seen chain) hop tag)⟩

variable {l : Option SourcePt} {init t : Taken} {p q : SPt}

theorem Past.unroll (path : Past R src l init q t) (tag : q.tag ≠ "")
    (entry : ∀ sig, SymCode.into (R.symbolic src) q ≠ .entry sig)
    (cont : ∀ x b info c, SymCode.into (R.symbolic src) q ≠ .continuation x b info c) :
    Ended R src l init q t := by
  cases path with
  | first h =>
    cases l with
    | none => obtain ⟨s, eq⟩ := h; exact absurd eq (entry s)
    | some x =>
      rcases h with empty | ⟨_, _, _, eq⟩
      · exact absurd empty tag
      · exact absurd eq (cont _ _ _ _)
  | more past seen hop _ => exact ⟨_, _, past, seen, hop⟩

theorem Past.read (path : Past R src l init q t) (tag : q.tag ≠ "") {acts inv site}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) : Past R src l init p t := by
  obtain ⟨_, _, prev, _, hop⟩ := path.unroll tag (by rw [into]; intro _ h; cases h)
    (by rw [into]; intro _ _ _ _ h; cases h)
  cases hop with
  | next eq _ | join eq _ | step eq | enter eq => rw [into] at eq; cases eq
  | read eq => rw [into] at eq; cases eq; exact prev

theorem Past.join (path : Past R src l init q t) (tag : q.tag ≠ "") {j fk ins}
    (into : SymCode.into (R.symbolic src) q = .join j fk ins) :
    ∃ p a i acts, Past R src l init p a ∧ Seen R src l p ∧ ins[i]? = some (p, acts) ∧
      t = fun x => if x == j then some i else a x := by
  obtain ⟨_, _, prev, seen, hop⟩ := path.unroll tag (by rw [into]; intro _ h; cases h)
    (by rw [into]; intro _ _ _ _ h; cases h)
  cases hop with
  | next eq _ | step eq | enter eq | read eq => rw [into] at eq; cases eq
  | join eq slot => rw [into] at eq; cases eq; exact ⟨_, _, _, _, prev, seen, slot, rfl⟩

theorem Ended.step (path : Ended R src l init q t) {acts}
    (into : SymCode.into (R.symbolic src) q = .step p acts) : Past R src l init p t ∧ Seen R src l p := by
  obtain ⟨_, _, prev, seen, hop⟩ := path
  cases hop with
  | next eq _ | join eq _ | enter eq | read eq => rw [into] at eq; cases eq
  | step eq => rw [into] at eq; cases eq; exact ⟨prev, seen⟩

theorem Past.beginning (path : Past R src l init q t)
    (first : q.tag = "" ∨ (∃ sig, SymCode.into (R.symbolic src) q = .entry sig) ∨
      ∃ p b info c, SymCode.into (R.symbolic src) q = .continuation p b info c) : t = init := by
  cases path with
  | first => rfl
  | more _ _ hop tag =>
    rcases first with empty | ⟨_, into⟩ | ⟨_, _, _, _, into⟩
    · exact absurd empty tag
    all_goals
      cases hop with
      | next eq _ | join eq _ | step eq | enter eq | read eq => rw [into] at eq; cases eq

variable {g : SourceFn}

theorem rows_into (reads : R.Reads src) (hg : g ∈ (R.source src).fns) {x}
    (row : x ∈ fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) g) :
    SymCode.into (R.symbolic src) x.1 = x.2 := by
  apply into_entry (table_nodup R src reads)
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨_, entry, _⟩ := reads.entry g hg
  rw [symbolic_table]
  refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
  rw [table, buildFn_table _ _ _ g settled entry]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ row)))

theorem Seen.end_source (seen : Seen R src l p) (reads : R.Reads src) (hg : g ∈ (R.source src).fns)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (eq : p = (edgeEnd (R.params src) (R.stateParams src) (R.source src) g e).1) :
    ∃ u ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g, l = some u.src ∧ u.dst = e.dst ∧
      edgeEnd (R.params src) (R.stateParams src) (R.source src) g u =
        edgeEnd (R.params src) (R.stateParams src) (R.source src) g e := by
  obtain ⟨_, entry, _⟩ := reads.entry g hg
  subst p
  exact seen g hg _ (supports_end entry he)

theorem slot_support {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {sig} (entry : sp.entry g = some sig) {b} (hb : b ∈ fnReads prm sp source g) :
    let rs := fnReads prm sp source g
    Supports prm sp source g (readInput rs b).1 (fun u => ∃ a ∈ visits sp g u,
      a.key = b.key ∧ inputKey rs a = inputKey rs b) := by
  intro rs
  obtain ⟨e, he, visit⟩ := visit_origin hb
  have input : HasInput (chainOf g (sp.localInvariant g) e).2.2.1 (visits sp g e)
      (b.input.1, some b.key, b.input.2) := .inr ⟨b, visit, rfl⟩
  rcases input_shape entry he input with ⟨miss, on⟩ | ⟨v, hv, prev, _⟩
  · refine .inl ⟨e, he, ?_, b, visit, rfl, rfl⟩
    unfold readInput output
    rw [miss]
    exact on
  refine supports_input entry he input ?_
  rintro u hu _ z same (eq | ⟨a, ha, eq⟩)
  · cases eq
  obtain ⟨at', more⟩ := Prod.mk.inj eq
  have key := Option.some.inj (Prod.mk.inj more).1
  refine ⟨a, ha, key.symm, ?_⟩
  subst z
  unfold output at same
  rw [prev, Option.getD_some] at same
  unfold inputKey
  rw [prev]
  rcases input_shape entry hu (p := a.input.1) (k := some a.key) (acts := a.input.2)
      (.inr ⟨a, ha, rfl⟩) with ⟨miss, on⟩ | ⟨w, _, pre, _⟩
  · rw [miss, Option.getD_none] at same
    have three := read_class hv
    rw [← same] at three
    rcases on with h | h
    · rw [h, SPt.of_plain (live_at _ _ _ g hu).2.2, tagClass_empty] at three
      cases three
    · rw [h, show tagClass u.callPoint.tag = 2 from tagClass_call _] at three
      cases three
  · rw [pre, Option.getD_some] at same
    rw [pre, same]

theorem Seen.slot (seen : Seen R src l p) (reads : R.Reads src) (hg : g ∈ (R.source src).fns)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (left : l = some e.src) {a} (visit : a ∈ visits (R.stateParams src) g e)
    {i : Nat} {acts} :
    let rs := fnReads (R.params src) (R.stateParams src) (R.source src) g
    let reps := representatives rs (rs.filter (·.key == a.key))
    (reps.map (readInput rs))[i]? = some (p, acts) →
      (reps.map (inputKey rs)).findIdx? (· == inputKey rs a) = some i ∧ (p, acts) = readInput rs a := by
  intro rs reps slot
  obtain ⟨_, entry, _⟩ := reads.entry g hg
  rw [List.getElem?_map] at slot
  obtain ⟨b, at', eq⟩ := Option.map_eq_some_iff.mp slot
  have mem : b ∈ reps := List.mem_of_getElem? at'
  obtain ⟨_, _, chosen⟩ := List.mem_filterMap.mp mem
  have group : b ∈ rs.filter (·.key == a.key) := List.mem_of_find?_eq_some chosen
  obtain ⟨hb, k⟩ := List.mem_filter.mp group
  have key := beq_iff_eq.mp k
  have support := slot_support entry hb
  change Supports _ _ _ _ (readInput rs b).1 _ at support
  rw [eq] at support
  obtain ⟨u, hu, source, c, hc, ck, same⟩ := seen g hg _ support
  have dst := (visit_dst hc).symm.trans ((congrArg Prod.snd (ck.trans key)).trans (visit_dst visit))
  have srcEq := Option.some.inj (source.symm.trans left)
  have sameEdge := same_of_nodup_map (live_keys _ _ _ g) u hu e he
    (Prod.ext srcEq (one_edge _ _ _ g hu he srcEq dst))
  subst u
  have sameVisit := same_of_nodup_map (visit_keys _ g e) c hc a visit (ck.trans key)
  subst c
  refine ⟨find_index _ _ _ ?_ ?_, eq.symm.trans (input_agree entry hb (visit_mem he visit) same.symm)⟩
  · let group := rs.filter (·.key == a.key)
    have sub := representative_keys (inputKey rs)
      (fun k => group.find? (fun r => inputKey rs r == k))
      (fun k r h => beq_iff_eq.mp (List.find?_some (p := fun r => inputKey rs r == k) h))
      (group.map (inputKey rs)).eraseDups
    exact sub.nodup (nodup_erased _ _ (Nat.le_refl _))
  · rw [List.getElem?_map, at', Option.map_some, same]

set_option maxHeartbeats 800000 in
theorem Past.visit (reads : R.Reads src) (hg : g ∈ (R.source src).fns)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (left : l = some e.src) {a} (visit : a ∈ visits (R.stateParams src) g e) :
    let rs := fnReads (R.params src) (R.stateParams src) (R.source src) g
    let stages := fnStages (R.params src) (R.stateParams src) (R.source src) g
    Past R src l init (output rs a.point) t →
      ∃ before, Past R src l init (output rs a.input.1) before ∧
        t = edgeValuation before (events rs stages [a]) := by
  intro rs stages path
  obtain ⟨_, entry, _⟩ := reads.entry g hg
  have tagged : ∀ x ∈ fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) g, x.1.tag ≠ "" := by
    intro x hx empty
    obtain ⟨_, _, t, eq, tag⟩ := point_slot _ _ _ g hx
    rw [eq] at empty
    change t = "" at empty
    have k := chainTag_class tag
    rw [empty, tagClass_empty] at k
    omega
  have ha := visit_mem he visit
  obtain ⟨_, _, _, _, ⟨row, _, log⟩ | ⟨p, j, fk, ins, n, join, at', row, reps, _, log⟩⟩ := read_path_full entry ha
  · have into := rows_into reads hg row
    dsimp only [readInput] at into
    have earlier := path.read (tagged _ row) into
    exact ⟨t, earlier, by rw [log]; rfl⟩
  · have into := rows_into reads hg row
    have pick := rows_into reads hg join
    dsimp only at into pick
    have middle := path.read (tagged _ row) into
    obtain ⟨x, before, i, acts, earlier, seen, slot, took⟩ := middle.join (tagged _ join) pick
    rw [reps] at slot at'
    obtain ⟨chosen, pair⟩ := seen.slot reads hg he left visit slot
    have seen' : Seen R src l (readInput rs a).1 := by rw [← pair]; exact seen
    obtain ⟨chosen', _⟩ := seen'.slot reads hg he left visit at'
    have eq := Option.some.inj (chosen.symm.trans chosen')
    rw [show x = output rs a.input.1 from congrArg Prod.fst pair] at earlier
    exact ⟨before, earlier, by rw [log, ← eq]; exact took⟩

theorem Past.edge (reads : R.Reads src) (hg : g ∈ (R.source src).fns)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (left : l = some e.src) :
    let sp := R.stateParams src
    let rs := fnReads (R.params src) sp (R.source src) g
    let stages := fnStages (R.params src) sp (R.source src) g
    Past R src l init (edgeEnd (R.params src) sp (R.source src) g e).1 t →
      t = edgeValuation init (events rs stages (visits sp g e)) := by
  intro sp rs stages path
  let last := (chainOf g (sp.localInvariant g) e).2.2.1
  have walk : ∀ xs : List (EdgeLayout.Occurrence (R.setting src)), orderedReads last xs →
      (∀ a ∈ xs, a ∈ visits sp g e) → ∃ b, Past R src l init (output rs (nextInput last xs).1) b ∧
        t = edgeValuation b (events rs stages xs) := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => ⟨t, path, rfl⟩
    | cons a xs ih =>
      intro order mem
      obtain ⟨next, tail⟩ := order
      obtain ⟨mid, prev, rest⟩ := ih tail (fun r h => mem r (List.mem_cons_of_mem _ h))
      rw [next] at prev
      obtain ⟨before, earlier, took⟩ := Past.visit reads hg he left (mem a List.mem_cons_self) prev
      refine ⟨before, earlier, ?_⟩
      have log : events rs stages (a :: xs) = events rs stages [a] ++ events rs stages xs := by
        simp only [events, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [log, rest, took]
      unfold edgeValuation
      rw [List.foldl_append]
  obtain ⟨order, first⟩ := edge_order g (sp.localInvariant g) e
  obtain ⟨b, earlier, took⟩ := walk (visits sp g e) order (fun _ => id)
  change (nextInput last (visits sp g e)).1 = _ at first
  rw [first] at earlier
  have same : b = init := by
    cases called : e.call with
    | none =>
      simp only [called, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at earlier
      have plain := (live_at _ _ _ g he).2.2
      rw [output_untagged _ _ _ g (p := SPt.of e.src) (by rw [SPt.of_plain plain, tagClass_empty]; decide)] at earlier
      exact earlier.beginning (.inl (congrArg SPt.tag (SPt.of_plain plain)))
    | some c =>
      simp only [called, Option.isSome_some, ↓reduceIte] at earlier
      rw [output_untagged _ _ _ g (p := e.callPoint) (by
        rw [show tagClass e.callPoint.tag = 2 from tagClass_call _]; decide)] at earlier
      obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf g (sp.localInvariant g) e =
          (e, passChain g (sp.localInvariant g) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
            [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
        ⟨_, _, by unfold chainOf; rw [called]⟩
      let row := (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after)
      obtain ⟨_, list, _⟩ := passChain_facts g (sp.localInvariant g) (SPt.of e.src) s!"edge {e.k}"
        e.passed (e.callPoint, leaves) 0 [row]
      have mem : row ∈ fnPointsOnEdges (R.params src) sp (R.source src) g := by
        refine List.mem_filterMap.mpr ⟨row, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩, rfl⟩
        rw [shape, list]
        exact List.mem_append_left _ List.mem_cons_self
      exact earlier.beginning (.inr (.inr ⟨_, _, _, _, rows_into reads hg mem⟩))
  rw [same] at took
  exact took

/-- Entry and header invariants do not select inputs. -/
theorem Past.passChainBack (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (tag : ∀ n : Nat, s!"{label} invariant {n}" ≠ "") :
    ∀ passed j pts (p : SPt),
      (∀ y ∈ (passChain (σ := R.setting src) f inv base label (p, []) passed j pts).1,
        SymCode.into (R.symbolic src) y.1 = y.2) →
      Past R src l init (passChain f inv base label (p, []) passed j pts).2.1.1 t → Past R src l init p t := by
  intro passed
  induction passed with
  | nil => exact fun _ _ _ _ => id
  | cons a rest ih =>
    intro j pts p
    cases a with
    | header => exact fun _ => id
    | invariant pos =>
      cases hit : inv pos with
      | none =>
        simp only [passChain, hit]
        exact ih _ _ _
      | some i =>
        let v : SPt := { base with tag := s!"{label} invariant {j}" }
        let row := (v, Into.invariant (σ := R.setting src) p [] i s!"invariant {pos}")
        let points := pts ++ [row]
        have step : passChain f inv base label (p, []) (.invariant pos :: rest) j pts =
            passChain f inv base label (v, []) rest (j+1) points := by
          rw [passChain]
          simp only [hit] <;> rfl
        rw [step]
        intro whole path
        obtain ⟨_, list, _⟩ := passChain_facts f inv base label rest (v, []) (j+1) points
        have into := whole row (by
          rw [list]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        exact (ih (j+1) points v whole path).read (tag j) into

def Recorded (R : Reader) (src : SourceProgram) (l : Option SourcePt) (d : SourcePt) (init t : Taken) :=
  (l = none ∧ t = init) ∨ ∃ u log, l = some u ∧
    (R.symbolic src).joinOf.itinerary u d = some log ∧ t = edgeValuation init log

theorem Past.headed (reads : R.Reads src) (hg : g ∈ (R.source src).fns)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g) {q}
    (passes : Formed.headerOf e.passed = some q)
    (path : Past R src l init (edgeEnd (R.params src) (R.stateParams src) (R.source src) g e).1 t)
    (seen : Seen R src l (edgeEnd (R.params src) (R.stateParams src) (R.source src) g e).1) :
    Recorded R src l e.dst init t := by
  obtain ⟨u, hu, left, dst, same⟩ := seen.end_source reads hg he rfl
  rw [← same] at path
  rw [← dst]
  refine .inr ⟨_, _, left, edge_itinerary reads hg hu, ?_⟩
  have none_ : finalChoice (R.params src) (R.stateParams src) (R.source src) g u.dst
      (edgeEnd (R.params src) (R.stateParams src) (R.source src) g u).1 = none := by
    unfold finalChoice
    refine List.findSome?_eq_none_iff.mpr ?_
    rintro ⟨d, j, es⟩ hj
    obtain ⟨r, hr, named⟩ := List.mem_filterMap.mp hj
    obtain ⟨target, ht, made⟩ := List.mem_filterMap.mp hr
    have dt : d = target := (joined_inputs _ _ _ _ made).2 _ named
    obtain ⟨_, v, hv, dst', no⟩ := target_facts _ _ _ g ht
    have ne : d ≠ u.dst := by
      intro eq
      have h := alike_header (R := R) (src := src) he hv (dst'.trans (dt.symm.trans (eq.trans dst)))
      rw [passes, no] at h
      cases h
    simp [ne]
  unfold edgeLog
  rw [edgeValuation_reads, none_]
  simpa only [Option.toList_none, List.map_nil, List.append_nil] using Past.edge reads hg hu left path

theorem Ended.header (reads : R.Reads src) (hg : g ∈ (R.source src).fns) {d : SourcePt}
    (path : Ended R src l init (SPt.of d) t) {settled}
    (table : (partOf R src g).table = (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).table)
    (nexts : (partOf R src g).nexts = (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).nexts)
    {q part} (hq : q ∈ fnLoops (R.params src) (R.stateParams src) (R.source src) g)
    (found : fnHeaderPart (R.params src) (R.stateParams src) (R.source src) g settled q = some part)
    {e} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (dst : e.dst = d) (passes : Formed.headerOf e.passed = some q) : Recorded R src l d init t := by
  obtain ⟨_, entry, _⟩ := reads.entry g hg
  have hp := List.mem_filterMap.mpr ⟨q, hq, found⟩
  have whole : ∀ x ∈ part.1, SymCode.into (R.symbolic src) x.1 = x.2 := by
    intro x hx
    apply into_entry (table_nodup R src reads)
    rw [symbolic_table]
    refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
    rw [table, buildFn_table _ _ _ g settled entry]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨part, hp, hx⟩)))
  obtain ⟨u, hu, own, headed, rest, info, shape, key, inputs, _⟩ := headerPart_full found
  have goal := (header_dst hu he headed passes).trans dst
  rw [← goal] at path ⊢
  rw [shape] at whole
  have into := whole _ (List.mem_append_left _ List.mem_cons_self)
  have last := whole _ (List.mem_append_right _ List.mem_cons_self)
  have past := (path.step last).1
  have reached := Past.passChainBack (R := R) (src := src) g ((R.stateParams src).localInvariant g)
    (headerPt g q) "header" (fun n empty => by
      change s!"header invariant {n}" = "" at empty
      have four := tagClass_headerInvariant n
      rw [empty, tagClass_empty] at four; cases four) rest 0 [] (headerPt g q)
      (fun x hx => whole x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) past
  dsimp only at into
  obtain ⟨p, a, prev, seen, hop⟩ := reached.unroll (show "header" ≠ "" by decide)
    (by rw [into]; intro _ h; cases h) (by rw [into]; intro _ _ _ _ h; cases h)
  cases hop with
  | step eq | join eq _ | read eq => rw [into] at eq; cases eq
  | enter eq =>
    rw [into] at eq
    cases eq
    have fixed : edgeEnd (R.params src) (R.stateParams src) (R.source src) g u =
        (chainOf g ((R.stateParams src).localInvariant g) u).2.2.1 := by
      unfold edgeEnd EdgeLayout.finish
      rw [own_end hu own headed]
      exact Prod.ext (output_untagged _ _ _ g (p := SPt.of u.src) (by
        rw [SPt.of_plain (live_at _ _ _ g hu).2.2, tagClass_empty]; decide)) rfl
    exact Past.headed reads hg hu headed (by rw [fixed]; exact prev) (by rw [fixed]; exact seen)
  | next _ member =>
    let rs := fnReads (R.params src) (R.stateParams src) (R.source src) g
    have listed : (headerPt g q, (EdgeLayout.nexts rs part.2.1).2) ∈ (R.symbolic src).nexts := by
      rw [symbolic_nexts]
      refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
      rw [nexts, buildFn_nexts _ _ _ g settled entry]
      exact List.mem_map.mpr ⟨part, hp, Prod.ext key rfl⟩
    rw [nextInputs_listed reads listed] at member
    obtain ⟨z, hz, same⟩ := back_origin _ _ _ _ member
    obtain ⟨v, hv, _, pass, rfl⟩ := inputs z hz
    have pos : p = (edgeEnd (R.params src) (R.stateParams src) (R.source src) g v).1 := congrArg Prod.fst same
    rw [pos] at prev seen
    rw [header_dst hu hv headed pass]
    exact Past.headed reads hg hv pass prev seen

theorem projected_index {α β : Type} [BEq β] [LawfulBEq β] (k : α → β) (p : β) :
    ∀ (xs : List α) (i : Nat), (xs.map k).Nodup → (xs.map k)[i]? = some p →
      xs.findIdx? (fun x => k x == p) = some i
  | [], _, _, h => by simp at h
  | x :: _, 0, _, h => by
    simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h
    rw [List.findIdx?_cons, h, beq_self_eq_true]
    rfl
  | x :: xs, i+1, nd, h => by
    rw [List.map_cons, List.getElem?_cons_succ] at h
    rw [List.map_cons, List.nodup_cons] at nd
    have ne := beq_false_of_ne (show k x ≠ p from fun e => nd.1 (e.symm ▸ List.mem_of_getElem? h))
    rw [List.findIdx?_cons, ne, projected_index k p xs i nd.2 h]
    rfl

theorem Ended.terminal (reads : R.Reads src) (hg : g ∈ (R.source src).fns) {d : SourcePt}
    (path : Ended R src l init (SPt.of d) t) {r}
    (found : joinedOf (R.params src) (R.source src) g
      (fnDistinct (R.params src) (R.stateParams src) (R.source src) g) d = some r)
    (into : SymCode.into (R.symbolic src) (SPt.of d) = r.1.2) : Recorded R src l d init t := by
  let prm := R.params src
  let sp := R.stateParams src
  let source := R.source src
  let cs := fnDistinct prm sp source g
  let xs := cs.filter fun c => c.1.dst == d && c.2.2.2.isNone
  suffices pick : ∃ p acts a, Past R src l init p a ∧ Seen R src l p ∧ (p, acts) ∈ takes r.1.2 ∧
      t = edgeValuation a ((r.2.2.bind fun j =>
        (xs.findIdx? fun c => c.2.2.1.1 == p).map fun n => (j.2.1, n)).toList.map
          fun (j, n) => EdgeEvent.choose j n) by
    obtain ⟨p, acts, a, past, seen, taken, took⟩ := pick
    obtain ⟨e, he, dst, headed, pair⟩ := joined_last found _ taken
    have pos : p = (edgeEnd prm sp source g e).1 := congrArg Prod.fst pair
    obtain ⟨u, hu, left, target, same⟩ := seen.end_source reads hg he pos
    have endAt := pos.trans (congrArg Prod.fst same.symm)
    rw [endAt] at past
    have prefixTaken := Past.edge reads hg hu left past
    obtain ⟨good, _, _, later⟩ := live_arrives _ _ _ g e he
    have mem := joined_mem _ _ _ g he headed (entry_later (g := g) rfl good.2 later) (r := r) (by rw [dst]; exact found)
    have dest := target.trans dst
    refine .inr ⟨u.src, edgeLog prm sp source g u, left, by rw [← dest]; exact edge_itinerary reads hg hu,
      ?_⟩
    unfold edgeLog
    rw [edgeValuation_reads, dest, ← endAt, finalChoice_eq _ _ _ g found mem p, took, prefixTaken]
    unfold edgeValuation
    rw [List.foldl_append]
  rcases joined_join found with ⟨none_, p, acts, step⟩ | ⟨j, fk, es, join, named⟩
  · obtain ⟨past, seen⟩ := path.step (into.trans step)
    exact ⟨p, acts, t, past, seen, by rw [step]; exact List.mem_cons_self, by rw [none_]; rfl⟩
  · have eq : SymCode.into (R.symbolic src) (SPt.of d) = .join j fk (xs.map (·.2.2.1)) := into.trans join
    obtain ⟨p, a, past, seen, hop⟩ := path
    cases hop with
    | step h | read h | enter h | next h _ => rw [eq] at h; cases h
    | @join j' fk' ins i acts h slot =>
      rw [eq] at h
      cases h
      refine ⟨p, acts, a, past, seen, by rw [join]; exact List.mem_of_getElem? slot, ?_⟩
      have nd : (xs.map chainKey).Nodup :=
        (List.filter_sublist.map _).nodup (distinct_keys _)
      have unique : (xs.map (fun c => c.2.2.1.1)).Nodup := by
        refine nodup_map_on nd ?_
        intro b hb c hc same
        have dest : ∀ v ∈ xs, v.1.dst = d := fun v hv =>
          eq_of_beq ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hv).2).1
        exact Prod.ext ((dest b hb).trans (dest c hc).symm) same
      rw [List.getElem?_map] at slot
      obtain ⟨b, at', pair⟩ := Option.map_eq_some_iff.mp slot
      have hit := projected_index (fun c : EdgeChain (R.setting src) => c.2.2.1.1) p xs i unique (by
        rw [List.getElem?_map, at', Option.map_some, pair])
      rw [named, Option.bind_some, hit]
      rfl

theorem Ended.recorded (reads : R.Reads src) {d : SourcePt} (plain : d.caller = none) {T}
    (state : R.stateAt src (SPt.of d) = some T) (path : Ended R src l init (SPt.of d) t) :
    Recorded R src l d init t := by
  obtain ⟨i, listed⟩ := stated_entry reads state
  have into := into_entry (table_nodup R src reads) listed
  rw [symbolic_table] at listed
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.mp listed
  obtain ⟨settled, table, _, nexts⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  rcases machine_entry _ _ _ g settled entry plain mem with first |
      ⟨q, part, hq, found, e, he, dst, passes, _⟩ | ⟨r, found, eq, _⟩
  · subst d
    let base : SPt := { fn := g.name, pos := [], tag := "entry" }
    let chain := entryChain (σ := R.setting src) ((R.stateParams src).localInvariant g) g
    have whole : ∀ x ∈ ((base, Into.entry sig) :: chain.1 ++
        [(SPt.of (entryOf g), Into.step chain.2.1.1 chain.2.1.2)]), SymCode.into (R.symbolic src) x.1 = x.2 := by
      intro x hx
      apply into_entry (table_nodup R src reads)
      rw [symbolic_table]
      refine List.mem_flatMap.mpr ⟨g, hg, ?_⟩
      rw [table, buildFn_table _ _ _ g settled entry]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    have atEnd := whole _ (List.mem_append_right _ List.mem_cons_self)
    have startAt : SymCode.into (R.symbolic src) base = .entry sig :=
      whole _ (List.mem_append_left _ List.mem_cons_self)
    have past := Past.passChainBack (R := R) (src := src) g ((R.stateParams src).localInvariant g) base "entry"
      (fun n empty => by
        change s!"entry invariant {n}" = "" at empty
        have one := tagClass_entryInvariant n
        rw [empty, tagClass_empty] at one; cases one) (entryWith g).2 0 [] base
      (fun x hx => whole x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (path.step atEnd).1
    refine .inl ⟨?_, past.beginning (.inr (.inl ⟨sig, startAt⟩))⟩
    change Past R src l init base t at past
    cases past with
    | first h =>
      cases l with
      | none => rfl
      | some u =>
        rcases h with empty | ⟨_, _, _, eq⟩
        · exact absurd empty (show "entry" ≠ "" by decide)
        · rw [startAt] at eq; cases eq
    | more _ _ hop _ =>
      cases hop with
      | step eq | read eq | join eq _ | next eq _ | enter eq => rw [startAt] at eq; cases eq
  · exact path.header reads hg table nexts hq found he dst passes
  · exact path.terminal reads hg found (by rw [eq]; exact into)

/-- The record a machine keeps of the joins is what the last arrival of the
step's way took. -/
theorem took_recorded {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) (covered : StepStaysCovered) {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId}
    {f : Frame SourcePt} (plain : f.point.caller = none) (arrives : Reader.Arrives (m :: prior) s f) {start : SPt}
    (from_ : R.StartsFrom src prior s f start) {a0 last : ArrivalAt (R.setting src)} {from0 to_ : SValuation → Prop}
    (before : a0.took = R.tookBefore src prior s f.readAct)
    (way : R.StepWay src (fun _ _ => True) start a0 from0 (SPt.of f.point) last to_)
    (run : R.Run src (SPt.of f.point) last to_) : (R.reading src m prior s f).took = last.took := by
  obtain ⟨T, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ last to_ h.laws
    h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) run
  have untagged : (SPt.of f.point).tag = "" := congrArg SPt.tag (SPt.of_plain plain)
  have initial : Past R src (R.lastPoint src prior s f) a0.took start a0.took := by
    apply Past.first
    unfold Reader.StartsFrom at from_
    cases point : R.lastPoint src prior s f with
    | none => rw [point] at from_; exact from_
    | some u =>
      rw [point] at from_
      rcases from_ with eq | cont
      · obtain ⟨_, _, _, left, is⟩ := last_left ex point
        have plainU : u.caller = none := is ▸ Others.ready_plain (h.earlier ex left.1) left.2.1
        exact .inl (by rw [eq, SPt.of_plain plainU])
      · exact .inr cont
  have finish := (way_last h ex from_ way untagged ⟨T, v, state, holds, covers⟩
    (.nil start a0 from0)).2 initial
  rcases finish.recorded h.reads plain state with ⟨first, same⟩ | ⟨l, log, point, itinerary, took⟩
  · rw [first_took ex arrives first, ← before, same]
  · obtain ⟨made, earlier, g', left, is⟩ := last_left ex point
    have plainL : l.caller = none := is ▸ Others.ready_plain (h.earlier ex left.1) left.2.1
    obtain ⟨r, record, here⟩ : ∃ r, Others.recordOf R src prior s f.readAct = some r ∧ r.last = l := by
      unfold Reader.lastPoint at point
      split at point
      · cases point
      · exact Option.map_eq_some_iff.mp point
    have stands := (SourcePt.reading_plain plain).2.1
    obtain ⟨r', record', took'⟩ := SiteSteps.member_record ex arrives record (by
      unfold joinPoint
      split
      · exact stands.symm
      · rfl)
    rw [stands, here, (SourcePt.reading_plain plainL).2.1] at took'
    have beforeEq : a0.took = fun x => r.took.lookup x := by
      funext x
      rw [before]
      show (Others.recordOf R src prior s f.readAct).bind (·.took.lookup x) = _
      rw [record, Option.bind_some]
    unfold JoinMap.record at took'
    rw [itinerary] at took'
    rw [took, beforeEq, ← recordEdge_lookup]
    funext x
    show (Others.recordOf R src (m :: prior) s f.readAct).bind (·.took.lookup x) = _
    rw [record', Option.bind_some, took']

end Source

end DescribeProof.Headers
end Kernel
