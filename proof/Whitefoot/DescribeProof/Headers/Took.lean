import Whitefoot.DescribeProof.ClauseReads.RootsLive
import Whitefoot.DescribeProof.SiteOnward
import Whitefoot.DescribeProof.VersionsKept

/-!
# The record keeps the edge a join took (part L8, #2020)

The way of a step takes a join at its last point alone, since every other point
after the first is one at which no machine stands, and a join is at none of
those (`join_entry`). So the last arrival's joins are those of the first but for
that one, which has the input the way came by (`way_last`).

A transfer says what its acts do only where the run admits a valuation. The
last arrival is a run's, so it has one (`StepStaysCovered`), and each transfer
takes it back to the arrival before (`step_back`).

The input a join takes is at the end of an edge's walk. The way came to that
walk from the edge's source (`way_back`), which is where the activation stood
last (`left_at`), and that is the point the machine's record names the input by
(`took_recorded`).
-/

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

/-- A join of a function's table is at a point some edges arrive at past no
header. -/
theorem join_table {sig : EntrySig σ} (entry : sp.entry f = some sig) {y fk : SPt} {j : String}
    {ins : List (SPt × List (Act σ))} (mem : (y, .join j fk ins) ∈ (buildFn prm sp src f settled).table) :
    ∃ t r, joinedOf prm src f (fnChains prm sp src f) t = some r ∧ r.1 = (y, .join j fk ins) := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | ⟨e, he, mem⟩ | ⟨q, part, hq, found, mem⟩ |
    joined | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · unfold entryChain at mem
    obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ "entry" _ _ _ mem
    cases eq
  · cases eq
  · rcases chainOf_kinds f (sp.localInvariant f) e _ mem with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · exact joined
  · cases eq
  · cases eq

end Function

section Source

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- A join and each of its inputs: the join is at the machine point an edge
arrives at past no header, the input is the end of that edge's walk, and the
edge's source has the input's place among those the point's entry lists. -/
theorem join_entry (reads : R.Reads src) {q fk p : SPt} {j : String} {ins : List (SPt × List (Act (R.setting src)))}
    {i : Nat} {acts : List (Act (R.setting src))} (into : SymCode.into (R.symbolic src) q = .join j fk ins)
    (input : ins[i]? = some (p, acts)) :
    ∃ g ∈ (R.source src).fns, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g, ∃ r es,
      q = SPt.of e.dst ∧ Formed.headerOf e.passed = none ∧
      joinedOf (R.params src) (R.source src) g
        (fnChains (R.params src) (R.stateParams src) (R.source src) g) e.dst = some r ∧
      r.2.2 = some (e.dst, j, es) ∧ (p = SPt.of e.src ∨ OnWalk e p) ∧ r.2.1.2[i]? = some e.src := by
  obtain ⟨g, hg, _, mem⟩ := in_function reads into fun eq => by cases eq
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [table] at mem
  obtain ⟨t, r, found, eq⟩ := join_table entry mem
  rcases joined_join found with ⟨_, _, _, is⟩ | ⟨j', fk', es, is, named⟩
  · rw [eq] at is
    cases is
  · rw [eq] at is
    obtain ⟨hj, _, hins⟩ := Into.join.inj is
    subst hj
    rw [hins, List.getElem?_map] at input
    obtain ⟨c, at_, last⟩ := Option.map_eq_some_iff.1 input
    obtain ⟨hc, goes⟩ := List.mem_filter.1 (List.mem_of_getElem? at_)
    obtain ⟨e, he, same⟩ := List.mem_map.1 hc
    subst same
    have goes : ((chainOf g ((R.stateParams src).localInvariant g) e).1.dst == t &&
        (chainOf g ((R.stateParams src).localInvariant g) e).2.2.2.isNone) = true := goes
    obtain ⟨dst, none_⟩ := Bool.and_eq_true_iff.1 goes
    rw [chainOf_edge] at dst
    have dst : e.dst = t := beq_iff_eq.1 dst
    subst dst
    have none_ := Option.isNone_iff_eq_none.1 none_
    have headed := (chain_facts g ((R.stateParams src).localInvariant g) e).2.2.1
    rw [none_] at headed
    have headed : Formed.headerOf e.passed = none := headed.symm
    have last : (chainOf g ((R.stateParams src).localInvariant g) e).2.2.1 = (p, acts) := last
    have within := (chain_within g ((R.stateParams src).localInvariant g) e).2
    rw [last] at within
    refine ⟨g, hg, e, he, r, es, ?_, headed, found, named, within.imp_right onWalk_of_key, ?_⟩
    · exact (congrArg Prod.fst eq).symm.trans (joined_key _ _ _ _ found)
    · have inputs : r.2.1.2 = ((fnChains (R.params src) (R.stateParams src) (R.source src) g).filter
          fun (e', _, _, hdr) => e'.dst == e.dst && hdr.isNone).map (·.1.src) :=
        congrArg Prod.snd (joined_inputs _ _ _ _ found).1
      rw [inputs, List.getElem?_map, at_, Option.map_some, chainOf_edge]

/-- The code lists a join at a machine point where its symbolic code has one
there, and the sources of the join's inputs as the point's predecessors. -/
theorem joins_at (reads : R.Reads src) {d : SourcePt} (plain : d.caller = none) {T : State (R.setting src)}
    (state : R.stateAt src (SPt.of d) = some T) :
    ((∀ j fk ins, SymCode.into (R.symbolic src) (SPt.of d) ≠ .join j fk ins) → (R.symbolic src).joinOf d = none) ∧
      ∀ j fk ins i p acts, SymCode.into (R.symbolic src) (SPt.of d) = .join j fk ins → ins[i]? = some (p, acts) →
        (R.symbolic src).joinOf d = some j ∧ ∃ g ∈ (R.source src).fns,
          ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g,
            (p = SPt.of e.src ∨ OnWalk e p) ∧ ((R.symbolic src).preds d).findIdx? (· == e.src) = some i := by
  refine ⟨fun no => ?_, fun j fk ins i p acts into input => ?_⟩
  · refine SiteEdges.lookup_absent d _ fun x hx same => ?_
    obtain ⟨x, j⟩ := x
    have same : x = d := same
    subst same
    obtain ⟨i, mem⟩ := stated_entry reads state
    rw [symbolic_table] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    have named : x.fn = g.name := part_named R src reads hg _ mem
    obtain ⟨r, es, made, some_, e, he, dst, headed⟩ := join_named reads hg named hx
    subst dst
    obtain ⟨settled, table, _, _⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    obtain ⟨good, _, _, later⟩ := live_arrives _ _ _ g e he
    have hr := joined_mem _ _ _ g he headed (entry_later (g := g) rfl good.2 later) made
    have listed : r.1 ∈ (R.symbolic src).table := by
      rw [symbolic_table]
      refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
      rw [table, buildFn_table _ _ _ g settled entry]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    have is := into_entry (table_nodup R src reads) (p := r.1.1) (i := r.1.2) listed
    rw [joined_key _ _ _ _ made] at is
    rcases joined_join made with ⟨none_, _⟩ | ⟨j', fk, es', join, _⟩
    · rw [none_] at some_
      cases some_
    · exact no _ _ _ (is.trans join)
  · obtain ⟨g, hg, e, he, r, es, at_, headed, found, named, on, source⟩ := join_entry reads into input
    have same : e.dst = d :=
      of_inj (live_arrives _ _ _ g e he).2.2.1 plain (congrArg SPt.fn at_.symm) at_.symm
    subst same
    obtain ⟨joinOf, predsOf, distinct⟩ := join_listed reads hg he headed found named
    refine ⟨joinOf, g, hg, e, he, on, find_index _ _ _ distinct ?_⟩
    rw [predsOf]
    exact source

/-! ## The way of a step -/

/-- The run admits a valuation at the arrival, under which the state at the
point covers it. -/
def Valued (R : Reader) (src : SourceProgram) (p : SPt) (a : ArrivalAt (R.setting src))
    (inputs : SValuation → Prop) : Prop :=
  ∃ st v, R.stateAt src p = some st ∧ inputs v ∧ CoversUnder (R.setting src) st a v

/-- Where a run admits a valuation after a transfer it admits one before it,
and the transfer takes the joins as they are, but for its own where it is into
one. -/
theorem step_back {w : Witness R} {permits : HostPermits} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {p q : SPt}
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

/-- The way of a step to a machine point: its last arrival has the joins of its
first, but for the point's own where a join is there, whose input the way came
by past points at which no machine stands. -/
theorem way_last {w : Witness R} {permits : HostPermits} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {start z : SPt}
    {a0 last : ArrivalAt (R.setting src)} {from0 to_ : SValuation → Prop}
    (way : R.StepWay src (fun _ _ => True) start a0 from0 z last to_) : z.tag = "" → Valued R src z last to_ →
      Valued R src start a0 from0 ∧ ∃ p b mid,
        SymChain (R.symbolic src) (R.derives src) (fun q _ => q.tag ≠ "") start a0 from0 p b mid ∧
          ((last.took = a0.took ∧ ∀ j fk ins, SymCode.into (R.symbolic src) z ≠ .join j fk ins) ∨
            ∃ j fk ins i acts, SymCode.into (R.symbolic src) z = .join j fk ins ∧ ins[i]? = some (p, acts) ∧
              last.took = fun x => if x == j then some i else a0.took x) := by
  induction way with
  | here _ _ _ tag _ => exact fun plain => absurd plain tag
  | last p q a b before after step _ =>
    intro _ valued
    obtain ⟨valued, took⟩ := step_back h step valued
    exact ⟨valued, p, a, before, .nil p a before, took⟩
  | more p q r a b d before here after step _ tag _ ih =>
    intro plain valued
    obtain ⟨valued, p', b', mid, chain, took⟩ := ih plain valued
    obtain ⟨valued, first⟩ := step_back h step valued
    have same : b.took = a.took := by
      rcases first with ⟨same, _⟩ | ⟨j, fk, ins, i, acts, into, input, _⟩
      · exact same
      · obtain ⟨g, _, e, he, _, _, at_, _⟩ := join_entry h.reads into input
        refine absurd ?_ tag
        rw [at_]
        exact congrArg SPt.tag (SPt.of_plain (live_arrives _ _ _ g e he).2.2.1)
    rw [same] at took
    exact ⟨valued, p', b', mid, .cons p q p' a b b' before here mid step tag chain, took⟩

/-- Where the way of a step begins at the source of an edge or on its walk, the
activation stood last at the edge's source. -/
theorem left_at {w : Witness R} {permits : HostPermits} {start0 : EntryStart}
    {received : start0.Formed} (h : DescribePremises w permits src env start0 received)
    (free : RaceFreeRuns (R.started src start0 received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start0 received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} {start : SPt}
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
    have reach := newest_reached
      (execution_suffix (m :: prior) made earlier ex (left.1.trans (List.suffix_cons _ _)))
    have plain : l.caller = none := is ▸ Others.ready_plain h free reach left.2.1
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
      rw [same ((into_walk entry (live_edge he).1 walk).1 _ mem (by simp [Into.incoming, Into.deps]))]

/-- The record a machine keeps of the joins is what the last arrival of the
step's way took. -/
theorem took_recorded {w : Witness R} {permits : HostPermits} {start0 : EntryStart}
    {received : start0.Formed} (h : DescribePremises w permits src env start0 received)
    (free : RaceFreeRuns (R.started src start0 received) env) (covered : StepStaysCovered) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start0 received) env (m :: prior)) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {start : SPt}
    (from_ : R.StartsFrom src prior s f start) {a0 last : ArrivalAt (R.setting src)} {from0 to_ : SValuation → Prop}
    (before : a0.took = R.tookBefore src prior s f.readAct)
    (way : R.StepWay src (fun _ _ => True) start a0 from0 (SPt.of f.point) last to_)
    (run : R.Run src (SPt.of f.point) last to_) : (R.reading src m prior s f).took = last.took := by
  obtain ⟨T, v, state, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ last to_ h.laws
    h.sound h.accepts.headers (acceptedCodeFormed R src h.accepts h.reads) run
  have plain := Others.ready_plain h free (newest_reached ex) ready
  have untagged : (SPt.of f.point).tag = "" := congrArg SPt.tag (SPt.of_plain plain)
  obtain ⟨_, p, b, mid, chain, took⟩ := way_last h way untagged ⟨T, v, state, holds, covers⟩
  obtain ⟨none_, some_⟩ := joins_at h.reads plain state
  -- The source of the edge whose walk the join's input ends.
  have source : ∀ g ∈ (R.source src).fns, ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g,
      (p = SPt.of e.src ∨ OnWalk e p) → R.lastPoint src prior s f = some e.src := fun g hg e he on =>
    left_at h free ex from_ hg he (way_back h.reads hg (live_edge he).1 (fun _ _ tag => tag) chain on)
  cases point : R.lastPoint src prior s f with
  | none =>
    rw [first_took ex arrives point, ← before]
    rcases took with ⟨same, _⟩ | ⟨j, fk, ins, i, acts, into, input, _⟩
    · exact same.symm
    · obtain ⟨_, g, hg, e, he, on, _⟩ := some_ j fk ins i p acts into input
      have at' := source g hg e he on
      rw [point] at at'
      cases at'
  | some l =>
    obtain ⟨made, earlier, g', left, is⟩ := last_left ex point
    have reach := newest_reached
      (execution_suffix (m :: prior) made earlier ex (left.1.trans (List.suffix_cons _ _)))
    have plainL : l.caller = none := is ▸ Others.ready_plain h free reach left.2.1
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
    funext x
    have beforeX : a0.took x = r.took.lookup x := by
      rw [before]
      show (Others.recordOf R src prior s f.readAct).bind (·.took.lookup x) = _
      rw [record, Option.bind_some]
    show (Others.recordOf R src (m :: prior) s f.readAct).bind (·.took.lookup x) = last.took x
    rw [record', Option.bind_some, took']
    rcases took with ⟨same, alone⟩ | ⟨j, fk, ins, i, acts, into, input, same⟩
    · rw [none_ alone, same, beforeX]
    · obtain ⟨joinOf, g, hg, e, he, on, index⟩ := some_ j fk ins i p acts into input
      have at' := source g hg e he on
      rw [point] at at'
      have at' : l = e.src := Option.some.inj at'
      rw [joinOf, at', index, same]
      show (setTook r.took j (some i)).lookup x = if x == j then some i else a0.took x
      rw [beforeX]
      exact SiteSteps.took_lookup j i x r.took

end Source

end DescribeProof.Headers
end Kernel
