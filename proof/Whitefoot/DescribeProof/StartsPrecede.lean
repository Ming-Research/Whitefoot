import Whitefoot.DescribeProof.TakenFrom
import Whitefoot.DescribeProof.StartEdges
import Whitefoot.DescribeProof.SiteEdges
import Whitefoot.DescribeProof.RootTypes.Placed
import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Walks

/-!
# A start comes before the loops of its reach (part L8, #2063)

`startedCallsPrecede` proves `StartedCallsPrecede`.

- `grows_past`: where a set of points takes its states from the set, or from
  the start by acts that begin with the start's, each state of the set has what
  the start's own acts left, each name standing for the same value.
- `past_taken`: the points past a start are such a set. Control gets past the
  starting statement from it alone, as it has no block (`Enters`).
- A loop's header that a way in the reach of a start passes stands past the
  start (`header_leads`), so both the state on entering the loop and the one
  that comes back have what the start's acts left.
-/

namespace Kernel

open StateProof

namespace FormsProof

variable {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-! ## What the states after a start have of it -/

/-- What acts leave has what the start left, where they are taken from a point
that has it, or from the start and begin with the start's. -/
theorem grows_taken (laws : StateLaws σ) (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    {p : SPt} {s0 : State σ} {before : List (Act σ)} (at_ : stateAt c derives p = some s0) {In : SPt → Prop} {z : SPt}
    {acts : List (Act σ)} {s : State σ} (state : stateAt c derives z = some s)
    (has : In z → Grows (s0.applyAll before) s) (formed : s.actsFormed acts = true)
    (from_ : In z ∨ (z = p ∧ ∃ rest, acts = before ++ rest)) : Grows (s0.applyAll before) (s.applyAll acts) := by
  rcases from_ with inside | ⟨rfl, rest, rfl⟩
  · exact (has inside).trans (.acts laws (wf _ _ state) formed)
  · rw [at_] at state
    cases state
    rw [actsFormed_append, Bool.and_eq_true] at formed
    rw [State.applyAll_append]
    exact .acts laws (Grows.acts laws (wf _ _ at_) formed.1).two formed.2

theorem grows_past (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p : SPt} {s0 : State σ}
    {before : List (Act σ)} (at_ : stateAt c derives p = some s0) {In : SPt → Prop}
    (noEntry : ∀ x ∈ SymCode.order c, In x → ∀ sig : EntrySig σ, SymCode.into c x ≠ .entry sig)
    (closed : ∀ x ∈ SymCode.order c, In x → ∀ z acts, (z, acts) ∈ DescribeProof.Formed.takes (SymCode.into c x) →
      In z ∨ (z = p ∧ ∃ rest, acts = before ++ rest)) :
    ∀ x st, stateAt c derives x = some st → In x → Grows (s0.applyAll before) st := by
  obtain ⟨_, _, _, headerWF, callWF, invariantWF, joinWF⟩ := transfersExtend σ derives laws
  refine DescribeProof.Formed.states_induction formed (fun x st => In x → Grows (s0.applyAll before) st)
    (fun _ _ has inside => (has inside).trans (.measures laws (has inside).two)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx sig into _ inside => absurd into (noEntry x hx inside sig)
  · intro x hx q acts s into state has ok inside
    exact grows_taken laws wf at_ state has ok
      (closed x hx inside q acts (by rw [into]; exact List.mem_singleton.2 rfl))
  · intro x hx j fk ins fs sts into _ _ joined each inside
    have all : ∀ s ∈ sts, Grows (s0.applyAll before) s := by
      intro s hs
      obtain ⟨y, hy, t, state, has, ok, eq⟩ := each s hs
      rw [eq]
      exact grows_taken laws wf at_ state has ok (closed x hx inside y.1 y.2 (by rw [into]; exact hy))
    have wfs : ∀ s ∈ sts, s.WellFormed = true := fun s hs => (all s hs).two
    have some_ : sts ≠ [] := by
      rintro rfl
      simp [joinFormed] at joined
    obtain ⟨⟨i, s⟩, live⟩ := List.exists_mem_of_ne_nil _ (JoinStages.liveInputs_ne some_)
    have place := JoinStages.mem_liveInputs live
    have kept : basisContradictory σ s = false ∨ sts.all (basisContradictory σ ·) = true := by
      unfold liveInputs at live
      split at live
      · rename_i none_
        refine .inr (List.all_eq_true.2 fun t ht => ?_)
        cases out : basisContradictory σ t with
        | true => rfl
        | false =>
          obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
          have mem := JoinStages.mem_joinRemaining.2 ⟨hk, out⟩
          rw [List.isEmpty_iff.1 none_] at mem
          cases mem
      · exact .inl (JoinStages.mem_joinRemaining.1 live).2
    obtain ⟨joinedWF, extends_⟩ := joinWF j fs sts joined wfs
    exact (all s (List.mem_of_getElem? place)).trans
      ⟨wfs s (List.mem_of_getElem? place), joinedWF, (extends_ i s place kept).1, keepsNames_live laws joined wfs live⟩
  · intro x hx q acts h nexts s into state has ok header_ inside
    have grown := grows_taken laws wf at_ state has ok
      (closed x hx inside q acts (by rw [into]; exact List.mem_singleton.2 rfl))
    have entered := headerWF (s.applyAll acts) h nexts grown.two header_
    exact grown.trans ⟨grown.two, entered.2.2.2.2.2, entered.2.2.2.2.1.1.1, keepsNames_header derives _ h⟩
  · intro x hx q pre info post s into state has ok call_ after_ inside
    have grown := grows_taken laws wf at_ state has ok
      (closed x hx inside q pre (by rw [into]; exact List.mem_singleton.2 rfl))
    have called := callWF (s.applyAll pre) info grown.two call_
    exact (grown.trans ⟨grown.two, called.2, called.1.1.1, keepsNames_call _ info⟩).trans
      (.acts laws called.2 after_)
  · intro x hx q acts inv site s into state has ok inside
    have grown := grows_taken laws wf at_ state has ok
      (closed x hx inside q acts (by rw [into]; exact List.mem_singleton.2 rfl))
    have stated := invariantWF (s.applyAll acts) inv site grown.two
    exact grown.trans ⟨grown.two, stated.2, stated.1.1.1, keepsNames_invariant derives _ inv site⟩

/-- An argument passed by value to a call formed in a state is a name of a
value the state has. -/
theorem argument_known {info : CallInfo σ} {st : State σ} (formed : info.argumentsFormed st = true) {y x : String}
    (mem : (y, x) ∈ info.values) {ty : σ.Ty} (param : (y, ty) ∈ info.ctx.params)
    (plain : (σ.referent ty).isSome = false) : st.has (st.canon x) = true ∧ Known st x := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, keys⟩, _⟩, _⟩, args⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have one := List.all_eq_true.1 args _ param
  have one : ((if (σ.referent ty).isSome then info.refs else info.values).lookup y).any (fun v =>
    st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true := one
  have nodup : (info.values.map (·.1)).Nodup := (List.nodup_append.1 (of_decide_eq_true keys)).1
  rw [plain] at one
  simp only [Bool.false_eq_true, ↓reduceIte] at one
  rw [StateProof.Bounds.lookup_mem_nodup _ nodup mem] at one
  simp only [Option.any_some, Bool.and_eq_true] at one
  cases typed : st.tyOf (st.canon x) with
  | none =>
    rw [typed] at one
    cases one.2
  | some t => exact ⟨has_of_tyOf typed, DescribeProof.RootTypes.known_of_ty typed⟩

end FormsProof

namespace DescribeProof.StartsPrecede

open _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootsLive

/-! ## The points past a start -/

section Function

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)} {e0 : SymEdge σ} {before : List (Act σ)} {info : CallInfo σ}

/-- The point `pt` of the function `f` is past the start at the point `from_`. -/
abbrev PastStart (f : SourceFn) (from_ pt : SourcePt) : Prop :=
  Beyond f.body from_.pos.dropLast (from_.pos.getLast?.getD 0) from_.phase pt.pos pt.phase

/-- The point heads for one past the start. -/
def Past (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (from_ : SourcePt)
    (y : SPt) : Prop :=
  y.fn = f.name ∧ ∃ d, HeadsFor prm sp src f y d ∧ PastStart f from_ d

/-- The first row of a statement, and the row that makes the start, are not
past it. -/
theorem not_beyond {body : List Tree} {b : SPos} {i made phase : Nat} (own : phase = 0 ∨ phase = made)
    (five : phase ≠ 5) (six : phase ≠ 6) : ¬ Beyond body b i made (b ++ [i]) phase := by
  rintro (⟨k, r, eq, lt⟩ | ⟨k, _, ⟨_, zero, made'⟩ | ⟨at', _⟩⟩)
  · cases List.append_cancel_left eq
    exact Nat.lt_irrefl _ lt
  · exact own.elim zero made'
  · exact at'.elim five six

/-- A function's first point is past no start. -/
theorem entry_not_beyond {b : SPos} {i made : Nat} (less : Blockless f.body b i) :
    ¬ Beyond f.body b i made (entryOf f).pos (entryOf f).phase := by
  intro beyond
  have after : Following b i (entryOf f).pos := by
    rcases beyond with after | ⟨_, _, ⟨_, zero, _⟩ | ⟨at', _⟩⟩
    · exact after
    · exact absurd (by unfold entryOf entryWith; split <;> rfl) zero
    · have : (entryOf f).phase = 0 := by unfold entryOf entryWith; split <;> rfl
      omega
  unfold entryOf entryWith at after
  split at after
  · rename_i pos phase passed found
    have after : Following b i pos := after
    rcases resume_beyond (made := made) less 8 true [] 0 ((pos, phase), passed) rfl found (.inl after) with
      ⟨_, lt⟩ | ⟨k, r, eq, _⟩
    · exact Nat.not_lt_zero _ lt
    · simp at eq
  · obtain ⟨k, r, eq, lt⟩ := after
    have eq : [0] = b ++ k :: r := eq
    cases b with
    | nil =>
      have eq : [0] = k :: r := eq
      cases eq
      exact Nat.not_lt_zero _ lt
    | cons a b => simp at eq

/-- An edge that arrives past a start is the start's or comes from past it. -/
theorem past_source (S : StartEdge prm sp src f e0.src e0 before info) (he0 : e0 ∈ liveEdges prm sp src f)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (beyond : PastStart f e0.src e.dst) :
    e = e0 ∨ PastStart f e0.src e.src := by
  obtain ⟨here, fn, caller⟩ := live_at prm sp src f he
  obtain ⟨_, fn0, caller0⟩ := live_at prm sp src f he0
  rcases live_enters prm sp src f he _ _ _ S.less beyond with pos | past
  · have pos : e.src.pos = e0.src.pos := pos.trans S.split.symm
    by_cases phase : e.src.phase = e0.src.phase
    · have same : e.src = e0.src := of_inj caller caller0 (fn.trans fn0.symm) (by
        rw [SPt.of_plain caller, SPt.of_plain caller0, fn, fn0, pos, phase])
      rw [same, S.alone] at here
      exact .inl (List.mem_singleton.1 here)
    · by_cases zero : e.src.phase = 0
      · exfalso
        rcases S.phase with first | ⟨second, only⟩
        · exact phase (zero.trans first.symm)
        · have same : e.src = { e0.src with phase := 0 } := of_inj caller caller0 (fn.trans fn0.symm) (by
            have other : SPt.of { e0.src with phase := 0 } = { fn := e0.src.fn, pos := e0.src.pos, phase := 0 } :=
              SPt.of_plain caller0
            rw [SPt.of_plain caller, other, fn, fn0, pos, zero])
          rw [same] at here
          obtain ⟨pos', phase'⟩ := only e here
          have beyond : Beyond f.body e0.src.pos.dropLast (e0.src.pos.getLast?.getD 0) e0.src.phase
              (e0.src.pos.dropLast ++ [e0.src.pos.getLast?.getD 0]) afterPartMove := by
            rw [← S.split]
            have beyond : Beyond f.body e0.src.pos.dropLast (e0.src.pos.getLast?.getD 0) e0.src.phase
              e.dst.pos e.dst.phase := beyond
            rw [pos', phase'] at beyond
            exact beyond
          exact not_beyond (.inr second.symm) (by decide) (by decide) beyond
      · exact .inr (.inr ⟨_, pos.trans S.split, .inl ⟨rfl, zero, phase⟩⟩)
  · exact .inr past

/-- So the last point of the walk of an edge that arrives past a start heads
past it, or is the start, whose acts it takes first. -/
theorem past_last (S : StartEdge prm sp src f e0.src e0 before info) (he0 : e0 ∈ liveEdges prm sp src f)
    (plain : Plain before) {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (beyond : PastStart f e0.src e.dst)
    {x : SPt} {acts : List (Act σ)} (from_ : (x = SPt.of e.src ∧ Prefixed e acts) ∨ OnWalk e x) :
    Past prm sp src f e0.src x ∨ (x = SPt.of e0.src ∧ ∃ rest, acts = before ++ rest) := by
  obtain ⟨_, fn, caller⟩ := live_at prm sp src f he
  rcases from_ with ⟨at', begins⟩ | on
  · rcases past_source S he0 he beyond with rfl | past
    · obtain ⟨leaves, eq⟩ := S.acts
      exact .inr ⟨at', begins _ _ eq plain⟩
    · exact .inl ⟨by rw [at']; exact fn, e.src, .inl ⟨caller, at'⟩, past⟩
  · refine .inl ⟨?_, e.dst, .inr (.edge x e he on), beyond⟩
    obtain ⟨t, eq, _⟩ := on
    rw [eq]
    exact fn

/-- A point that heads past a start takes its state from points that do, or
from the start. -/
theorem past_taken {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (S : StartEdge prm sp src f e0.src e0 before info) (he0 : e0 ∈ liveEdges prm sp src f) (plain : Plain before)
    {y x : SPt} {i : Into σ SPt} {acts : List (Act σ)} (past : Past prm sp src f e0.src y)
    (mem : (y, i) ∈ (buildFn prm sp src f settled).table) (taken : (x, acts) ∈ takes i) :
    Past prm sp src f e0.src x ∨ (x = SPt.of e0.src ∧ ∃ rest, acts = before ++ rest) := by
  obtain ⟨_, d, heads, beyond⟩ := past
  have inc := taken_incoming taken
  rcases taken_from entry mem taken with ⟨d', to, _⟩ | ⟨e, he, from_, heads', begins⟩ | none'
  · refine .inl ⟨(incoming_named entry).1 i mem inc, d', .inr to, ?_⟩
    have next : HeadsFor prm sp src f y d' :=
      ((next_toward entry to).1 i mem inc).imp_left fun eq => ⟨(toward_plain to).2, eq⟩
    rw [← headsFor_same heads next]
    exact beyond
  · have same := headsFor_same heads heads'
    subst same
    exact past_last S he0 plain he beyond (.inl ⟨from_, begins⟩)
  · exact absurd heads (none' d)

/-- A point that heads past a start is no function's entry. -/
theorem past_no_entry {sig s : EntrySig σ} (entry : sp.entry f = some sig)
    (S : StartEdge prm sp src f e0.src e0 before info) {y : SPt} (past : Past prm sp src f e0.src y) :
    (y, .entry s) ∉ (buildFn prm sp src f settled).table := by
  intro mem
  obtain ⟨_, d, heads, beyond⟩ := past
  have one := entry_class entry mem
  have same : d = entryOf f := by
    rcases heads with ⟨caller, eq⟩ | to
    · rw [eq, tag_of caller] at one
      cases one
    · exact toward_same to (.entry y one)
  rw [same] at beyond
  exact entry_not_beyond S.less beyond

end Function

/-! ## The reach of a start -/

/-- A point in the reach of a start that joins nothing is in a later statement
of the start's block. -/
theorem reach_following {start q : SPt} (h : Reader.startReach start q = true) (five : q.phase ≠ 5)
    (six : q.phase ≠ 6) :
    q.fn = start.fn ∧ Following start.pos.dropLast (start.pos.getLast?.getD 0) q.pos := by
  unfold Reader.startReach at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨fn, under⟩, place⟩ := h
  refine ⟨beq_iff_eq.1 fn, ?_⟩
  obtain ⟨rest, eq⟩ := List.isPrefixOf_iff_prefix.1 under
  rw [← eq, List.drop_left] at place
  have no : ((q.phase == 5) || (q.phase == 6)) = false := by simp [five, six]
  cases last : start.pos.getLast? with
  | none =>
    rw [last] at place
    exact absurd (show false = true from place) Bool.false_ne_true
  | some i =>
    rw [last] at place
    cases rest with
    | nil => exact absurd (show false = true from place) Bool.false_ne_true
    | cons k below =>
      have place : (decide (i < k) || (below.isEmpty && ((q.phase == 5) || (q.phase == 6)))) = true := place
      rw [no, Bool.and_false, Bool.or_false] at place
      exact ⟨k, below, eq.symm, of_decide_eq_true place⟩

/-- An edge that passes a loop's header arrives at the loop, or in it, at a
point that joins nothing. -/
theorem header_arrival {prm : RowParams} {σ : StateSetting} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q : SPos} (passes : Formed.headerOf e.passed = some q) :
    (∃ rest, e.dst.pos = q ++ rest) ∧ e.dst.phase ≠ 5 ∧ e.dst.phase ≠ 6 := by
  have loop : entryLoop f.body e.dst.pos e.dst.phase = some q :=
    (live_arrives prm sp src f e he).1.1.symm.trans passes
  rcases entryLoop_cases loop with ⟨_, pos, phase⟩ | ⟨_, pos, phase, _⟩ | ⟨_, j, _, _, _, pos, phase⟩
  · exact ⟨⟨[], by rw [pos, List.append_nil]⟩, by rw [phase]; decide, by rw [phase]; decide⟩
  · exact ⟨⟨[], by rw [pos, List.append_nil]⟩, by rw [phase]; decide, by rw [phase]; decide⟩
  · exact ⟨⟨[0] ++ [j], by rw [pos, List.append_assoc]⟩, by rw [phase]; decide, by rw [phase]; decide⟩

section Source

variable {R : Reader} {src : SourceProgram}

/-- What the edge of a start of the program's code is. -/
theorem start_listed (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {p : SPt}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : (p, before, info) ∈ (R.symbolic src).starts) :
    ∃ f ∈ (R.source src).fns, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
      p = SPt.of e.src ∧ e.start = some (before, info) := by
  have starts : (R.symbolic src).starts = (R.source src).fns.flatMap fun f => (partOf R src f).starts := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.starts) = _
    rw [List.flatMap_map]
  rw [starts] at given
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 given
  obtain ⟨settled, sig, entry, _, _, _, _, part⟩ := RootTypes.part_placed R src accepts reads laws hf
  have built : (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).starts =
      (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        fun e => e.start.map (SPt.of e.src, ·) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [part, built] at mem
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 mem
  obtain ⟨x, start, same⟩ := Option.map_eq_some_iff.1 eq
  cases same
  exact ⟨f, hf, e, he, rfl, start⟩

/-- A start's state is there, its acts are formed in it, and its arguments in
what the acts leave. -/
theorem start_formed (accepts : R.Accepts src) {p : SPt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (given : (p, before, info) ∈ (R.symbolic src).starts) :
    ∃ s0, stateAt (R.symbolic src) (R.derives src) p = some s0 ∧ info.argumentsFormed (s0.applyAll before) = true := by
  have clean := List.filterMap_eq_nil_iff.1 accepts.complete.2.2.1 (p, before, info) (List.mem_append_right _ given)
  -- That a start's writes are recorded and its bindings apart is not needed here.
  obtain ⟨more, others, clean⟩ : ∃ more others : State (R.setting src) → Bool,
      (if (((statesOf (R.symbolic src) (R.derives src)).lookup p).any fun st =>
        st.actsFormed before && info.argumentsFormed (st.applyAll before) && more st && others st) = true then none
        else some (p, info.callee)) = none := ⟨_, _, clean⟩
  split at clean
  · rename_i formed
    cases found : (statesOf (R.symbolic src) (R.derives src)).lookup p with
    | none =>
      rw [found] at formed
      cases formed
    | some s0 =>
      rw [found, Option.any_some, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at formed
      exact ⟨s0, found, formed.1.1.2⟩
  · cases clean

end Source

end DescribeProof.StartsPrecede

open DescribeProof.StartsPrecede DescribeProof.Formed DescribeProof.RootsLive in
/-- `Reader.StartsPrecede` of every accepted program. -/
theorem startedCallsPrecede : StartedCallsPrecede := by
  intro _ R src accepts reads laws
  refine ⟨fun p before info given passes => ?_, fun p before info given first last _ reach q b e acts eacts h st est
    into next _ goes stateE stateB => ?_⟩
  · obtain ⟨f, hf, e0, he0, at0, start⟩ := start_listed accepts reads laws given
    have S := start_edge (live_at _ _ _ f he0).1 start
    obtain ⟨y, pre, info', post, into⟩ := passes
    obtain ⟨g, hg, _, mem⟩ := in_function reads into fun same => by cases same
    obtain ⟨settled, table, _, _⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [table] at mem
    obtain ⟨e, he, from_, which⟩ := continuation_edge entry mem
    obtain ⟨here, fn, caller, _⟩ := edge_at _ _ _ g he
    obtain ⟨_, fn0, caller0⟩ := live_at _ _ _ f he0
    have same : SPt.of e.src = SPt.of e0.src := from_.symm.trans at0
    have named : e.src.fn = e0.src.fn := congrArg SPt.fn same
    have one := function_same reads hg hf (fn.symm.trans (named.trans fn0))
    subst one
    rw [of_inj caller caller0 named same, S.alone] at here
    cases List.mem_singleton.1 here
    rcases which with call | exit_
    · rw [S.call] at call
      cases call
    · rw [(live_edge he0).2] at exit_
      cases exit_
  · obtain ⟨f, hf, e0, he0, at0, start⟩ := start_listed accepts reads laws given
    have S := start_edge (live_at _ _ _ f he0).1 start
    obtain ⟨_, fn0, caller0⟩ := live_at _ _ _ f he0
    obtain ⟨s0, state0, args⟩ := start_formed accepts given
    obtain ⟨rd, fuel, t, launch, result, site, made⟩ := S.read
    have plain : Plain before := (DescribeProof.SiteEdges.start_rootless made).plain
    -- The header, and the edge that comes back to it.
    obtain ⟨ins, listed, taken⟩ := next_listed next
    rw [symbolic_nexts] at listed
    obtain ⟨g, hg, listed⟩ := List.mem_flatMap.1 listed
    obtain ⟨settled, sig, entry, _, P, table, nexts, _⟩ :=
      DescribeProof.RootTypes.part_placed R src accepts reads laws hg
    rw [nexts] at listed
    obtain ⟨e1, he1, passes, header_, back⟩ := DescribeProof.Formed.next_from entry listed taken
    have four : tagClass q.tag = 4 := (congrArg (fun x : SPt => tagClass x.tag) header_).trans tagClass_header
    have named : q.fn = g.name := congrArg SPt.fn header_
    have zero : q.phase = 0 := congrArg SPt.phase header_
    have to : DescribeProof.Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q e1.dst :=
      .header q e1 he1 passes four
    have leads : R.Leads src q last := by
      rcases goes with same | ⟨_, leads⟩
      · rw [← same]
        exact .here q
      · exact leads
    obtain ⟨⟨rest, below⟩, five, six⟩ := header_arrival he1 passes
    have plain1 := toward_plain to
    -- It stands past the start.
    have after : f = g ∧ Following p.pos.dropLast (p.pos.getLast?.getD 0) e1.dst.pos := by
      rcases header_leads reads hg leads _ to four named with ends | ⟨_, fn, pos, phase⟩
      · rw [ends, SPt.of_plain plain1.2] at reach
        obtain ⟨fn, after⟩ := reach_following reach five six
        have fn : e1.dst.fn = p.fn := fn
        have start_ : p.fn = e0.src.fn := congrArg SPt.fn at0
        exact ⟨function_same reads hf hg (fn0.symm.trans (start_.symm.trans (fn.symm.trans plain1.1))), after⟩
      · obtain ⟨fn', after⟩ := reach_following reach (by rw [phase, zero]; decide) (by rw [phase, zero]; decide)
        have start_ : p.fn = e0.src.fn := congrArg SPt.fn at0
        refine ⟨function_same reads hf hg (fn0.symm.trans (start_.symm.trans (fn'.symm.trans (fn.trans named)))), ?_⟩
        rw [below, ← pos]
        exact after.extend
    obtain ⟨same, after⟩ := after
    subst same
    have after : Following e0.src.pos.dropLast (e0.src.pos.getLast?.getD 0) e1.dst.pos := by
      rw [at0] at after
      exact after
    have beyond : PastStart f e0.src e1.dst := .inl after
    have past : DescribeProof.StartsPrecede.Past (R.params src) (R.stateParams src) (R.source src) f e0.src q :=
      ⟨named, e1.dst, .inr to, beyond⟩
    have own := in_part reads hf (into_listed reads into fun same => by cases same) named
    rw [table] at own
    have fromE := past_taken entry S he0 plain past own (List.mem_singleton.2 rfl)
    have fromB := past_last S he0 plain he1 beyond back
    rw [← at0] at fromE fromB
    -- The states the header takes.
    have formed := acceptedCodeFormed R src accepts reads
    have wf := accepted_wellFormed R src accepts reads laws
    have grown := FormsProof.grows_past laws formed wf state0
      (before := before)
      (In := DescribeProof.StartsPrecede.Past (R.params src) (R.stateParams src) (R.source src) f e0.src)
      (fun x hx past sig' into' => by
        obtain ⟨i, mem⟩ := P.only x hx past.1
        have at' : SymCode.into (R.symbolic src) x = i := P.into _ mem
        rw [← at', into'] at mem
        exact past_no_entry entry S past mem)
      (fun x hx past z acts' taken' => by
        obtain ⟨i, mem⟩ := P.only x hx past.1
        have at' : SymCode.into (R.symbolic src) x = i := P.into _ mem
        rw [at'] at taken'
        rw [at0]
        exact past_taken entry S he0 plain past mem taken')
    obtain ⟨T, stateQ⟩ := P.stated _ own
    have here := formed.2 q (states_fed (R.symbolic src) (R.derives src) q T stateQ).1
    simp only [SymCode.formedAt, Bool.and_eq_true] at here
    obtain ⟨⟨each, _⟩, inside⟩ := here
    have stateE : stateAt (R.symbolic src) (R.derives src) e = some est := stateE
    have stateB : stateAt (R.symbolic src) (R.derives src) b = some st := stateB
    have okB : st.actsFormed acts = true := by
      have one := List.all_eq_true.1 each (b, acts) next
      change (stateAt (R.symbolic src) (R.derives src) b).all (·.actsFormed acts) = true at one
      rw [stateB] at one
      exact one
    rw [into] at inside
    simp only [Into.formedIn, stateE, Option.map_some, Option.getD_some, Bool.and_eq_true] at inside
    have growsE := FormsProof.grows_taken laws wf state0 stateE (grown e est stateE) inside.1.1.1 fromE
    have growsB := FormsProof.grows_taken laws wf state0 stateB (grown b st stateB) okB fromB
    refine ⟨fun n hn => ?_, fun y x mem => ?_⟩
    · have kept := inside.2.2
      unfold HeaderInfo.keptByNexts at kept
      have input : st.applyAll acts ∈ (SymCode.nextInputs (R.symbolic src) q).filterMap fun (p, acts) =>
          (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) :=
        List.mem_filterMap.2 ⟨(b, acts), next, by
          change (stateAt (R.symbolic src) (R.derives src) b).map (·.applyAll acts) = _
          rw [stateB]
          rfl⟩
      have nodes := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ input)).2
      rw [← StateProof.Bounds.nodes_same_eq laws _ _ nodes] at hn
      exact List.mem_of_mem_drop hn
    · obtain ⟨ty, param, plain'⟩ := start_values made mem
      obtain ⟨has, known⟩ := FormsProof.argument_known args mem param plain'
      rw [growsE.names.canon known, growsB.names.canon known]
      exact ⟨growsE.names.has _ has, rfl⟩

end Kernel
