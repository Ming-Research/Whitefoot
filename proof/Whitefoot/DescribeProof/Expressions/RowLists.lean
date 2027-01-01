module

public import Whitefoot.DescribeProof.Expressions.LengthEdges
public import Whitefoot.DescribeProof.Expressions.RowBlocks
public import Whitefoot.DescribeProof.ListedActs

/-!
# The lists a function's code takes are blocks too [STATE-3, OP-17]

A walk of the code hands the acts of an edge on from point to point. It leaves
only scope exits for a later point, so a list that has an operation is the acts
of one edge in their order, without some of those exits (`part_lists`). The
blocks of the edge are blocks of the list (`Whole.laid`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowBlocks

open _root_.Kernel.DescribeProof.Formed hiding Plain Goes
open RootTypes (chainOf_none chainOf_some)
open ListedActs (listsOf)
open LengthEdges (DropsLeaves unchanged)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

theorem free_filter {xs : List (Act σ)} (h : RowFree xs) (keep : Act σ → Bool) : RowFree (xs.filter keep) :=
  fun a mem => h a (List.mem_filter.1 mem).1

/-- What a walk leaves out of a list takes nothing from a block. -/
theorem Laid.filter {R : ActReads σ → Tree → Prop} {keep : Act σ → Bool} (drops : DropsLeaves keep)
    {xs : List (Act σ)} (h : Laid (Evaluates prm sp src R) xs) : Laid (Evaluates prm sp src R) (xs.filter keep) := by
  induction h with
  | free h => exact .free (free_filter h keep)
  | @row xs h =>
    have same : xs.filter keep = xs := by
      rcases h with ⟨_, _, _, _, _, _, made⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · exact unchanged drops (expr_evaluated made)
      · refine List.filter_eq_self.2 fun a mem => ?_
        cases h : keep a with
        | true => rfl
        | false =>
          obtain ⟨_, rfl⟩ := drops a h
          simp at mem
    rw [same]
    exact .row h
  | append _ _ ih ih' =>
    rw [List.filter_append]
    exact .append ih ih'

variable (prm sp src f) in
/-- The list has no operation, or it is the acts of an edge that leaves from its
point, without some scope exits. -/
def Whole (x : SPt × List (Act σ)) : Prop :=
  RowFree x.2 ∨ ∃ e, e ∈ symEdgesOf prm sp src f e.src ∧ e.src.fn = f.name ∧ e.src.caller = none ∧ x.1 = SPt.of e.src ∧
    ∃ keep, DropsLeaves keep ∧ x.2 = e.acts.filter keep

/-- Each operation of such a list is of an expression its point's row evaluates,
or of a counted binder's step. -/
theorem Whole.laid {x : SPt × List (Act σ)} (h : Whole prm sp src f x) :
    Laid (Evaluates prm sp src (PointReads prm sp src f { fn := x.1.fn, pos := x.1.pos, phase := x.1.phase })) x.2 := by
  rcases h with free | ⟨e, here, _, caller, at_, keep, drops, eq⟩
  · exact .free free
  · rw [SPt.of_plain caller] at at_
    rw [eq, at_]
    exact ((symEdges_blocks prm sp src f e.src e here).1.filter drops).mono fun _ => Evaluates.mono fun _ _ h => h

/-- A list with an operation leaves from a point of a statement, and none on the way. -/
theorem Whole.plain {x : SPt × List (Act σ)} (h : Whole prm sp src f x) : RowFree x.2 ∨ x.1.tag = "" := by
  refine h.imp_right fun ⟨_, _, _, caller, at_, _⟩ => ?_
  rw [at_, SPt.of_plain caller]

theorem Whole.part {p : SPt} {acts : List (Act σ)} (h : Whole prm sp src f (p, acts)) {keep : Act σ → Bool}
    (drops : DropsLeaves keep) : Whole prm sp src f (p, acts.filter keep) := by
  rcases h with free | ⟨e, here, fn, caller, at_, keep', drops', eq⟩
  · exact .inl (free_filter free keep)
  · refine .inr ⟨e, here, fn, caller, at_, fun a => keep a && keep' a, fun a no => ?_, ?_⟩
    · rcases Bool.and_eq_false_iff.1 no with no | no
      · exact drops a no
      · exact drops' a no
    · have eq : acts = e.acts.filter keep' := eq
      show acts.filter keep = _
      rw [eq, List.filter_filter]

/-- A walk keeps its lists whole. -/
theorem passChain_whole (f' : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      Whole prm sp src f start → (∀ x ∈ pts, ∀ y ∈ listsOf x.2, Whole prm sp src f y) →
      (∀ x ∈ (passChain f' inv base label start passed j pts).1, ∀ y ∈ listsOf x.2, Whole prm sp src f y) ∧
        Whole prm sp src f (passChain f' inv base label start passed j pts).2.1
  | [], _, _, _, h, old => ⟨old, h⟩
  | .header _ :: _, _, _, _, h, old => ⟨old, h⟩
  | .invariant _ :: rest, (p, acts), _, _, h, old => by
    rw [passChain]
    split
    · dsimp only
      rw [List.partition_eq_filter_filter]
      refine passChain_whole f' inv base label rest _ _ _ (.inl fun a mem => ?_) fun x hx y hy => ?_
      · have left := (List.mem_filter.1 mem).2
        cases a <;> first | rfl | cases left
      · rcases List.mem_append.1 hx with hx | hx
        · exact old x hx y hy
        · rw [List.mem_singleton] at hx
          subst hx
          cases List.mem_singleton.1 hy
          exact h.part (by intro a h; cases a <;> first | exact ⟨_, rfl⟩ | cases h)
    · exact passChain_whole f' inv base label rest _ _ _ h old

theorem edge_whole {e : SymEdge σ} (mem : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) :
    Whole prm sp src f (SPt.of e.src, e.acts) := by
  obtain ⟨here, fn, caller, _⟩ := edge_at prm sp src f mem
  exact .inr ⟨e, here, fn, caller, rfl, fun _ => true, fun _ h => (by cases h),
    (List.filter_eq_self.2 fun _ _ => rfl).symm⟩

theorem after_free {e : SymEdge σ} (mem : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) {c : SymCall σ}
    (called : e.call = some c) : RowFree c.after := by
  obtain ⟨here, _⟩ := edge_at prm sp src f mem
  have post := (symEdges_blocks prm sp src f e.src e here).2
  rw [called] at post
  exact post

theorem chain_whole (inv : SPos → Option LocalInvariant) {e : SymEdge σ}
    (mem : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) :
    (∀ x ∈ (chainOf f inv e).2.1, ∀ y ∈ listsOf x.2, Whole prm sp src f y) ∧
      Whole prm sp src f (chainOf f inv e).2.2.1 := by
  have own := edge_whole mem
  cases called : e.call with
  | none =>
    rw [chainOf_none f inv e called]
    exact passChain_whole f inv (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 [] own
      (fun _ h => by cases h)
  | some c =>
    have free := after_free mem called
    obtain ⟨keep, _, shape⟩ := chainOf_some f inv e called
    rw [shape, List.partition_eq_filter_filter]
    refine passChain_whole f inv (SPt.of e.src) s!"edge {e.k}" e.passed _ 0 _ (.inl (free_filter free _)) ?_
    intro x hx y hy
    rw [List.mem_singleton] at hx
    subst hx
    have hy : y ∈ [(SPt.of e.src, e.acts), (SPt.of e.src, c.after.filter _)] := hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact own
    · rw [List.mem_singleton] at hy
      subst hy
      exact .inl (free_filter free _)

variable {settled : List (SPt × HeaderInfo)}

/-- **Each list a function's code takes is whole.** -/
theorem part_lists {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (∀ t ∈ (buildFn prm sp src f settled).table, ∀ x ∈ listsOf t.2, Whole prm sp src f x) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, Whole prm sp src f x) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, Whole prm sp src f (s.1, s.2.1) := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) =>
    chain_whole (prm := prm) (sp := sp) (src := src) (f := f) (sp.localInvariant f) (live_edge he).1
  have retained : ∀ e ∈ liveEdges prm sp src f, Whole prm sp src f (edgeEnd prm sp src f e) := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2
  have staged : ∀ a ∈ fnReads prm sp src f,
      Whole prm sp src f (EdgeLayout.readInput (fnReads prm sp src f) a) := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [raw]
    exact (chain e he).1 _ row _ (List.mem_singleton.mpr rfl)
  have quiet : ∀ (base : SPt) (label : String) (passed : List Passed),
      (∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) passed 0 []).1, ∀ y ∈ listsOf x.2,
          Whole prm sp src f y) ∧
        Whole prm sp src f (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) passed 0 []).2.1 :=
    fun base label passed => passChain_whole f (sp.localInvariant f) base label passed (base, []) 0 [] (.inl free_nil)
      fun _ h => by cases h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    rw [buildFn_table prm sp src f settled entry] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          cases hx
        · exact (quiet { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2).1 t ht x hx
      · cases List.mem_singleton.1 ht
        cases List.mem_singleton.1 hx
        exact (quiet { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2).2
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact (chain e he).1 t raw x hx
      obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
      · rw [direct] at row
        rw [List.mem_singleton.mp row] at hx
        cases List.mem_singleton.mp hx
        exact staged a ha
      obtain ⟨_, _, _, _, _, shape, _, _, inputs⟩ := joined
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · rw [eq] at hx
        obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [List.mem_singleton.mp row] at hx
        cases List.mem_singleton.mp hx
        exact .inl free_nil
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, rest, info, shape, _⟩ := headerPart_whole found
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          cases List.mem_singleton.1 hx
          exact (chain e he).2
        · exact (quiet (headerPt f q) "header" rest).1 t ht x hx
      · cases List.mem_singleton.1 ht
        cases List.mem_singleton.1 hx
        exact (quiet (headerPt f q) "header" rest).2
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, found⟩ := List.mem_filterMap.1 hr
      subst eq
      have hx : x ∈ takes r.1.2 := by
        rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [is] at hx ⊢ <;> exact hx
      obtain ⟨e, he, _, _, last⟩ := joined_last found x hx
      rw [last]
      exact retained e he
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      have mem := (exit_edge he).1
      have own := edge_whole mem
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton] at ht
          subst ht
          cases List.mem_singleton.1 hx
          exact own
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · have hx : x ∈ [(SPt.of e.src, e.acts), (SPt.of e.src, [])] := hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact own
            · rw [List.mem_singleton] at hx
              subst hx
              exact .inl free_nil
          · cases List.mem_singleton.1 hx
            exact .inl (after_free mem called)
  · intro n hn x hx
    rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, inputs, _⟩ := headerPart_whole found
    rw [← eq] at hx
    obtain ⟨y, hy, back⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    obtain ⟨e, he, _, last⟩ := inputs y hy
    rw [back, last]
    exact retained e he
  · intro s hs
    have built : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [built] at hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨⟨before, info⟩, start, same⟩ := Option.map_eq_some_iff.1 eq
    subst same
    obtain ⟨_, _, _, _, _, _, _, made⟩ := (start_edge (live_at prm sp src f he).1 start).read
    exact .inl (start_free made)

#print axioms part_lists

end Kernel.DescribeProof.RowBlocks
