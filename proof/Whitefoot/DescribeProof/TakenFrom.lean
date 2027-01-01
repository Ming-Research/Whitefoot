module

public import Whitefoot.DescribeProof.ClauseReads.RootsLive

/-!
# Where a point takes its state from (part L8, #2063)

A point of a function's code takes its state from the points of the walk that
leads to it, and a walk's first point is its edge's source, whose acts begin as
the edge's do (`taken_from`). A point heads for one machine point (`HeadsFor`),
and a way from a loop's header is at the header's position until it comes to
the point after the header (`header_leads`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open _root_.Kernel.DescribeProof.RootsLive

variable {σ : StateSetting}

/-! ## The acts a walk takes from its first point -/

/-- What a walk takes from its first point begins with the acts the walk
starts with, up to the first root that leaves. -/
theorem passChain_first (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) {z : SPt}
    {xs : List (Act σ)} (plain : Plain xs) (apart : ∀ i : Nat, z ≠ { base with tag := s!"{label} invariant {i}" }) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (start.1 = z → ∃ after, start.2 = xs ++ after) →
        (∀ x ∈ (passChain f inv base label start passed j pts).1, x ∈ pts ∨
          ∀ acts, (z, acts) ∈ takes x.2 → ∃ after, acts = xs ++ after) ∧
          ((passChain f inv base label start passed j pts).2.1.1 = z →
            ∃ after, (passChain f inv base label start passed j pts).2.1.2 = xs ++ after) := by
  intro passed
  induction passed with
  | nil =>
    intro start j pts first
    simp only [passChain]
    exact ⟨fun x hx => .inl hx, first⟩
  | cons p rest ih =>
    intro start j pts first
    cases p with
    | header q =>
      simp only [passChain]
      exact ⟨fun x hx => .inl hx, first⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts first
      | some i =>
        obtain ⟨keep, stays, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        rw [step]
        obtain ⟨each, last⟩ := ih ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
          fun eq => absurd eq.symm (apart j)
        refine ⟨fun x hx => ?_, last⟩
        rcases each x hx with old | new
        · rcases List.mem_append.1 old with old | new
          · exact .inl old
          · refine .inr fun acts taken => ?_
            rw [List.mem_singleton.1 new] at taken
            have same : (z, acts) = (start.1, (start.2.partition keep).2) := List.mem_singleton.1 taken
            obtain ⟨after, eq⟩ := first (congrArg Prod.fst same).symm
            refine ⟨after.filter (not ∘ keep), ?_⟩
            rw [show acts = (start.2.partition keep).2 from congrArg Prod.snd same, List.partition_eq_filter_filter,
              eq]
            simp only [List.filter_append]
            congr 1
            refine List.filter_eq_self.2 fun a mem => ?_
            simp [stays a (plain a mem)]
        · exact .inr new

theorem tag_of {t : SourcePt} (caller : t.caller = none) : tagClass (SPt.of t).tag = 0 :=
  (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain caller)).trans tagClass_empty

/-- The acts begin as the edge's do, up to the first root that leaves. -/
def Prefixed (e : SymEdge σ) (acts : List (Act σ)) : Prop :=
  ∀ xs ys, e.acts = xs ++ ys → Plain xs → ∃ after, acts = xs ++ after

/-- What the walk of an edge takes from the edge's source begins as the edge's
acts do. -/
theorem chain_first (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) (caller : e.src.caller = none) :
    (∀ x ∈ (chainOf f inv e).2.1, ∀ acts, (SPt.of e.src, acts) ∈ takes x.2 → Prefixed e acts) ∧
      ((chainOf f inv e).2.2.1.1 = SPt.of e.src → Prefixed e (chainOf f inv e).2.2.1.2) := by
  have zero := tag_of caller
  have apart : ∀ i : Nat, SPt.of e.src ≠ { SPt.of e.src with tag := s!"{s!"edge {e.k}"} invariant {i}" } := by
    intro i same
    have three : tagClass (SPt.of e.src).tag = 3 :=
      (congrArg (fun p : SPt => tagClass p.tag) same).trans (tagClass_edgeInvariant e.k i)
    rw [zero] at three
    cases three
  suffices ∀ xs ys, e.acts = xs ++ ys → Plain xs →
      (∀ x ∈ (chainOf f inv e).2.1, ∀ acts, (SPt.of e.src, acts) ∈ takes x.2 → ∃ after, acts = xs ++ after) ∧
        ((chainOf f inv e).2.2.1.1 = SPt.of e.src → ∃ after, (chainOf f inv e).2.2.1.2 = xs ++ after) from
    ⟨fun x hx acts taken xs ys eq plain => (this xs ys eq plain).1 x hx acts taken,
      fun same xs ys eq plain => (this xs ys eq plain).2 same⟩
  intro xs ys eq plain
  cases called : e.call with
  | none =>
    have shape : chainOf f inv e =
        (e, passChain f inv (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts) e.passed 0 []) := by
      unfold chainOf
      rw [called]
    obtain ⟨each, last⟩ := passChain_first f inv (SPt.of e.src) s!"edge {e.k}" plain apart e.passed
      (SPt.of e.src, e.acts) 0 [] fun _ => ⟨ys, eq⟩
    rw [shape]
    exact ⟨fun x hx => (each x hx).resolve_left (fun h => by cases h), last⟩
  | some c =>
    obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf f inv e =
        (e, passChain f inv (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
          [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
      ⟨_, _, by unfold chainOf; rw [called]⟩
    obtain ⟨each, last⟩ := passChain_first f inv (SPt.of e.src) s!"edge {e.k}" plain apart e.passed
      (e.callPoint, leaves) 0 [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)] fun same => by
        have two : tagClass (SPt.of e.src).tag = 2 :=
          (congrArg (fun p : SPt => tagClass p.tag) same).symm.trans (tagClass_call e.k)
        rw [zero] at two
        cases two
    rw [shape]
    refine ⟨fun x hx => (each x hx).elim (fun old acts taken => ?_) id, last⟩
    rw [List.mem_singleton.1 old] at taken
    have same : (SPt.of e.src, acts) = (SPt.of e.src, e.acts) := List.mem_singleton.1 taken
    exact ⟨ys, (congrArg Prod.snd same).trans eq⟩

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-! ## The machine point a point heads for -/

/-- The point is the machine point `d`, or the code goes on from it to `d`. -/
def HeadsFor (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (y : SPt)
    (d : SourcePt) : Prop :=
  (d.caller = none ∧ y = SPt.of d) ∨ Toward prm sp src f y d

theorem toward_tagged {y : SPt} {d : SourcePt} (h : Toward prm sp src f y d) : tagClass y.tag ≠ 0 := fun zero => by
  rcases toward_class h with c | c | c | c <;> rw [zero] at c <;> cases c

theorem walk_tagged {e : SymEdge σ} {x : SPt} (h : OnWalk e x) : tagClass x.tag ≠ 0 := fun zero => by
  rcases h.class with c | c <;> rw [zero] at c <;> cases c

theorem toward_same {y : SPt} {d d' : SourcePt} (h : Toward prm sp src f y d) (h' : Toward prm sp src f y d') :
    d = d' := by
  cases h with
  | entry c =>
    cases h' with
    | entry _ => rfl
    | edge _ _ on => rcases on.class with c' | c' <;> rw [c] at c' <;> cases c'
    | header _ _ _ c' => rw [c] at c'; cases c'
  | edge e he on => exact (last_toward h' (live_edge he).1 (.inr on)).2.2.symm
  | header e he passes c =>
    cases h' with
    | entry c' => rw [c] at c'; cases c'
    | edge _ _ on => rcases on.class with c' | c' <;> rw [c] at c' <;> cases c'
    | header e' he' passes' _ => exact header_dst he he' passes passes'

/-- A point heads for one machine point. -/
theorem headsFor_same {y : SPt} {d d' : SourcePt} (h : HeadsFor prm sp src f y d) (h' : HeadsFor prm sp src f y d') :
    d = d' := by
  rcases h with ⟨caller, eq⟩ | to <;> rcases h' with ⟨caller', eq'⟩ | to'
  · exact of_inj caller caller' (congrArg SPt.fn (eq.symm.trans eq')) (eq.symm.trans eq')
  · exact absurd (by rw [eq]; exact tag_of caller) (toward_tagged to')
  · exact absurd (by rw [eq']; exact tag_of caller') (toward_tagged to)
  · exact toward_same to to'

/-! ## What a point's state is computed from -/

/-- The last point of a walk is the edge's source, whose acts begin as the
edge's do, or on the walk. -/
theorem last_from {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {x : SPt} {acts : List (Act σ)}
    (eq : (x, acts) = (chainOf f (sp.localInvariant f) e).2.2.1) :
    (x = SPt.of e.src ∧ Prefixed e acts) ∨ OnWalk e x := by
  have one : x = (chainOf f (sp.localInvariant f) e).2.2.1.1 := congrArg Prod.fst eq
  have two : acts = (chainOf f (sp.localInvariant f) e).2.2.1.2 := congrArg Prod.snd eq
  rcases (chain_within f (sp.localInvariant f) e).2 with same | mem
  · refine .inl ⟨one.trans same, ?_⟩
    rw [two]
    exact (chain_first f (sp.localInvariant f) e (live_at _ _ _ f he).2.2).2 same
  · refine .inr ?_
    rw [one]
    exact onWalk_of_key mem

/-- The point is a machine point, or is at the position of `x` and one of a
header's. -/
def Stays (x y : SPt) : Prop :=
  tagClass y.tag = 0 ∨ (tagClass y.tag = 4 ∧ y.fn = x.fn ∧ y.pos = x.pos ∧ y.phase = x.phase)

/-- What a point's state is computed from. It is a point the code goes on from
to one machine point, where one of a header's part leads to another of its
part or to a machine point; or the source of an edge that leads to the point,
with acts that begin as the edge's; or the point is of an edge that ends its
activation, and heads for no machine point. -/
theorem taken_from {sig : EntrySig σ} (entry : sp.entry f = some sig) {y x : SPt} {i : Into σ SPt}
    {acts : List (Act σ)} (mem : (y, i) ∈ (buildFn prm sp src f settled).table) (taken : (x, acts) ∈ takes i) :
    (∃ d, Toward prm sp src f x d ∧ (tagClass x.tag = 4 → Stays x y)) ∨
      (∃ e ∈ liveEdges prm sp src f, x = SPt.of e.src ∧ HeadsFor prm sp src f y e.dst ∧ Prefixed e acts) ∨
      ∀ d, ¬ HeadsFor prm sp src f y d := by
  have deps : x ∈ i.deps := by
    have here := taken_incoming taken
    cases i with
    | join j fk is => exact List.mem_cons_of_mem _ here
    | _ => exact here
  have off : ∀ {c : Nat}, tagClass x.tag = c → c ≠ 4 → tagClass x.tag = 4 → Stays x y := fun is ne four =>
    absurd (is.symm.trans four) ne
  have walks : ∀ {e : SymEdge σ}, e ∈ liveEdges prm sp src f → OnWalk e x →
      ∃ d, Toward prm sp src f x d ∧ (tagClass x.tag = 4 → Stays x y) := fun {e} he on =>
    ⟨e.dst, .edge x e he on, on.class.elim (fun c => off c (by decide)) (fun c => off c (by decide))⟩
  rcases table_cases entry mem with ⟨_, eq⟩ | mem' | ⟨eq, _⟩ | edgeMem | ⟨q, part, _, found, mem'⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, at'⟩
  · subst eq
    cases taken
  · have one : tagClass x.tag = 1 := by
      rcases (passChain_within (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, [])).1 _ mem' x deps with same | key
      · rw [same]
        exact tagClass_entry
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 key
        exact entryChain_class (sp := sp) (f := f) hz
    exact .inl ⟨entryOf f, .entry x one, off one (by decide)⟩
  · have here : ((SPt.of (entryOf f), .step (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1
        ((entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 ++ bodyConstants σ prm src f)) : SPt × Into σ SPt) ∈
          (buildFn prm sp src f settled).table := by
      rw [buildFn_table prm sp src f settled entry]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton.2 rfl)))))
    have same := congrArg Prod.snd (same_of_nodup_map (fn_nodup prm sp src f settled entry).1 _ mem _ here eq)
    have same : i = .step (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1
      ((entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 ++ bodyConstants σ prm src f) := same
    rw [same] at taken
    have at' : x = (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1 :=
      congrArg Prod.fst (List.mem_singleton.1 taken)
    have one : tagClass x.tag = 1 := by
      rcases (passChain_within (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, [])).2 with same | key
      · rw [at', show (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1 = _ from same]
        exact tagClass_entry
      · obtain ⟨z, hz, eq⟩ := List.mem_map.1 key
        rw [at', show (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1 = z.1 from eq.symm]
        exact entryChain_class (sp := sp) (f := f) hz
    exact .inl ⟨entryOf f, .entry x one, off one (by decide)⟩
  · rcases edge_input prm sp src f edgeMem taken with ⟨e, he, raw, same⟩ |
        ⟨a, ha, point, b, hb, key, input⟩
    · have on : OnWalk e y := onWalk_of_key (List.mem_map.mpr ⟨_, raw, rfl⟩)
      change x = SPt.of e.src at same
      rw [same] at taken
      exact .inr (.inl ⟨e, he, same, .inr (.edge y e he on),
        (chain_first f (sp.localInvariant f) e (live_at _ _ _ f he).2.2).1 _ raw acts taken⟩)
    obtain ⟨e, he, _, dst, _, row⟩ := read_origin prm sp src f hb
    rcases input with input | input
    · have atX : x = EdgeLayout.output (fnReads prm sp src f) b.input.1 := congrArg Prod.fst input
      rcases output_origin (fnReads prm sp src f) b.input.1 with same | ⟨_, _, _, u, hu, _, out⟩
      · rw [same] at atX
        have dep : b.input.1 ∈ (Into.invariant b.input.1 b.input.2 b.inv b.site).deps := List.mem_cons_self
        rcases (chain_within f (sp.localInvariant f) e).1 _ row _ dep with first | prev
        · obtain ⟨g, hg, _, dest, _, slot⟩ := read_origin prm sp src f ha
          have target : e.dst = g.dst := dst.symm.trans ((congrArg Prod.snd key).trans dest)
          refine .inr (.inl ⟨e, he, atX.trans first, .inr ?_, ?_⟩)
          · rw [target]
            exact .edge y g hg (onWalk_of_key (List.mem_map.mpr ⟨_, slot, point⟩))
          · apply (chain_first f (sp.localInvariant f) e (live_at _ _ _ f he).2.2).1 _ row acts
            have actsEq : acts = b.input.2 := congrArg Prod.snd input
            exact List.mem_singleton.mpr (Prod.ext first.symm actsEq)
        · exact .inl (walks he (onWalk_of_key (atX.symm ▸ prev)))
      · obtain ⟨g, hg, _, _, _, slot⟩ := read_origin prm sp src f hu
        exact .inl (walks hg (onWalk_of_key (List.mem_map.mpr ⟨_, slot, (atX.trans out).symm⟩)))
    · exact .inl (walks he (onWalk_of_key (List.mem_map.mpr ⟨_, row, (congrArg Prod.fst input).symm⟩)))
  · obtain ⟨e0, he0, passes, rest, info, shape, _⟩ := headerPart_whole found
    rw [shape] at mem'
    obtain ⟨headDeps, headLast⟩ :=
      passChain_within (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, [])
    have key : ∀ z, (z = headerPt f q ∨ z ∈ (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
        (headerPt f q, []) rest 0 []).1.map (·.1)) →
          tagClass z.tag = 4 ∧ z.fn = f.name ∧ z.pos = q ∧ z.phase = 0 := by
      intro z at'
      rcases at' with rfl | mem
      · exact ⟨tagClass_header, rfl, rfl, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 mem
        obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, []) 0 []
        rw [list, List.nil_append] at hw
        obtain ⟨n, _, eq⟩ := keys w hw
        rw [eq]
        exact ⟨tagClass_headerInvariant n, rfl, rfl, rfl⟩
    have goes : ∀ z, (z = headerPt f q ∨ z ∈ (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
        (headerPt f q, []) rest 0 []).1.map (·.1)) → Toward prm sp src f z e0.dst := by
      intro z at'
      obtain ⟨four, _, pos, _⟩ := key z at'
      exact .header z e0 he0 (by rw [pos]; exact passes) four
    rcases List.mem_append.1 mem' with mem' | mem'
    · rcases List.mem_cons.1 mem' with same | mem'
      · have is : i = _ := congrArg Prod.snd same
        rw [is] at taken
        rcases last_from he0 (List.mem_singleton.1 taken) with ⟨at', begins⟩ | on
        · exact .inr (.inl ⟨e0, he0, at', .inr (goes y (.inl (congrArg Prod.fst same))), begins⟩)
        · exact .inl (walks he0 on)
      · have before := headDeps _ mem' x deps
        obtain ⟨four, fn, pos, phase⟩ := key y (.inr (List.mem_map.2 ⟨_, mem', rfl⟩))
        obtain ⟨_, fn', pos', phase'⟩ := key x before
        exact .inl ⟨e0.dst, goes x before,
          fun _ => .inr ⟨four, fn.trans fn'.symm, pos.trans pos'.symm, phase.trans phase'.symm⟩⟩
    · have same := List.mem_singleton.1 mem'
      have is : i = _ := congrArg Prod.snd same
      have at' : y = SPt.of e0.dst := congrArg Prod.fst same
      rw [is] at taken
      have from_ : x = _ := congrArg Prod.fst (List.mem_singleton.1 taken)
      refine .inl ⟨e0.dst, goes x (by rw [from_]; exact headLast), fun _ => .inl ?_⟩
      rw [at']
      exact tag_of (live_arrives _ _ _ f e0 he0).2.2.1
  · have at' : y = SPt.of t := by rw [← joined_key prm src f _ found, eq]
    obtain ⟨e, he, dst, _, last⟩ := joined_last found (x, acts) (by rw [eq]; exact taken)
    obtain ⟨u, hu, target, raw⟩ := end_origin entry he
    change (x, acts) = edgeEnd prm sp src f e at last
    have dst := target.trans dst
    rcases last_from hu (last.trans raw) with ⟨from_, begins⟩ | on
    · exact .inr (.inl ⟨u, hu, from_, .inl ⟨(live_arrives _ _ _ f u hu).2.2.1, by rw [at', dst]⟩, begins⟩)
    · exact .inl (walks hu on)
  · refine .inr (.inr fun d heads => ?_)
    rcases at' with ⟨eq, _⟩ | ⟨five, _⟩
    · have on : OnWalk e y := ⟨_, eq, .inl rfl⟩
      rcases heads with ⟨caller, same⟩ | to
      · exact walk_tagged on (by rw [same]; exact tag_of caller)
      · have ends := (exit_edge he).2
        rw [(live_edge (last_toward to (exit_edge he).1 (.inr on)).1).2] at ends
        cases ends
    · rcases heads with ⟨caller, same⟩ | to
      · rw [same, tag_of caller] at five
        cases five
      · rcases toward_class to with c | c | c | c <;> rw [five] at c <;> cases c

/-- A further iteration's input is the last of the walk of an edge that passes
the header. -/
theorem next_from {sig : EntrySig σ} (entry : sp.entry f = some sig) {y x : SPt} {ins : List (SPt × List (Act σ))}
    {acts : List (Act σ)} (mem : (y, ins) ∈ (buildFn prm sp src f settled).nexts) (taken : (x, acts) ∈ ins) :
    ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = some y.pos ∧ y = headerPt f y.pos ∧
      ((x = SPt.of e.src ∧ Prefixed e acts) ∨ OnWalk e x) := by
  rw [buildFn_nexts prm sp src f settled entry] at mem
  obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
  obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
  obtain ⟨_, _, _, _, _, _, at', inputs, _⟩ := headerPart_whole found
  have key : part.2.1.1 = y := congrArg Prod.fst eq
  have list : (EdgeLayout.nexts (fnReads prm sp src f) part.2.1).2 = ins := congrArg Prod.snd eq
  rw [← list] at taken
  obtain ⟨z, hz, same⟩ := back_origin _ _ _ _ taken
  obtain ⟨e, he, passes, rfl⟩ := inputs z hz
  obtain ⟨u, hu, target, raw⟩ := end_origin entry he
  have headed : headerOf u.passed = some q := by
    rw [(live_arrives _ _ _ f u hu).1.1, target, ← (live_arrives _ _ _ f e he).1.1, passes]
  have at' : y = headerPt f q := key.symm.trans at'
  have pos : y.pos = q := by rw [at']
  exact ⟨u, hu, by rw [pos]; exact headed, by rw [pos]; exact at', last_from hu (same.trans raw)⟩

/-- A call's continuation is taken from the source of an edge, which makes this
call or ends its activation. -/
theorem continuation_edge {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt} {before after : List (Act σ)}
    {info : CallInfo σ} (mem : (y, .continuation p before info after) ∈ (buildFn prm sp src f settled).table) :
    ∃ e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f), p = SPt.of e.src ∧
      ((∃ c, e.call = some c ∧ c.info = info) ∨ e.exit.isSome) := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | edgeMem | ⟨q, part, _, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, he, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
  · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ _ _ _ _ mem
    cases eq
  · cases eq
  · obtain ⟨e, he, mem⟩ := continuation_origin entry edgeMem rfl
    refine ⟨e, (live_edge he).1, ?_⟩
    unfold chainOf at mem
    cases called : e.call with
    | none =>
      rw [called] at mem
      obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ _ _ _ _ mem
      cases eq
    | some c =>
      rw [called] at mem
      rcases chain_kinds f (sp.localInvariant f) _ _ _ _ _ _ _ mem with h | ⟨_, _, _, _, eq⟩
      · have same := congrArg Prod.snd (List.mem_singleton.1 h)
        simp only [Into.continuation.injEq] at same
        exact ⟨same.1, .inl ⟨c, rfl, same.2.2.1.symm⟩⟩
      · cases eq
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · simp only [Into.continuation.injEq] at eq
    exact ⟨e, (exit_edge he).1, eq.1, .inr (exit_edge he).2⟩
  · cases eq

end Function

/-! ## The way from a loop's header -/

section Source

variable {R : Reader} {src : SourceProgram}

theorem function_same (reads : R.Reads src) {f g : SourceFn} (hf : f ∈ (R.source src).fns)
    (hg : g ∈ (R.source src).fns) (h : f.name = g.name) : f = g :=
  same_of_nodup_map reads.functionKeys f hf g hg h

/-- A way of one step from a point of a header's part stays at the header's
position until it comes to the point after the header, where it ends. -/
theorem header_leads (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {q last : SPt}
    (leads : R.Leads src q last) :
    ∀ d, Toward (R.params src) (R.stateParams src) (R.source src) f q d → tagClass q.tag = 4 → q.fn = f.name →
      last = SPt.of d ∨ (tagClass last.tag = 4 ∧ last.fn = q.fn ∧ last.pos = q.pos ∧ last.phase = q.phase) := by
  induction leads with
  | here p => exact fun _ _ four _ => .inr ⟨four, rfl, rfl, rfl⟩
  | on p q r edge stop _ ih =>
    intro d to four named
    have goes : q = SPt.of d ∨ (Toward (R.params src) (R.stateParams src) (R.source src) f q d ∧ tagClass q.tag = 4 ∧
        q.fn = p.fn ∧ q.pos = p.pos ∧ q.phase = p.phase) := by
      rcases edge with inc | ⟨acts, next⟩
      · by_cases unset : SymCode.into (R.symbolic src) q = .step q []
        · rw [unset] at inc
          have same : p = q := List.mem_singleton.1 inc
          subst same
          exact .inr ⟨to, four, rfl, rfl, rfl⟩
        · obtain ⟨g, hg, _, mem⟩ := in_function reads rfl unset
          obtain ⟨settled, table, _, _⟩ := part_nexts R src g
          obtain ⟨sig, entry, _⟩ := reads.entry g hg
          rw [table] at mem
          have same := function_same reads hg hf (((incoming_named entry).1 _ mem inc).symm.trans named)
          subst same
          have heads := (next_toward entry to).1 _ mem inc
          refine heads.imp_right fun to' => ⟨to', ?_⟩
          obtain ⟨acts, taken⟩ := incoming_taken inc
          rcases taken_from entry mem taken with ⟨_, _, stays⟩ | ⟨e, he, from_, _⟩ | none'
          · exact (stays four).resolve_left (toward_tagged to')
          · rw [from_, tag_of (live_at _ _ _ g he).2.2] at four
            cases four
          · exact absurd (.inr to') (none' d)
      · obtain ⟨ins, mem, taken⟩ := next_listed next
        rw [symbolic_nexts] at mem
        obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
        obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
        obtain ⟨sig, entry, _⟩ := reads.entry g hg
        rw [nexts] at mem
        obtain ⟨e, he, _, _, ⟨from_, _⟩ | on⟩ := next_from entry mem taken
        · rw [from_, tag_of (live_at _ _ _ g he).2.2] at four
          cases four
        · rcases on.class with c | c <;> rw [four] at c <;> cases c
    rcases goes with eq | ⟨to', four', fn, pos, phase⟩
    · refine .inl ?_
      rcases stop with same | tagged | ⟨p', before, info, after, into⟩
      · rw [← same]
        exact eq
      · exact absurd (by rw [eq, SPt.of_plain (toward_plain to).2]) tagged
      · exfalso
        obtain ⟨g, hg, _, mem⟩ := in_function reads into fun same => by cases same
        obtain ⟨settled, table, _, _⟩ := part_nexts R src g
        obtain ⟨sig, entry, _⟩ := reads.entry g hg
        rw [table] at mem
        exact continuation_class entry mem (by rw [eq]; exact tag_of (toward_plain to).2)
    · refine (ih d to' four' (fn.trans named)).imp_right fun ⟨h, fn', pos', phase'⟩ =>
        ⟨h, fn'.trans fn, pos'.trans pos, phase'.trans phase⟩

end Source

end Kernel.DescribeProof.Formed
