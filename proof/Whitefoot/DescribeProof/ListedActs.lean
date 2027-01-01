module

public import Whitefoot.DescribeProof.Others.Edges
public import Whitefoot.DescribeProof.StartEdges
public import Whitefoot.DescribeProof.TakenFrom

/-!
# Each act the code lists at a point is an act of an edge from there (#2011)

A walk of the code hands the acts of its edge on from point to point: a part of
them where it passes an invariant, those after a call at the call's own point.
So each act of a list the code has at a point is one the edges that leave from
the point's row make, or one after their call (`part_acts`). At the first row of
an atomic statement no edge makes a call, and the only root of an object's state
such an edge opens is the statement's own (`symEdges_first`), so an act that
opens one there opens that root (`atomic_act`) [SHARE-2].

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

@[expose] public section


namespace Kernel.DescribeProof.ListedActs

open _root_.Kernel.DescribeProof.Formed hiding Plain Goes
open RootTypes (chainOf_none chainOf_some entryLists PartList transfers_parts part_placed)
open AtomicPoints (rootOf symEdges_first)

variable {σ : StateSetting}

/-- The lists of acts a table's entry has, each with its point. -/
def listsOf : Into σ SPt → List (SPt × List (Act σ))
  | .continuation p before _ after => [(p, before), (p, after)]
  | into => takes into

/-! ## A walk -/

section Walk

variable (Q : SPt → Prop) (A : Act σ → Prop)

/-- The list is of a point `Q` holds of, and `A` holds of each of its acts. -/
def Lists (x : SPt × List (Act σ)) : Prop := Q x.1 ∧ ∀ a ∈ x.2, A a

variable {Q A}

theorem Lists.part {p q : SPt} {acts : List (Act σ)} (h : Lists Q A (p, acts)) (to : Q q) (keep : Act σ → Bool) :
    Lists Q A (q, (acts.partition keep).1) ∧ Lists Q A (p, (acts.partition keep).2) := by
  rw [List.partition_eq_filter_filter]
  exact ⟨⟨to, fun a mem => h.2 a (List.mem_filter.1 mem).1⟩, ⟨h.1, fun a mem => h.2 a (List.mem_filter.1 mem).1⟩⟩

theorem passChain_acts (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (each : ∀ n : Nat, Q { base with tag := s!"{label} invariant {n}" }) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)), Lists Q A start →
      (∀ x ∈ pts, ∀ y ∈ listsOf x.2, Lists Q A y) →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, ∀ y ∈ listsOf x.2, Lists Q A y) ∧
        Lists Q A (passChain f inv base label start passed j pts).2.1 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h old => ⟨by simpa only [passChain] using old, by simpa only [passChain] using h⟩
  | cons p rest ih =>
    intro start j pts h old
    cases p with
    | header q => exact ⟨by simpa only [passChain] using old, by simpa only [passChain] using h⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts h old
      | some i =>
        obtain ⟨keep, step⟩ : ∃ keep : Act σ → Bool, passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label
              ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
              (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) :=
          ⟨_, by rw [passChain]; simp only [found]; rfl⟩
        rw [step]
        obtain ⟨start0, acts⟩ := start
        have parts := h.part (each j) keep
        refine ih _ (j + 1) _ parts.1 fun x hx y hy => ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact old x hx y hy
        · rw [List.mem_singleton] at hx
          subst hx
          have hy : y ∈ [(start0, (acts.partition keep).2)] := hy
          rw [List.mem_singleton] at hy
          subst hy
          exact parts.2

/-- The act is one the edge makes, or one after its call. -/
def Makes (e : SymEdge σ) (a : Act σ) : Prop := a ∈ e.acts ∨ ∃ c, e.call = some c ∧ a ∈ c.after

/-- The point is the edge's source or one with a tag of its own there. -/
def At (e : SymEdge σ) (x : SPt) : Prop :=
  x.fn = (SPt.of e.src).fn ∧ x.pos = (SPt.of e.src).pos ∧ x.phase = (SPt.of e.src).phase

theorem chain_acts (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (∀ x ∈ (chainOf f inv e).2.1, ∀ y ∈ listsOf x.2, Lists (At e) (Makes e) y) ∧
      Lists (At e) (Makes e) (chainOf f inv e).2.2.1 := by
  have own : Lists (At e) (Makes e) (SPt.of e.src, e.acts) := ⟨⟨rfl, rfl, rfl⟩, fun _ mem => .inl mem⟩
  cases called : e.call with
  | none =>
    rw [chainOf_none f inv e called]
    exact passChain_acts f inv (SPt.of e.src) s!"edge {e.k}" (fun _ => ⟨rfl, rfl, rfl⟩) e.passed (SPt.of e.src, e.acts)
      0 [] own (fun _ h => by cases h)
  | some c =>
    obtain ⟨keep, _, shape⟩ := chainOf_some f inv e called
    rw [shape]
    have after : Lists (At e) (Makes e) (SPt.of e.src, c.after) :=
      ⟨⟨rfl, rfl, rfl⟩, fun _ mem => .inr ⟨c, called, mem⟩⟩
    have parts := after.part (q := e.callPoint) ⟨rfl, rfl, rfl⟩ keep
    refine passChain_acts f inv (SPt.of e.src) s!"edge {e.k}" (fun _ => ⟨rfl, rfl, rfl⟩) e.passed _ 0 _ parts.1 ?_
    intro x hx y hy
    rw [List.mem_singleton] at hx
    subst hx
    have hy : y ∈ [(SPt.of e.src, e.acts), (SPt.of e.src, (c.after.partition keep).2)] := hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact own
    · rw [List.mem_singleton] at hy
      subst hy
      exact parts.2

end Walk

/-! ## A function's part of the code -/

section Function

variable (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)

/-- Each act of the list is one an edge of the function's makes from there. -/
def OfEdge (x : SPt × List (Act σ)) : Prop :=
  ∀ a ∈ x.2, (∃ name k, a = .constant name k) ∨ ∃ e, e ∈ symEdgesOf prm sp src f e.src ∧ e.src.fn = f.name ∧ e.src.caller = none ∧ At e x.1 ∧ Makes e a

variable {prm sp src f}

theorem Lists.ofEdge {e : SymEdge σ} (mem : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f))
    {x : SPt × List (Act σ)} (h : Lists (At e) (Makes e) x) : OfEdge prm sp src f x := by
  obtain ⟨here, fn, caller, _⟩ := edge_at prm sp src f mem
  exact fun a ha => .inr ⟨e, here, fn, caller, h.1, h.2 a ha⟩

theorem ofEdge_none {x : SPt × List (Act σ)} (h : Lists (fun _ => True) (fun _ => False) x) : OfEdge prm sp src f x :=
  fun a ha => (h.2 a ha).elim

variable {settled : List (SPt × HeaderInfo)}

/-- Each act of a list of a function's part of the code is one an edge makes from
the list's point. -/
theorem part_acts {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (∀ t ∈ (buildFn prm sp src f settled).table, ∀ x ∈ listsOf t.2, OfEdge prm sp src f x) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, OfEdge prm sp src f x) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, OfEdge prm sp src f (s.1, s.2.1) := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) => chain_acts f (sp.localInvariant f) e
  have retained : ∀ e ∈ liveEdges prm sp src f, OfEdge prm sp src f (edgeEnd prm sp src f e) := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2.ofEdge (live_edge hu).1
  have staged : ∀ a ∈ fnReads prm sp src f,
      OfEdge prm sp src f (EdgeLayout.readInput (fnReads prm sp src f) a) := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [raw]
    exact ((chain e he).1 _ row _ (List.mem_singleton.mpr rfl)).ofEdge (live_edge he).1
  have quiet : ∀ (base : SPt) (label : String) (passed : List Passed),
      (∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) passed 0 []).1, ∀ y ∈ listsOf x.2,
          OfEdge prm sp src f y) ∧
        OfEdge prm sp src f (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) passed 0 []).2.1 := by
    intro base label passed
    obtain ⟨h1, h2⟩ := passChain_acts (Q := fun _ => True) (A := fun _ : Act σ => False) f (sp.localInvariant f) base label
      (fun _ => trivial) passed (base, []) 0 [] ⟨trivial, fun _ h => by cases h⟩ (fun _ h => by cases h)
    exact ⟨fun x hx y hy => ofEdge_none (h1 x hx y hy), ofEdge_none h2⟩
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
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact (quiet { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2).2 a ha
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
          exact .inl ⟨_, _, rfl⟩
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact ((chain e he).1 t raw x hx).ofEdge (live_edge he).1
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
        exact fun _ h => by cases h
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, rest, info, shape, _⟩ := headerPart_whole found
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          cases List.mem_singleton.1 hx
          exact (chain e he).2.ofEdge (live_edge he).1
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
      have own : Lists (At e) (Makes e) (SPt.of e.src, e.acts) := ⟨⟨rfl, rfl, rfl⟩, fun _ mem => .inl mem⟩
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
          exact own.ofEdge mem
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · have hx : x ∈ [(SPt.of e.src, e.acts), (SPt.of e.src, [])] := hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact own.ofEdge mem
            · rw [List.mem_singleton] at hx
              subst hx
              exact fun a ha => by cases ha
          · cases List.mem_singleton.1 hx
            exact Lists.ofEdge (e := e) mem ⟨⟨rfl, rfl, rfl⟩, fun _ ha => .inr ⟨call, called, ha⟩⟩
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
    obtain ⟨leaves, acts⟩ := (start_edge (live_at prm sp src f he).1 start).acts
    refine Lists.ofEdge (live_edge he).1 ⟨⟨rfl, rfl, rfl⟩, fun a ha => .inl ?_⟩
    rw [acts]
    exact List.mem_append_left _ ha

end Function

/-! ## The program's code -/

/-- Each act of a list the code has at a point is one an edge of a function makes
from there, or one after the edge's call, or one that gives a constant its root at
the function's entry. -/
theorem act_edge {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {p : SPt} {st : Option (State (R.setting src))}
    {acts : List (Act (R.setting src))} (mem : (p, st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ g ∈ (R.source src).fns, OfEdge (R.params src) (R.stateParams src) (R.source src) g (p, acts) := by
  obtain ⟨g, hg, part⟩ := transfers_parts R src mem
  obtain ⟨settled, sig, entry, _, _, table, nexts, starts⟩ := part_placed R src accepts reads laws hg
  obtain ⟨inTable, inNexts, inStarts⟩ :=
    part_acts (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (settled := settled) entry
  refine ⟨g, hg, ?_⟩
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, eq⟩ | ⟨s, hs, eq⟩
  · rw [table] at ht
    refine inTable t ht _ ?_
    obtain ⟨q, into⟩ := t
    cases into with
    | entry => cases hx
    | join j fk ins =>
      obtain ⟨⟨q, zs⟩, hy, eq⟩ := List.mem_map.1 hx
      obtain ⟨same, eq⟩ := Prod.mk.inj eq
      rw [← same, ← (Prod.mk.inj eq).2]
      exact hy
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with eq | hx
      · cases eq
        exact List.mem_cons_self
      · cases List.mem_singleton.1 hx
        exact List.mem_cons_of_mem _ List.mem_cons_self
    | _ =>
      cases List.mem_singleton.1 hx
      exact List.mem_singleton.2 rfl
  · rw [nexts] at hn
    obtain ⟨same, eq⟩ := Prod.mk.inj eq
    rw [same, (Prod.mk.inj eq).2]
    exact inNexts n hn _ hy
  · rw [starts] at hs
    obtain ⟨same, eq⟩ := Prod.mk.inj eq
    rw [same, (Prod.mk.inj eq).2]
    exact inStarts s hs

/-- An act that opens the state of an object, in a list the code has at the first
row of an atomic statement, opens the root of that statement's object. -/
theorem atomic_act {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) {p : SourcePt} (fn : p.fn = f.name)
    (caller : p.caller = none) {s0 : Tree} (stands : stmtAt f.body p.pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") (zero : p.phase = 0) {st : Option (State (R.setting src))}
    {acts : List (Act (R.setting src))} (mem : (SPt.of p, st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    {root ver : String} {ty : (R.setting src).Ty} {site : String} (act : Act.atomic root ver ty site ∈ acts) :
    ∃ x target, (x, target) ∈ atomicTargets s0.stmt ∧ root = rootOf p.pos x := by
  obtain ⟨g, hg, from_⟩ := act_edge accepts reads laws mem
  rcases from_ _ act with ⟨_, _, other⟩ | ⟨e, he, efn, ecaller, ⟨sameFn, samePos, samePhase⟩, makes⟩
  · cases other
  rw [SPt.of_plain caller, SPt.of_plain ecaller] at sameFn samePos samePhase
  have sameFn : p.fn = e.src.fn := sameFn
  have samePos : p.pos = e.src.pos := samePos
  have samePhase : p.phase = e.src.phase := samePhase
  obtain rfl : g = f := same_of_nodup_map reads.functionKeys g hg f hf (efn.symm.trans (sameFn.symm.trans fn))
  rw [samePos] at stands ⊢
  obtain ⟨called, _, all, _⟩ := symEdges_first stands (samePhase.symm.trans zero) kind e he
  rcases makes with made | ⟨c, some_, _⟩
  · rcases all _ made with opens | ⟨x, target, mem, _, _, _, eq⟩
    · cases opens
    · exact ⟨x, target, mem, by injection eq⟩
  · rw [called] at some_
    cases some_

end Kernel.DescribeProof.ListedActs
