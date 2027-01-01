module

public import Whitefoot.DescribeProof.RootTypes.Calls
public import Whitefoot.DescribeProof.Forms.HeaderEntry
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.DescribeProof.Forms.ReadPath
public import Whitefoot.DescribeProof.RootTypes.Code
public import Whitefoot.DescribeProof.RootTypes.Headers
public import Whitefoot.DescribeProof.Formed.Inputs

/-!
# The types of the roots along a function's code (#2031)

`WalkOk` says what each edge of a function does to the types of the roots: the
state at a point has only types the point wants (`want`), the acts of an edge
from it give only types that may come on the way (`way`), and every root still
there at its end has a type the point it goes to wants, and the header it
passes, if it passes one, keeps (`clean`). With it every state of the
function's code has the types its point wants (`base_all`), and each state on
the way through a list of acts has types that may come on the way
(`lists_typed`).

The walk reads the states as a table over the function's code (`StateTable`). An
accepted program's states are one (`Placed.states`). A site's code has others,
where a member's first point takes the state of its launch.

An edge's walk passes invariant statements and a loop's header, so its acts
are spread over points of their own (`chainOf`). All of them are the source's,
at whose state the walk starts (`Base`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Where a walk's points take their states from -/

/-- The points a walk's entries take a state from: where it starts, or a point
of the walk before. -/
theorem passChain_from (S : SPt → Prop) (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt)
    (label : String) (each : ∀ n : Nat, S { base with tag := s!"{label} invariant {n}" }) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)), S start.1 →
      (∀ x ∈ (passChain f inv base label start passed j pts).1,
        x ∈ pts ∨ ∃ q now i site, x.2 = .invariant q now i site ∧ S q) ∧
      S (passChain f inv base label start passed j pts).2.1.1 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h => ⟨fun x hx => .inl (by simpa [passChain] using hx), by simpa [passChain] using h⟩
  | cons p rest ih =>
    intro start j pts h
    cases p with
    | header q => exact ⟨fun x hx => .inl (by simpa [passChain] using hx), by simpa [passChain] using h⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts h
      | some i =>
        obtain ⟨later, now, step⟩ : ∃ later now, passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, later) rest (j + 1)
              (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                .invariant start.1 now i s!"invariant {ipos}")]) :=
          ⟨_, _, by rw [passChain]; simp only [found]; rfl⟩
        rw [step]
        obtain ⟨h1, h2⟩ := ih ({ base with tag := s!"{label} invariant {j}" }, later) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 now i s!"invariant {ipos}")]) (each j)
        refine ⟨fun x hx => ?_, h2⟩
        rcases h1 x hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact .inl hx
          · rw [List.mem_singleton] at hx
            subst hx
            exact .inr ⟨_, _, _, _, rfl, h⟩
        · exact .inr hx

theorem chainOf_none (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) (called : e.call = none) :
    chainOf f inv e =
      (e, passChain f inv (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts) e.passed 0 []) := by
  unfold chainOf
  rw [called]

theorem chainOf_some (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) {c : SymCall σ}
    (called : e.call = some c) : ∃ keep : Act σ → Bool, (∀ a, lets a = false ∨ e.passed = [] → keep a = false) ∧
      chainOf f inv e = (e, passChain f inv (SPt.of e.src) s!"edge {e.k}"
        (e.callPoint, (c.after.partition keep).1) e.passed 0
        [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2)]) := by
  refine ⟨fun | .leave _ => !e.passed.isEmpty | _ => false, fun a h => ?_, ?_⟩
  · rcases h with h | h
    · cases a <;> first | rfl | exact absurd h (by simp [lets])
    · cases a <;> first | rfl | (rw [h] <;> rfl)
  · unfold chainOf
    rw [called]
    first | done | rfl

/-- The points an edge's chain takes states from: its source and the points of
the chain. -/
theorem chain_from (S : SPt → Prop) (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ)
    (src : S (SPt.of e.src)) (each : ∀ t, ChainTag e.k t → S { SPt.of e.src with tag := t }) :
    (∀ x ∈ (chainOf f inv e).2.1, (∃ c keep, e.call = some c ∧ x.1 = e.callPoint ∧
        (∀ a, lets a = false ∨ e.passed = [] → keep a = false) ∧
        x.2 = .continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2) ∨
      ∃ q now i site, x.2 = .invariant q now i site ∧ S q) ∧ S (chainOf f inv e).2.2.1.1 := by
  have invariants : ∀ n : Nat, S { SPt.of e.src with tag := s!"{s!"edge {e.k}"} invariant {n}" } :=
    fun n => each _ (.inr ⟨n, rfl⟩)
  cases called : e.call with
  | none =>
    rw [chainOf_none f inv e called]
    obtain ⟨h1, h2⟩ := passChain_from S f inv (SPt.of e.src) s!"edge {e.k}" invariants e.passed
      (SPt.of e.src, e.acts) 0 [] src
    refine ⟨fun x hx => ?_, h2⟩
    rcases h1 x hx with hx | hx
    · cases hx
    · exact .inr hx
  | some c =>
    obtain ⟨keep, plain, shape⟩ := chainOf_some f inv e called
    rw [shape]
    obtain ⟨h1, h2⟩ := passChain_from S f inv (SPt.of e.src) s!"edge {e.k}" invariants e.passed
      (e.callPoint, (c.after.partition keep).1) 0
      [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2)] (each _ (.inl rfl))
    refine ⟨fun x hx => ?_, h2⟩
    rcases h1 x hx with hx | hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact .inl ⟨c, keep, rfl, rfl, plain, rfl⟩
    · exact .inr hx

/-! ## The parts of a function's code -/

section Function

variable (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
  (settled : List (SPt × HeaderInfo))

/-- The information of the header of the loop at `q`: what the rounds that
settle the code give, or what the source alone does. -/
def headerInfo (q : SPos) (o : OpenHeader σ) : HeaderInfo :=
  (settled.lookup { fn := f.name, pos := q, tag := "header" }).getD (o.header fun _ _ _ => none)

/-- A header's part: the loop's own edge enters it, the points after it end at
the point the edge goes to, and its next-header inputs end chains. -/
theorem headerPart_shape {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ e ∈ liveEdges prm sp src f, entersOwn e q = true ∧ Formed.headerOf e.passed = some q ∧
      ∃ (rest : List Passed) (o : OpenHeader σ),
        Kernel.headerOf prm sp src f q e.dst (liveEdges prm sp src f) = some o ∧
        part.1 = ({ fn := f.name, pos := q, tag := "header" },
            .header (chainOf f (sp.localInvariant f) e).2.2.1.1 (chainOf f (sp.localInvariant f) e).2.2.1.2
              (headerInfo f settled q o)) ::
          (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
            ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).1 ++
          [(SPt.of e.dst, .step
            (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
              ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).2.1.1
            (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
              ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).2.1.2)] ∧
        ∀ x ∈ part.2.1.2, ∃ e' ∈ liveEdges prm sp src f, x = (chainOf f (sp.localInvariant f) e').2.2.1 := by
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e0 vs0 entering header0 rest found
    have mem := List.mem_of_find?_eq_some found
    have is := List.find?_some found
    obtain ⟨e, he, shape⟩ := List.mem_map.1 mem
    have edge : e0 = e := by
      have := chainOf_edge f (sp.localInvariant f) e
      rw [shape] at this
      exact this
    subst edge
    have headed := (chain_facts f (sp.localInvariant f) e0).2.2.1
    rw [shape] at headed
    simp only [Bool.and_eq_true, beq_iff_eq] at is
    refine ⟨e0, he, is.1, by rw [← headed]; exact is.2, rest, ?_⟩
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [shape]
      refine ⟨opened, rfl, rfl, fun x hx => ?_⟩
      obtain ⟨c, hc, eq⟩ := List.mem_map.1 hx
      obtain ⟨e', he', shape'⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
      refine ⟨e', he', ?_⟩
      rw [shape', ← eq]
  · cases h

/-- A point that is no header's takes the end of its one edge's chain, or joins
the ends of the chains of two edges or more, which leave different points. -/
theorem joined_shape {t : SourcePt} {r} (h : joinedOf prm src f (fnDistinct prm sp src f) t = some r) :
    (∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ Formed.headerOf e.passed = none ∧
      r.1 = (SPt.of t, .step (edgeEnd prm sp src f e).1
        (edgeEnd prm sp src f e).2)) ∨
    ∃ j fk ins, r.1 = (SPt.of t, .join j fk ins) ∧
      (∀ x ∈ ins, ∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ Formed.headerOf e.passed = none ∧
        x = (edgeEnd prm sp src f e)) ∧
      ∃ e ∈ liveEdges prm sp src f, ∃ e' ∈ liveEdges prm sp src f, e.dst = t ∧ e'.dst = t ∧ e.src ≠ e'.src := by
  have each : ∀ c ∈ (fnDistinct prm sp src f).filter fun (e, _, _, hdr) => e.dst == t && hdr.isNone,
      ∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ Formed.headerOf e.passed = none ∧
        c = EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e) := by
    intro c hc
    obtain ⟨mem, is⟩ := List.mem_filter.1 hc
    obtain ⟨e, he, eq, shape⟩ := distinct_origin prm sp src f mem
    change (c.1.dst == t && c.2.2.2.isNone) = true at is
    rw [eq, Bool.and_eq_true, beq_iff_eq] at is
    refine ⟨e, he, is.1, ?_, shape⟩
    have hdr : c.2.2.2 = none := by simpa using is.2
    rw [shape] at hdr
    rw [← (chain_facts f (sp.localInvariant f) e).2.2.1, Option.map_eq_none_iff]
    exact hdr
  have apart : (((fnDistinct prm sp src f).filter fun (e, _, _, hdr) => e.dst == t && hdr.isNone).map
      chainKey).Nodup := (List.filter_sublist.map _).nodup (distinct_keys _)
  unfold joinedOf at h
  dsimp only at h
  generalize (fnDistinct prm sp src f).filter (fun (e, _, _, hdr) => e.dst == t && hdr.isNone) = ins at each apart h
  split at h
  · cases h
  · rename_i e0 vs last hdr
    cases h
    obtain ⟨e, he, dst, headed, shape⟩ := each _ List.mem_cons_self
    refine .inl ⟨e, he, dst, headed, ?_⟩
    exact congrArg (fun c : EdgeChain σ => (SPt.of t, Into.step c.2.2.1.1 c.2.2.1.2)) shape
  · rename_i ne0 ne1
    split at h
    · rename_i fk _
      cases h
      refine .inr ⟨_, _, _, rfl, fun x hx => ?_, ?_⟩
      · obtain ⟨c, hc, eq⟩ := List.mem_map.1 hx
        obtain ⟨e, he, dst, headed, shape⟩ := each c hc
        exact ⟨e, he, dst, headed, eq.symm.trans (congrArg (fun c : EdgeChain σ => c.2.2.1) shape)⟩
      · match ins, ne0, ne1, each, apart with
        | [], ne0, _, _, _ => exact absurd rfl ne0
        | [(a, b, c, d)], _, ne1, _, _ => exact absurd rfl (ne1 a b c d)
        | c1 :: c2 :: _, _, _, each, apart =>
          obtain ⟨e, he, dst, _, shape⟩ := each c1 List.mem_cons_self
          obtain ⟨e', he', dst', _, shape'⟩ := each c2 (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨e, he, e', he', dst, dst', fun same => ?_⟩
          have k := one_edge prm sp src f he he' same (dst.trans dst'.symm)
          simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at apart
          refine apart.1.1 ?_
          have equal := same_of_nodup_map (live_keys prm sp src f) e he e' he' (Prod.ext same k)
          rw [shape, shape', equal]
    · cases h

/-! ## What the edges owe -/

/-- What a state at a point of the function has. -/
structure At (want : SPos → Nat → String → σ.Ty → Prop) (Res : SPos → Nat → State σ → Prop) (pos : SPos) (phase : Nat)
    (st : State σ) : Prop where
  wf : WF st
  typed : Typed (want pos phase) st
  res : Res pos phase st

/-- What an edge does to the types of the roots, from a state at its source.

- `acts`: with no call, its acts give what may come on the way from the source
  and let the roots `gone` leave.
- `before` and `after`: with a call, its arguments' acts give what may come on
  the way, and so do those that take its result, which let the roots `gone`
  leave. The roots of the state they start from have the types the arguments'
  acts left them. -/
structure EdgeKeeps (way : SPos → Nat → String → σ.Ty → Prop) (Res : SPos → Nat → State σ → Prop)
    (gone : List String) (e : SymEdge σ) (st : State σ) : Prop where
  acts : e.call = none → Does (e.passed ≠ []) (way e.src.pos e.src.phase) gone (Res e.dst.pos e.dst.phase) st e.acts
  before : ∀ c, e.call = some c → st.actsFormed e.acts = true → AllWanted (way e.src.pos e.src.phase) st e.acts
  after : ∀ c, e.call = some c → st.actsFormed e.acts = true → ∀ t, WF t →
    valueTy t c.info.result = some c.info.resultTy → Typed (fun r ty => (st.applyAll e.acts).rootTyOf r = some ty) t →
    Does (e.passed ≠ []) (way e.src.pos e.src.phase) gone (Res e.dst.pos e.dst.phase) t c.after

variable (sig : EntrySig σ) (c : SrcCode σ) (derives : State σ → Obligation → Bool)

/-- What the edges of a function owe, for the types its points want.

The table `S` gives the states of the points. `clean` says what the header of a
loop, at the loop's position, or a function's entry, at no position, keeps of
the types of the roots.

- `wantWay`: what a point wants may come on the way from it.
- `cleanEntry` and `cleanHead`: the first point wants what the entry keeps, and
  the point after a header what the header does.
- `left`: a type that may come on the way from an edge's source, of a root that
  does not leave on the edge, is one its target wants, and one a header it
  passes keeps.
- `binder`: a counted loop's own edge passes nothing before the header, makes no
  call, and gives the binder's root a version.
- `moved`: where the first point of one statement takes the state of another's,
  as `jump` says, what the types there are to be is the same.
- `resPlain`, `resHeader` and `resJoin`: what `Res` says beside the types is
  nothing at a statement's first point, past a header, and where two edges meet. -/
structure WalkOk (S : SPt → Option (State σ)) (jump : SPos → SPos → Prop)
    (want way : SPos → Nat → String → σ.Ty → Prop) (clean : SPos → String → σ.Ty → Prop)
    (Res : SPos → Nat → State σ → Prop) (gone : SymEdge σ → List String) : Prop where
  cleanEntry : ∀ r ty, clean [] r ty → want (entryOf f).pos (entryOf f).phase r ty
  cleanHead : ∀ e ∈ liveEdges prm sp src f, ∀ q, Formed.headerOf e.passed = some q → ∀ r ty, clean q r ty →
    want e.dst.pos e.dst.phase r ty
  wantWay : ∀ pos phase r ty, want pos phase r ty → way pos phase r ty
  stable : ∀ pos phase, Stable (Res pos phase)
  entry : ∀ r ty, (stateAtEntry σ sig).rootTyOf r = some ty → clean [] r ty
  moved : ∀ pos pos', jump pos pos' → ∀ r ty, want pos 0 r ty → want pos' 0 r ty
  resPlain : ∀ pos st, Res pos 0 st
  resHeader : ∀ e ∈ liveEdges prm sp src f, Formed.headerOf e.passed ≠ none → ∀ st, Res e.dst.pos e.dst.phase st
  resJoin : ∀ e ∈ liveEdges prm sp src f, ∀ e' ∈ liveEdges prm sp src f, e.dst = e'.dst → e.src ≠ e'.src →
    ∀ st, Res e.dst.pos e.dst.phase st
  edge : ∀ e ∈ liveEdges prm sp src f, ∀ st, S (SPt.of e.src) = some st → At want Res e.src.pos e.src.phase st →
    EdgeKeeps way Res (gone e) e st
  left : ∀ e ∈ liveEdges prm sp src f, ∀ r ty, way e.src.pos e.src.phase r ty → r ∉ gone e →
    want e.dst.pos e.dst.phase r ty ∧ ∀ q, Formed.headerOf e.passed = some q → clean q r ty
  binder : ∀ e ∈ liveEdges prm sp src f, ∀ q o b, entersOwn e q = true → Formed.headerOf e.passed = some q →
    Kernel.headerOf prm sp src f q e.dst (liveEdges prm sp src f) = some o →
    (headerInfo f settled q o).counted = some b → e.call = none ∧ (∃ rest, e.passed = .header q :: rest) ∧
      ∀ st, S (SPt.of e.src) = some st → At want Res e.src.pos e.src.phase st → st.actsFormed e.acts = true →
        ∃ ty, (st.applyAll e.acts).rootTyOf b.root = some ty

/-- What the edges of a function owe beside, for the states on the way through a
list of acts, where those have what may come on the way from their point: what
the entry and a header keep may come from the points of their walks, and an edge
that ends the activation, and a call an edge starts, give only what may come from
the source. -/
structure ListsOk (want way : SPos → Nat → String → σ.Ty → Prop) (clean : SPos → String → σ.Ty → Prop)
    (Res : SPos → Nat → State σ → Prop) : Prop where
  walks : ∀ q r ty, clean q r ty → way q 0 r ty
  exit : ∀ e ∈ exitEdges prm sp src f, ∀ st, At want Res e.src.pos e.src.phase st →
    (st.actsFormed e.acts = true → AllWanted (way e.src.pos e.src.phase) st e.acts) ∧
      ∀ c, e.call = some c → ∀ s, AllWanted (way e.src.pos e.src.phase) s c.after
  start : ∀ e ∈ liveEdges prm sp src f, ∀ x, e.start = some x → ∀ st, At want Res e.src.pos e.src.phase st →
    st.actsFormed x.1 = true → AllWanted (way e.src.pos e.src.phase) st x.1

/-- Where the state of a point of the function comes from: what its entry in the
function's code takes, or, where a member is entered from its launch alone,
the state of another statement's first point, which `jump` allows. -/
def ArisesAt (S : SPt → Option (State σ)) (jump : SPos → SPos → Prop) (P : SPt → State σ → Prop)
    (p : SPt) (st : State σ) : Prop :=
  (∃ i, (p, i) ∈ (buildFn prm sp src f settled).table ∧ TableFrom S derives P st i) ∨
  ∃ a b : SourcePt, p = SPt.of b ∧ (a.fn = f.name ∧ a.caller = none ∧ a.phase = 0) ∧
    (b.fn = f.name ∧ b.caller = none ∧ b.phase = 0) ∧ jump a.pos b.pos ∧
    ∃ s, S (SPt.of a) = some s ∧ P (SPt.of a) s ∧ Measured s st

/-- An entry of a point on the way of an edge, which no member's entrance
replaces. -/
def OnWay : Into σ SPt → Prop
  | .continuation .. | .invariant .. => True
  | _ => False

/-- A table of states over the function's code. A point may have none.

- `joins`: where the edges of one read meet, each of them has a state, and the join keeps the
  type of each root at its end.
- `induct`: what holds of a point where it holds of every earlier one, `pre`, which has with a
  point on the way of an edge those its entry takes, and of the state's own origin. -/
structure StateTable (S : SPt → Option (State σ)) (jump : SPos → SPos → Prop) : Prop where
  wf : ∀ p st, S p = some st → WF st
  came : ∀ x ∈ (buildFn prm sp src f settled).table, ∀ st, S x.1 = some st → OnWay x.2 →
    TableFrom S derives (fun _ _ => True) st x.2
  joins : ∀ p j fk ins, (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f → ∀ st, S p = some st →
    ∀ q acts, (q, acts) ∈ ins → ∃ t, S q = some t ∧ t.actsFormed acts = true ∧
      Typed (fun r ty => (t.applyAll acts).rootTyOf r = some ty) st
  induct : ∀ P : SPt → State σ → Prop,
    (∀ p st, S p = some st → ∀ pre : List SPt,
      (∀ x ∈ fnPointsOnEdges prm sp src f, x.1 = p ∨ x.1 ∈ pre → ∀ d ∈ x.2.deps, d ∈ pre) →
      (∀ q ∈ pre, ∀ s, S q = some s → P q s) →
      (p.fn = f.name → ArisesAt prm sp src f settled derives S jump P p st) → P p st) →
      ∀ p st, S p = some st → P p st

/-- The function's code is a part of a formed code. -/
structure Placed : Prop where
  formed : CodeFormed σ c derives
  wf : ∀ p st, stateAt c derives p = some st → WF st
  into : ∀ x ∈ (buildFn prm sp src f settled).table, SymCode.into c x.1 = x.2
  stated : ∀ x ∈ (buildFn prm sp src f settled).table, ∃ st, stateAt c derives x.1 = some st
  only : ∀ p ∈ SymCode.order c, p.fn = f.name → ∃ i, (p, i) ∈ (buildFn prm sp src f settled).table

variable {prm sp src f settled sig c derives} {S : SPt → Option (State σ)} {jump : SPos → SPos → Prop}

theorem Placed.came (P : Placed prm sp src f settled c derives) {x : SPt × Into σ SPt}
    (hx : x ∈ (buildFn prm sp src f settled).table) {st : State σ} (h : stateAt c derives x.1 = some st) :
    From c derives (fun _ _ => True) st x.2 := by
  have := (code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial) x.1 st h).2.1
  rwa [P.into x hx] at this

/-- The surviving type is shared by every input, including an input
excluded by the basis. The root check applies before that exclusion. -/
theorem typed_join_input (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, WF s)
    {t : State σ} (ht : t ∈ inputs) (roots : t.sameRoots (join σ j fork inputs) = true) :
    Typed (fun r ty => t.rootTyOf r = some ty) (join σ j fork inputs).readMeasures := by
  have w := wellFormed_iff.mp (joinExtends σ hl j fork inputs formed fun s hs => (wf s hs).wellFormed).1
  intro r ty hr
  rw [rootTyOf_measures hl w] at hr
  obtain ⟨v, hv, _⟩ := rootTyOf_ver hr
  have allRoots : t.hasRootsOf (join σ j fork inputs) = true := (Bool.and_eq_true_iff.mp roots).1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp allRoots (r, v) (StateProof.mem_of_lookup _ hv))
  obtain ⟨s, hs, same⟩ := rootTyOf_join hl formed wf hr
  obtain ⟨ver, hv', ht'⟩ := rootTyOf_ver same
  obtain ⟨a, b, ha, hb, eq⟩ := (JoinStages.joinFormed_parts formed).rootTy s hs t ht
    (r, ver) (StateProof.mem_of_lookup _ hv') u hu
  have tyEq : ty = b := (Option.some.inj (ht'.symm.trans ha)).trans (hl.same_ty a b eq)
  exact rootTyOf_some hu (tyEq.symm ▸ hb)

/-- Follow a specified input of an actual join row, retaining its acts
and the type of each root at that input. -/
theorem Placed.join_input (P : Placed prm sp src f settled c derives) (hl : StateLaws σ)
    {p q : SPt} {j : String} {fk : SPt} {ins : List (SPt × List (Act σ))} {n : Nat}
    {acts : List (Act σ)} {st : State σ} (state : stateAt c derives p = some st)
    (into : SymCode.into c p = .join j fk ins) (input : ins[n]? = some (q, acts)) :
    ∃ t, stateAt c derives q = some t ∧ t.actsFormed acts = true ∧
      Typed (fun r ty => (t.applyAll acts).rootTyOf r = some ty) st := by
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (FormsProof.state_made P.formed.1 state)
  have here := P.formed.2 p (states_fed c derives p st state).1
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have check := here.2
  subst eq
  rw [into] at made check
  simp only [transferRule] at made
  simp only [Into.formedIn, Bool.and_eq_true] at check
  obtain ⟨each, joined⟩ := check
  split at made
  case h_2 => cases made
  case h_1 fs sts hf hs =>
    rw [hf, hs] at joined
    change (joinFormed j fs sts && sts.all (·.knownRooted) &&
      sts.all (·.sameRoots (join σ j fs sts))) = true at joined
    obtain ⟨formed, roots⟩ := Bool.and_eq_true_iff.mp joined
    rw [Option.some.injEq] at made
    subst made
    have wfs : ∀ s ∈ sts, WF s := by
      intro s mem
      obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from ins sts hs s mem
      obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.mp eq
      have one := List.all_eq_true.mp each y hy
      change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
      rw [h0] at one
      exact applyAll_wf hl (P.wf _ _ h0) one
    obtain ⟨s, eq, place⟩ := FormsProof.mapM_get ins sts hs n _ input
    change (stateAt c derives q).map (·.applyAll acts) = some s at eq
    obtain ⟨t, atQ, rfl⟩ := Option.map_eq_some_iff.mp eq
    have one := List.all_eq_true.mp each _ (List.mem_of_getElem? input)
    change ((stateAt c derives q).map (·.actsFormed acts)).getD true = true at one
    rw [atQ] at one
    have mem := List.mem_of_getElem? place
    exact ⟨t, atQ, one, typed_join_input hl (Bool.and_eq_true_iff.mp formed).1 wfs mem
      (List.all_eq_true.mp roots _ mem)⟩

/-- The points on the way of a function's edges are of its table. -/
theorem on_table (entry : sp.entry f = some sig) {x : SPt × Into σ SPt} (hx : x ∈ fnPointsOnEdges prm sp src f) :
    x ∈ (buildFn prm sp src f settled).table := by
  rw [buildFn_table _ _ _ _ _ entry]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))

theorem Placed.states (P : Placed prm sp src f settled c derives) (hl : StateLaws σ) (entry : sp.entry f = some sig) :
    StateTable prm sp src f settled derives (stateAt c derives) jump where
  wf := P.wf
  came := fun _ hx _ h _ => (P.came hx h).comes
  joins := fun p j fk ins row st h q acts input => by
    obtain ⟨n, at_⟩ := List.getElem?_of_mem input
    exact P.join_input hl h (P.into _ (on_table entry row)) at_
  induct := fun Q each => order_induction P.formed Q fun p mem st hst from_ pre _ earlier old =>
    each p st hst pre (fun x hx atX => by
      have h := earlier _ atX
      rw [P.into x (on_table entry hx)] at h
      exact h) old fun fn => by
        obtain ⟨i, hi⟩ := P.only p mem fn
        rw [P.into (p, i) hi] at from_
        exact .inl ⟨i, hi, from_.comes⟩

/-- A read of one input transfers what that has. -/
theorem StateTable.direct (P : StateTable prm sp src f settled derives S jump) (hl : StateLaws σ)
    {Q : State σ → Prop} (stable : Stable Q) {x : SPt × Into σ SPt}
    (hx : x ∈ (buildFn prm sp src f settled).table) : ReadTransfer S Q x :=
  direct_transfer hl (derives := derives) stable fun _ _ _ _ eq st hst => by
    rw [← eq]
    exact P.came x hx st hst (by rw [eq]; trivial)

/-- A local read either follows its acts directly or reads the result of
the join recorded just before it. In the latter case the edge-specific
condition must hold where the edges meet. -/
theorem StateTable.read_transfer (P : StateTable prm sp src f settled derives S jump) (hl : StateLaws σ)
    (entry : sp.entry f = some sig) {Q : State σ → Prop} (stable : Stable Q)
    {a} (ha : a ∈ fnReads prm sp src f)
    (meeting : ∀ j n, EdgeLayout.events (fnReads prm sp src f) (fnStages prm sp src f) [a] =
      [.choose j n, .read a.key.1.1] → ∀ st, Q st) :
    ReadTransfer (fun p => S (EdgeLayout.output (fnReads prm sp src f) p)) Q
      (a.point, .invariant a.input.1 a.input.2 a.inv a.site) := by
  intro q acts inv site eq st hst
  simp only [Into.invariant.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨i, label, direct | joined⟩ := read_path entry ha
  · exact P.direct hl stable (on_table entry direct.1) _ _ i label rfl st hst
  · obtain ⟨p, j, fk, ins, n, row, input, read, log⟩ := joined
    obtain ⟨s, hs, _, kept⟩ := P.direct hl stable (on_table entry read) p [] i label rfl st hst
    obtain ⟨t, ht, formed, types⟩ := P.joins p j fk ins row s hs _ _ (List.mem_of_getElem? input)
    obtain ⟨wf, after, _⟩ := kept (P.wf p s hs)
    exact ⟨t, ht, formed, fun _ => ⟨wf, fun r ty hr => types r ty (after r ty hr),
      fun _ => meeting j n log st⟩⟩

theorem typed_measured (hl : StateLaws σ) {want : String → σ.Ty → Prop} {a b : State σ} (m : Measured a b) (w : WF a)
    (typed : Typed want a) : Typed want b :=
  (m (fun t => WF t ∧ Typed want t) (fun _ ⟨h1, h2⟩ => ⟨(readMeasures_more hl h1).wf, fun r ty hr =>
    h2 r ty ((rootTyOf_measures hl h1 r).symm.trans hr)⟩) ⟨w, typed⟩).2

theorem stable_measured (hl : StateLaws σ) {Q : State σ → Prop} (stable : Stable Q) {a b : State σ}
    (m : Measured a b) (w : WF a) (q : Q a) : Q b :=
  (m (fun t => WF t ∧ Q t) (fun _ ⟨h1, h2⟩ => ⟨(readMeasures_more hl h1).wf, stable _ _ (keeps_measures hl h1) h2⟩)
    ⟨w, q⟩).2

variable {want way : SPos → Nat → String → σ.Ty → Prop} {clean : SPos → String → σ.Ty → Prop}
  {Res : SPos → Nat → State σ → Prop} {gone : SymEdge σ → List String}

/-- The state after a call has the types its arguments' state has. -/
theorem call_typed (hl : StateLaws σ) {W : String → σ.Ty → Prop} {s u : State σ} {acts : List (Act σ)}
    {info : CallInfo σ} (w : WF s) (typed : Typed W s) (hf : s.actsFormed acts = true) (all : AllWanted W s acts)
    (apart : FactsApart (s.applyAll acts) u) (hi : info.formedIn u = true) :
    WF (callContinuation σ u info) ∧ Typed W (callContinuation σ u info) := by
  have w1 := apart.wf (applyAll_wf hl w hf)
  exact ⟨(callContinuation_quiet hl w1 hi).2, fun r ty hr =>
    apart.typed (Typed.applyAll hl w hf all typed) r ty ((rootTyOf_call hl w1 hi r).symm.trans hr)⟩

/-- After a call the roots have the types its arguments' acts left them. -/
theorem call_kept (hl : StateLaws σ) {s u : State σ} {acts : List (Act σ)} {info : CallInfo σ} (w : WF s)
    (hf : s.actsFormed acts = true) (apart : FactsApart (s.applyAll acts) u) (hi : info.formedIn u = true) :
    Typed (fun r ty => (s.applyAll acts).rootTyOf r = some ty) (callContinuation σ u info) :=
  fun r ty hr => apart.typed (want := fun r ty => (s.applyAll acts).rootTyOf r = some ty) (fun _ _ h => h) r ty
    ((rootTyOf_call hl (apart.wf (applyAll_wf hl w hf)) hi r).symm.trans hr)

theorem edge_read_transfer (hl : StateLaws σ) (P : StateTable prm sp src f settled derives S jump)
    (entry : sp.entry f = some sig) (O : WalkOk prm sp src f settled sig S jump want way clean Res gone)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) :
    ∀ x ∈ (chainOf f (sp.localInvariant f) e).2.1,
      ReadTransfer (fun p => S (EdgeLayout.output (fnReads prm sp src f) p))
        (Res e.dst.pos e.dst.phase) x := by
  rintro ⟨v, into⟩ mem q acts inv site eq
  change into = _ at eq
  subst into
  obtain ⟨a, visit, point, input, hi, hs⟩ := visit_of_slot sp f mem
  have ha := visit_mem he visit
  have transfer := P.read_transfer hl entry (O.stable e.dst.pos e.dst.phase) ha (by
    intro j n log st
    obtain ⟨u, hu, b, hb, dst, same, apart⟩ := choice_visitors entry ha log
    have target := (visit_dst visit).symm.trans dst
    rw [target]
    exact O.resJoin u hu b hb same apart st)
  rw [point, input, hi, hs] at transfer
  exact transfer q acts inv site rfl

/-- A call on an edge has a point on the way, which follows the edge's source. -/
theorem call_listed {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {call} (called : e.call = some call) :
    ∃ before info after, (e.callPoint, Into.continuation (SPt.of e.src) before info after) ∈
      fnPointsOnEdges prm sp src f := by
  obtain ⟨keep, _, shape⟩ := chainOf_some f (sp.localInvariant f) e called
  obtain ⟨_, list, _⟩ := passChain_facts f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" e.passed
    (e.callPoint, (call.after.partition keep).1) 0
    [(e.callPoint, .continuation (SPt.of e.src) e.acts call.info (call.after.partition keep).2)]
  refine ⟨e.acts, call.info, (call.after.partition keep).2, ?_⟩
  unfold fnPointsOnEdges EdgeLayout.chainPoints fnChains
  refine List.mem_filterMap.mpr ⟨(e.callPoint, Into.continuation (SPt.of e.src) e.acts call.info
    (call.after.partition keep).2), List.mem_flatMap.mpr
      ⟨chainOf f (sp.localInvariant f) e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩, rfl⟩
  rw [shape]
  dsimp only
  rw [list]
  exact List.mem_append_left _ List.mem_cons_self

theorem own_fixed {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q}
    (own : entersOwn e q = true) (headed : Formed.headerOf e.passed = some q) :
    edgeEnd prm sp src f e = (chainOf f (sp.localInvariant f) e).2.2.1 := by
  unfold edgeEnd EdgeLayout.finish
  rw [own_end he own headed]
  exact Prod.ext (output_untagged prm sp src f (p := SPt.of e.src) (by
    rw [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]; decide)) rfl

theorem retained_fixed (entry : sp.entry f = some sig) {e u : SymEdge σ}
    (shape : edgeEnd prm sp src f e = (chainOf f (sp.localInvariant f) u).2.2.1) :
    edgeEnd prm sp src f u = (chainOf f (sp.localInvariant f) u).2.2.1 := by
  unfold edgeEnd EdgeLayout.finish
  rw [← shape]
  exact Prod.ext (output_fixed (prm := prm) (src := src) entry (chainOf f (sp.localInvariant f) e).2.2.1.1) rfl

/-- An edge's chain from a state at its source: the acts before each invariant
statement give what may come on the way, and at the end the roots `gone` are
still to leave or gone. -/
theorem edge_ready (hl : StateLaws σ) (P : StateTable prm sp src f settled derives S jump)
    (O : WalkOk prm sp src f settled sig S jump want way clean Res gone) {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f)
    (entry : sp.entry f = some sig)
    (here : ∀ s, S (SPt.of e.src) = some s → At want Res e.src.pos e.src.phase s) :
    (∀ x ∈ (chainOf f (sp.localInvariant f) e).2.1, ∀ q now i site, x.2 = .invariant q now i site →
      Ready S False (way e.src.pos e.src.phase) [] (fun _ => True) (EdgeLayout.output (fnReads prm sp src f) q, now)) ∧
    Ready S False (way e.src.pos e.src.phase) (gone e) (Res e.dst.pos e.dst.phase)
      (edgeEnd prm sp src f e) := by
  have transfer := edge_read_transfer hl P entry O he
  let lookup := fun p => S (EdgeLayout.output (fnReads prm sp src f) p)
  unfold edgeEnd EdgeLayout.finish
  cases called : e.call with
  | none =>
    rw [chainOf_none f _ e called] at transfer ⊢
    refine chain_walked_at hl (lookup := lookup) (want := way e.src.pos e.src.phase) (gone := gone e) (O.stable e.dst.pos e.dst.phase) f _ _ _ e.passed _ 0 [] transfer
      (fun x hx => by cases hx) fun s hs => ?_
    change S (EdgeLayout.output (fnReads prm sp src f) (SPt.of e.src)) = some s at hs
    rw [output_untagged prm sp src f (p := SPt.of e.src) (by rw [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]; decide)] at hs
    have A := here s hs
    exact ⟨A.wf, fun r ty h => O.wantWay _ _ r ty (A.typed r ty h), (O.edge e he s hs A).acts called⟩
  | some call =>
    obtain ⟨keep, plain, shape⟩ := chainOf_some f (sp.localInvariant f) e called
    rw [shape] at transfer ⊢
    refine chain_walked_at hl (lookup := lookup) (want := way e.src.pos e.src.phase) (gone := gone e) (O.stable e.dst.pos e.dst.phase) f _ _ _ e.passed _ 0 _ transfer
      (fun x hx q now i site eq => ?_) fun s hs => ?_
    · rw [List.mem_singleton] at hx
      subst hx
      cases eq
    · obtain ⟨new, list, _⟩ := passChain_facts f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" e.passed
        (e.callPoint, (call.after.partition keep).1) 0
        [(e.callPoint, .continuation (SPt.of e.src) e.acts call.info (call.after.partition keep).2)]
      change S (EdgeLayout.output (fnReads prm sp src f) e.callPoint) = some s at hs
      rw [output_untagged prm sp src f (p := e.callPoint) (by rw [SymEdge.callPoint, tagClass_call]; decide)] at hs
      obtain ⟨s0, u, t, h0, _, hf, apart, hi, ha, apart', m⟩ :=
        P.came (e.callPoint, .continuation (SPt.of e.src) e.acts call.info (call.after.partition keep).2)
          (by
            rw [buildFn_table _ _ _ _ _ entry]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
            unfold fnPointsOnEdges EdgeLayout.chainPoints fnChains
            refine List.mem_filterMap.mpr ⟨(e.callPoint, Into.continuation (SPt.of e.src) e.acts call.info (call.after.partition keep).2), List.mem_flatMap.mpr
              ⟨chainOf f (sp.localInvariant f) e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩, ?_⟩
            · rw [shape]
              dsimp only
              rw [list]
              exact List.mem_append_left _ List.mem_cons_self
            · rfl) s hs trivial
      have A := here s0 h0
      have K := O.edge e he s0 h0 A
      obtain ⟨w2, t2⟩ := call_typed hl A.wf (fun r ty h => O.wantWay _ _ r ty (A.typed r ty h)) hf
        (K.before call called hf) apart hi
      obtain ⟨core, left, e', plain', cond⟩ := K.after call called hf _ w2
        (callContinuation_value hl (apart.wf (applyAll_wf hl A.wf hf)) hi) (call_kept hl A.wf hf apart hi)
      have off : ∀ a ∈ core, keep a = false := fun a ha => plain a (by
        by_cases none_ : e.passed = []
        · exact .inr none_
        · exact .inl (plain' none_ a ha))
      obtain ⟨e1, e2⟩ := partition_leaving e' off
      rw [e2] at ha apart'
      have ha' := ha
      rw [FormsProof.actsFormed_append, Bool.and_eq_true] at ha'
      obtain ⟨all, off, q⟩ := cond ha'.1
      have w3 := applyAll_wf hl w2 ha'.1
      have now : Pending False (way e.src.pos e.src.phase) [] (fun _ => True)
          (callContinuation σ u call.info)
          (core ++ leaving (left.filter fun r => !keep (.leave r))) :=
        ⟨w2, t2, core, _, rfl, False.elim, fun _ => ⟨all, fun _ h => by simp at h, trivial⟩⟩
      have done := now.done hl stable_true ha
      dsimp only
      rw [e1]
      refine pending_left hl (O.stable _ _) (apart'.wf done.1)
        (apart'.typed fun r ty hr => (done.2.2 r ty hr).1) (fun r hr => ?_)
        (O.stable _ _ _ _ apart'.keeps ?_) m
      · rcases off r hr with h | h
        · cases hk : keep (.leave r) with
          | true => exact .inl (List.mem_filter.2 ⟨h, hk⟩)
          | false =>
            refine .inr ((apart'.rootTyOf r).trans ?_)
            rw [applyAll_append, rootTyOf_leaving, ite_eq_left (List.mem_filter.2 ⟨h, by simp [hk]⟩)]
        · refine .inr ((apart'.rootTyOf r).trans ?_)
          rw [applyAll_append, rootTyOf_leaving, h]
          split <;> rfl
      · rw [applyAll_append]
        exact O.stable _ _ _ _ (keeps_acts hl w3 ha'.2) q

/-- A walk with no acts from a point whose state has the types `W` allows. -/
theorem still_ready (hl : StateLaws σ) (P : StateTable prm sp src f settled derives S jump) {b : SPt} {label : String}
    {rest : List Passed} {W : String → σ.Ty → Prop}
    (chainIn : ∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) b label (b, []) rest 0 []).1,
      x ∈ (buildFn prm sp src f settled).table)
    (typed : ∀ s, S b = some s → Typed W s) :
    (∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) b label (b, []) rest 0 []).1,
      ∀ q now i site, x.2 = .invariant q now i site → Ready S False W [] (fun _ => True) (q, now)) ∧
    Ready S False W [] (fun _ => True)
      (passChain (σ := σ) f (sp.localInvariant f) b label (b, []) rest 0 []).2.1 :=
  chain_walked hl stable_true f _ _ _ rest _ 0 []
    (fun x hx _ _ _ _ eq st hst => by
        rw [← eq]
        exact P.came x (chainIn x hx) st hst (by rw [eq]; trivial))
    (fun _ hx => by cases hx) fun s hs =>
      ⟨P.wf _ _ hs, typed s hs, [], [], rfl, fun _ => plain_nil, fun _ => ⟨trivial, fun _ h => by simp at h, trivial⟩⟩

/-! ## The states of the points -/

variable (f S want clean Res) in
/-- What holds of the state the walk a point is on starts from: an edge's
source's has what its point wants, and the state of a function's entry and of a
loop's header what the entry and the header keep. -/
def Base (p : SPt) : Prop := p.fn = f.name →
  (tagClass p.tag = 0 ∨ tagClass p.tag = 2 ∨ tagClass p.tag = 3 →
    ∀ s, S { p with tag := "" } = some s → At want Res p.pos p.phase s) ∧
  (tagClass p.tag = 1 → ∀ s, S { p with tag := "entry" } = some s → Typed (clean p.pos) s) ∧
  (tagClass p.tag = 4 → ∀ s, S { p with tag := "header" } = some s → Typed (clean p.pos) s)

theorem Base.move {b : SPt} {t t' : String} (h : Base f S want clean Res { b with tag := t })
    (h1 : tagClass t' = 0 ∨ tagClass t' = 2 ∨ tagClass t' = 3 → tagClass t = 0 ∨ tagClass t = 2 ∨ tagClass t = 3)
    (h2 : tagClass t' = 1 → tagClass t = 1) (h3 : tagClass t' = 4 → tagClass t = 4) :
    Base f S want clean Res { b with tag := t' } :=
  fun fn => ⟨fun k => (h fn).1 (h1 k), fun k => (h fn).2.1 (h2 k), fun k => (h fn).2.2 (h3 k)⟩

theorem base_edge {b : SPt} {t : String} (k : tagClass t = 0 ∨ tagClass t = 2 ∨ tagClass t = 3)
    (h : ∀ s, S { b with tag := "" } = some s → At want Res b.pos b.phase s) :
    Base f S want clean Res { b with tag := t } :=
  fun _ => ⟨fun _ => h, fun k' => by dsimp only at k'; omega, fun k' => by dsimp only at k'; omega⟩

theorem base_entry {b : SPt} {t : String} (k : tagClass t = 1)
    (h : ∀ s, S { b with tag := "entry" } = some s → Typed (clean b.pos) s) :
    Base f S want clean Res { b with tag := t } :=
  fun _ => ⟨fun k' => by dsimp only at k'; omega, fun _ => h, fun k' => by dsimp only at k'; omega⟩

theorem base_header {b : SPt} {t : String} (k : tagClass t = 4)
    (h : ∀ s, S { b with tag := "header" } = some s → Typed (clean b.pos) s) :
    Base f S want clean Res { b with tag := t } :=
  fun _ => ⟨fun k' => by dsimp only at k'; omega, fun k' => by dsimp only at k'; omega, fun _ => h⟩

theorem chainTag_group {k : Nat} {t : String} (h : t = "" ∨ ChainTag k t) :
    tagClass t = 0 ∨ tagClass t = 2 ∨ tagClass t = 3 := by
  rcases h with rfl | h
  · exact .inl tagClass_empty
  · exact .inr (chainTag_class h)

theorem of_tagged {p : SourcePt} (h : p.caller = none) : { SPt.of p with tag := "" } = SPt.of p := by
  rw [SPt.of_plain h]

/-- A point of a function's table that an edge's chain takes a state from
says what the state of the edge's source has. -/
theorem base_source {e : SymEdge σ} (caller : e.src.caller = none) (fn : e.src.fn = f.name) {q : SPt}
    (at' : ∃ t, q = { SPt.of e.src with tag := t } ∧ (t = "" ∨ ChainTag e.k t))
    (h : Base f S want clean Res q) :
    ∀ s, S (SPt.of e.src) = some s → At want Res e.src.pos e.src.phase s := by
  obtain ⟨t, rfl, tag⟩ := at'
  intro s hs
  have := (h fn).1 (chainTag_group tag) s (by rw [show ({ ({ SPt.of e.src with tag := t } : SPt) with tag := "" } : SPt) =
    { SPt.of e.src with tag := "" } from rfl, of_tagged caller]; exact hs)
  rw [SPt.of_plain caller] at this
  exact this

theorem rootTyOf_versionType {st : State σ} (w : WF st) {r : String} {ty : σ.Ty} (h : st.rootTyOf r = some ty) :
    st.versionType r [] = some ty := by
  obtain ⟨ver, hv, ht⟩ := rootTyOf_ver h
  obtain ⟨n, k, hn, hk⟩ := isVer_iff.1 (w.rootsVer (r, ver) (mem_of_lookup _ hv))
  rw [Extend.tyOf_of_node? hn] at ht
  obtain ⟨name, kind, t⟩ := n
  cases hk
  unfold State.versionType
  rw [hv, Option.bind_some, hn]
  exact ht

/-- The state after an edge's last acts has what its target wants. -/
theorem edge_arrives (hl : StateLaws σ) (O : WalkOk prm sp src f settled sig S jump want way clean Res gone)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {s : State σ} {acts : List (Act σ)}
    (ready : Pending False (way e.src.pos e.src.phase) (gone e) (Res e.dst.pos e.dst.phase) s acts)
    (hf : s.actsFormed acts = true) : At want Res e.dst.pos e.dst.phase (s.applyAll acts) ∧
      ∀ q, Formed.headerOf e.passed = some q → Typed (clean q) (s.applyAll acts) := by
  obtain ⟨w, q, typed⟩ := ready.done hl (O.stable _ _) hf
  have left := O.left e he
  refine ⟨⟨w, fun r ty hr => ?_, q⟩, fun q headed r ty hr => ?_⟩
  · obtain ⟨h1, h2⟩ := typed r ty hr
    exact (left r ty h1 h2).1
  · obtain ⟨h1, h2⟩ := typed r ty hr
    exact (left r ty h1 h2).2 q headed

/-- A loop's own edge ends in a state its header keeps clean. -/
theorem header_clean (hl : StateLaws σ) (O : WalkOk prm sp src f settled sig S jump want way clean Res gone)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q : SPos} {o : OpenHeader σ} (own : entersOwn e q = true)
    (headed : Formed.headerOf e.passed = some q)
    (opened : Kernel.headerOf prm sp src f q e.dst (liveEdges prm sp src f) = some o)
    (here : ∀ s, S (SPt.of e.src) = some s → At want Res e.src.pos e.src.phase s) {s : State σ}
    (hs : S (chainOf f (sp.localInvariant f) e).2.2.1.1 = some s)
    (hf : s.actsFormed (chainOf f (sp.localInvariant f) e).2.2.1.2 = true) {u : State σ}
    (apart : FactsApart (s.applyAll (chainOf f (sp.localInvariant f) e).2.2.1.2) u) (w : WF u)
    (typed : Typed (clean q) u) {h' : HeaderInfo} (count : h'.counted = (headerInfo f settled q o).counted)
    {nexts : List (State σ)} (hh : h'.formedIn u nexts = true) : Typed (clean q) (header σ derives u h') := by
  intro r ty hr
  rcases rootTyOf_header hl derives w hh hr with h | ⟨b, root, hb, rfl, hn, ht⟩
  · exact typed r ty h
  · obtain ⟨called, ⟨rest, passes⟩, has⟩ := O.binder e he q o b own headed opened (count.symm.trans hb)
    have last : (chainOf f (sp.localInvariant f) e).2.2.1 = (SPt.of e.src, e.acts) := by
      rw [chainOf_none f _ e called, passes]
      rfl
    rw [last] at hs hf apart
    obtain ⟨ty0, h0⟩ := has s hs (here s hs) hf
    have h0 := (apart.rootTyOf b.root).trans h0
    obtain ⟨rl, ru, vl, vu, tl, C⟩ := HeaderBinder.countedOk_of hl hh hb
    have e1 := C.root ty0 (rootTyOf_versionType w h0)
    have e2 : root = rl := Option.some.inj (hn.symm.trans C.nameLower)
    have e3 : u.rootTyOf rl = some tl := rootTyOf_some C.verLower C.tyLower
    rw [e2] at ht
    have e4 : ty = tl := Option.some.inj (ht.symm.trans e3)
    exact typed _ _ (by rw [h0, e1, e4])

open EdgeLayout in
private theorem earlier_read (entry : sp.entry f = some sig) {p : SPt} {pre : List SPt}
    (dep : ∀ x ∈ fnPointsOnEdges prm sp src f, x.1 = p ∨ x.1 ∈ pre → ∀ d ∈ x.2.deps, d ∈ pre)
    {a} (ha : a ∈ fnReads prm sp src f) {i} (hi : (p, i) ∈ fnPointsOnEdges prm sp src f)
    {s} (hs : s ∈ fnStages prm sp src f)
    (made : stage prm src f (fnReads prm sp src f) a.key = some s) (row : (p, i) ∈ s.points) :
    ∃ e ∈ liveEdges prm sp src f, a ∈ visits sp f e ∧ SPt.of e.src ∈ pre := by
  let rs := fnReads prm sp src f
  have before : ∀ b ∈ rs, output rs b.point ∈ pre → output rs b.input.1 ∈ pre := by
    intro b hb prev
    obtain ⟨_, _, direct | joined⟩ := read_path entry hb
    · exact dep _ direct.1 (.inr prev) _ List.mem_cons_self
    obtain ⟨q, _, fk, _, _, join, input, read, _⟩ := joined
    have hq := dep _ read (.inr prev) q List.mem_cons_self
    exact dep _ join (.inr hq) _ (List.mem_cons_of_mem fk
      (List.mem_map.mpr ⟨_, List.mem_of_getElem? input, rfl⟩))
  have atInput : output rs a.input.1 ∈ pre := by
    obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
    · rw [direct] at row
      rw [List.mem_singleton.mp row] at hi
      exact dep _ hi (.inl (congrArg Prod.fst (List.mem_singleton.mp row)).symm) _ List.mem_cons_self
    obtain ⟨q, j, fk, ins, n, shape, input, _⟩ := joined
    have join : (q, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f :=
      stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
        (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩)
    have hq : q = p ∨ q ∈ pre := by
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · exact .inl (congrArg Prod.fst eq).symm
      have eq := List.mem_singleton.mp row
      rw [eq] at hi
      exact .inr (dep _ hi (.inl (congrArg Prod.fst eq).symm) q List.mem_cons_self)
    exact dep _ join hq _ (List.mem_cons_of_mem fk (List.mem_map.mpr ⟨_, List.mem_of_getElem? input, rfl⟩))
  obtain ⟨e, he, visit⟩ := visit_origin ha
  refine ⟨e, he, visit, ?_⟩
  let last := (chainOf f (sp.localInvariant f) e).2.2.1
  have walk : ∀ l : List (EdgeLayout.Occurrence σ), orderedReads last l → (∀ b ∈ l, b ∈ rs) →
      a ∈ l → output rs (nextInput last l).1 ∈ pre := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons b l ih =>
      intro order sub mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact atInput
      obtain ⟨head, rest⟩ := order
      have prev := ih rest (fun _ h => sub _ (List.mem_cons_of_mem _ h)) tail
      rw [head] at prev
      exact before b (sub _ List.mem_cons_self) prev
  obtain ⟨order, first⟩ := edge_order f (sp.localInvariant f) e
  have start := walk _ order (fun _ h => visit_mem he h) visit
  have plain : tagClass (if e.call.isSome then e.callPoint else SPt.of e.src).tag ≠ 3 := by
    split
    · rw [SymEdge.callPoint, tagClass_call]; decide
    · rw [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]; decide
  unfold last rs at start
  rw [first, output_untagged prm sp src f plain] at start
  cases called : e.call with
  | none =>
    rw [called] at start
    exact start
  | some call =>
    rw [called] at start
    obtain ⟨_, _, _, listed⟩ := call_listed he called
    exact dep _ listed (.inr start) _ List.mem_cons_self

/-- A point of a function's code says what the state its walk starts from
has. -/
theorem base_all (hl : StateLaws σ) (P : StateTable prm sp src f settled derives S jump)
    (entry : sp.entry f = some sig)
    (O : WalkOk prm sp src f settled sig S jump want way clean Res gone) :
    ∀ p st, S p = some st → Base f S want clean Res p := by
  have table := buildFn_table prm sp src f settled entry
  have entryIn : ∀ x ∈ (entryChain (σ := σ) (sp.localInvariant f) f).1, x ∈ (buildFn prm sp src f settled).table := by
    intro x hx
    rw [table]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ hx)))))
  have tagged : ∀ e : SymEdge σ, e.src.caller = none → ∃ t, SPt.of e.src = { SPt.of e.src with tag := t } ∧
      (t = "" ∨ ChainTag e.k t) := fun e caller => ⟨"", (of_tagged caller).symm, .inl rfl⟩
  have same : ∀ {p : SPt} {s s' : State σ}, S p = some s → S p = some s' → s = s' :=
    fun h h' => Option.some.inj (h.symm.trans h')
  refine P.induct (fun p _ => Base f S want clean Res p) ?_
  intro p st hst pre earlier old came fn
  refine (?_ : Base f S want clean Res p) fn
  rcases came fn with ⟨i, hi, from_⟩ |
    ⟨a, b, rfl, ⟨afn, acaller, aphase⟩, ⟨_, bcaller, bphase⟩, jumps, s, hs, base, m⟩
  rotate_left
  · -- Another statement's first point takes the state.
    have A := (base (by rw [SPt.of_plain acaller]; exact afn)).1
      (.inl (by rw [SPt.of_plain acaller]; exact tagClass_empty)) s (by rw [of_tagged acaller]; exact hs)
    rw [SPt.of_plain acaller] at A
    rw [← of_tagged bcaller]
    refine base_edge (.inl tagClass_empty) fun s' hs' => ?_
    rw [of_tagged bcaller] at hs'
    have eq := same hst hs'
    subst eq
    rw [SPt.of_plain bcaller]
    refine ⟨P.wf _ _ hst, typed_measured hl m A.wf fun r ty hr => ?_, ?_⟩
    · have want := A.typed r ty hr
      dsimp only at want ⊢
      rw [aphase] at want
      rw [bphase]
      exact O.moved _ _ jumps r ty want
    · dsimp only
      rw [bphase]
      exact O.resPlain _ _
  have hi' := hi
  rw [table] at hi
  rcases List.mem_append.1 hi with hi | hi
  rcases List.mem_append.1 hi with hi | hi
  rcases List.mem_append.1 hi with hi | hi
  rcases List.mem_append.1 hi with hi | hi
  · -- The entry's points.
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_cons.1 hi with eq | hi
      · cases eq
        refine base_entry (b := { fn := f.name, pos := [], tag := "entry" }) (t := "entry") tagClass_entry
          fun s hs => ?_
        have eq := same hst hs
        subst eq
        exact typed_measured hl from_.2 (wellFormed_iff.1 ((transfersExtend σ derives hl).1 sig from_.1)) O.entry
      · obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
            (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        have at' := hi
        unfold entryChain at at'
        rw [list, List.nil_append] at at'
        obtain ⟨n, _, eq⟩ := keys _ at'
        dsimp only at eq
        obtain ⟨came, _⟩ := passChain_from (σ := σ)
          (fun q => ∃ t, q = ({ fn := f.name, pos := [], tag := t } : SPt) ∧ tagClass t = 1)
          f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
          (fun n => ⟨_, rfl, tagClass_entryInvariant n⟩) (entryWith f).2
          ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] ⟨_, rfl, tagClass_entry⟩
        rcases came _ hi with none' | ⟨q, now, inv, site, eq', t, rfl, tag⟩
        · cases none'
        · dsimp only at eq'
          subst eq'
          obtain ⟨_, _, _, base, _⟩ := from_
          rw [eq]
          refine base.move (b := { fn := f.name, pos := [], tag := "entry" }) (t := t) (fun k => ?_) (fun _ => tag)
            fun k => absurd ((tagClass_entryInvariant n).symm.trans k) (by decide)
          rcases k with k | k | k <;> exact absurd ((tagClass_entryInvariant n).symm.trans k) (by decide)
    · -- The first point.
      cases List.mem_singleton.1 hi
      obtain ⟨e0fn, e0caller, _⟩ := entry_point f
      obtain ⟨s, u, hs, base, hf, apart, m⟩ := from_
      obtain ⟨_, t, eq, tag⟩ := passChain_from (σ := σ)
        (fun q => ∃ t, q = ({ fn := f.name, pos := [], tag := t } : SPt) ∧ tagClass t = 1)
        f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (fun n => ⟨_, rfl, tagClass_entryInvariant n⟩) (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] ⟨_, rfl, tagClass_entry⟩
      have base' : Base f S want clean Res { fn := f.name, pos := [], tag := t } := eq ▸ base
      have ready := (still_ready hl P entryIn ((base' rfl).2.1 tag)).2 s hs
      obtain ⟨w, _, typed⟩ := ready.done hl stable_true hf
      rw [← of_tagged e0caller]
      refine base_edge (.inl tagClass_empty) fun s' hs' => ?_
      rw [of_tagged e0caller] at hs'
      have eq := same hst hs'
      subst eq
      rw [SPt.of_plain e0caller]
      exact ⟨P.wf _ _ hst, typed_measured hl m (apart.wf w)
        (apart.typed fun r ty hr => O.cleanEntry r ty (typed r ty hr).1), by
          dsimp only
          rw [entry_phase]
          exact O.resPlain _ _⟩
  · -- The points of the chains.
    rcases assigned_stage entry hi with ⟨e, he, raw, _, _, _, eq⟩ | ⟨a, ha, point, stage, hs, made, row⟩
    · obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
      obtain ⟨t, atP, tag⟩ := (chain_facts f (sp.localInvariant f) e).1 _ raw
      dsimp only at eq atP
      subst i
      obtain ⟨_, _, _, _, base, _⟩ := from_
      rw [atP]
      refine base_edge (chainTag_group (.inr tag)) fun s hs => ?_
      rw [of_tagged caller] at hs
      rw [SPt.of_plain caller]
      exact base_source caller efn (tagged e caller) base s hs
    obtain ⟨e, he, visit, prior⟩ := earlier_read entry earlier ha hi hs made row
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    have on : OnWalk e p := by
      unfold visits EdgeLayout.occurrences at visit
      obtain ⟨_, _, ⟨v, input, inv, site⟩, slot, rfl⟩ := zip_origin _ _ _ _ visit
      obtain ⟨x, hx, hit⟩ := List.mem_filterMap.mp slot
      have key : x.1 = v := by
        unfold EdgeLayout.readSlot at hit
        split at hit <;> first | cases hit; rfl | contradiction
      exact onWalk_of_key (List.mem_map.mpr ⟨x, hx, key.trans point⟩)
    have source : ∀ s, S (SPt.of e.src) = some s → At want Res e.src.pos e.src.phase s :=
      fun s hs => base_source caller efn (tagged e caller) (old _ prior s hs) s hs
    obtain ⟨t, eq, tag⟩ := on
    rw [eq]
    refine base_edge (chainTag_group (.inr tag)) fun s h => ?_
    rw [of_tagged caller] at h
    rw [SPt.of_plain caller]
    exact source s h
  · -- A header's points.
    obtain ⟨part, hp, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, he, own, headed, rest, o, opened, shape, _⟩ := headerPart_shape prm sp src f settled found
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    have headIn : ∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
        ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).1, x ∈ (buildFn prm sp src f settled).table := by
      intro x hx
      rw [table]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, hp, ?_⟩)))
      rw [shape]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    obtain ⟨came, t, last, tag⟩ := passChain_from (σ := σ)
      (fun p => ∃ t, p = ({ fn := f.name, pos := q, tag := t } : SPt) ∧ tagClass t = 4)
      f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
      (fun n => ⟨_, rfl, tagClass_headerInvariant n⟩) rest
      ({ fn := f.name, pos := q, tag := "header" }, []) 0 [] ⟨_, rfl, tagClass_header⟩
    rw [shape] at hi
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_cons.1 hi with eq | hi
      · -- The header.
        cases eq
        obtain ⟨nexts, s, u, h', hs, base, hf, apart, count, hh, m⟩ := from_
        have source := base_source caller efn (chain_from
          (fun q => ∃ t, q = { SPt.of e.src with tag := t } ∧ (t = "" ∨ ChainTag e.k t)) f
          (sp.localInvariant f) e (tagged e caller) fun t h => ⟨t, rfl, .inr h⟩).2 base
        have ready := (edge_ready hl P O he entry source).2
        rw [own_fixed he own headed] at ready
        have ready := ready s hs
        have w := apart.wf (ready.done hl (O.stable _ _) hf).1
        have typed := apart.typed ((edge_arrives hl O he ready hf).2 q headed)
        have clean' := header_clean (derives := derives) hl O he own headed opened source hs hf apart w typed count.counted hh
        refine base_header (b := { fn := f.name, pos := q, tag := "header" }) (t := "header") tagClass_header
          fun s' hs' => ?_
        have eq := same hst hs'
        subst eq
        exact typed_measured hl m (wellFormed_iff.1
          ((transfersExtend σ derives hl).2.2.2.1 _ _ nexts w.wellFormed hh).2.2.2.2.2) clean'
      · -- The invariant statements after it.
        obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
            rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
        have at' := hi
        rw [list, List.nil_append] at at'
        obtain ⟨n, _, eq⟩ := keys _ at'
        dsimp only at eq
        rcases came _ hi with none' | ⟨q', now, inv, site, eq', t, rfl, tag⟩
        · cases none'
        · dsimp only at eq'
          subst eq'
          obtain ⟨_, _, _, base, _⟩ := from_
          rw [eq]
          refine base.move (b := { fn := f.name, pos := q, tag := "header" }) (t := t) (fun k => ?_)
            (fun k => absurd ((tagClass_headerInvariant n).symm.trans k) (by decide)) fun _ => tag
          rcases k with k | k | k <;> exact absurd ((tagClass_headerInvariant n).symm.trans k) (by decide)
    · -- The point after the header's walk.
      cases List.mem_singleton.1 hi
      obtain ⟨_, dfn, dcaller, _⟩ := live_arrives prm sp src f e he
      obtain ⟨s, u, hs, base, hf, apart, m⟩ := from_
      have base' : Base f S want clean Res { fn := f.name, pos := q, tag := t } := last ▸ base
      have ready := (still_ready hl P headIn ((base' rfl).2.2 tag)).2 s hs
      obtain ⟨w, _, typed⟩ := ready.done hl stable_true hf
      rw [← of_tagged dcaller]
      refine base_edge (.inl tagClass_empty) fun s' hs' => ?_
      rw [of_tagged dcaller] at hs'
      have eq := same hst hs'
      subst eq
      rw [SPt.of_plain dcaller]
      exact ⟨P.wf _ _ hst, typed_measured hl m (apart.wf w)
        (apart.typed fun r ty hr => O.cleanHead e he q headed r ty (typed r ty hr).1),
        O.resHeader e he (by rw [headed]; simp) _⟩
  · -- A point that is no header's.
    obtain ⟨r, hr, eq⟩ := List.mem_map.1 hi
    obtain ⟨t, ht, is⟩ := List.mem_filterMap.1 hr
    have rawArrive : ∀ e ∈ liveEdges prm sp src f, edgeEnd prm sp src f e = (chainOf f (sp.localInvariant f) e).2.2.1 → ∀ s,
        S (chainOf f (sp.localInvariant f) e).2.2.1.1 = some s →
        Base f S want clean Res (chainOf f (sp.localInvariant f) e).2.2.1.1 →
        s.actsFormed (chainOf f (sp.localInvariant f) e).2.2.1.2 = true →
        At want Res e.dst.pos e.dst.phase (s.applyAll (chainOf f (sp.localInvariant f) e).2.2.1.2) := by
      intro e he fixed s hs base hf
      obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
      have source := base_source caller efn (chain_from
        (fun q => ∃ t, q = { SPt.of e.src with tag := t } ∧ (t = "" ∨ ChainTag e.k t)) f
        (sp.localInvariant f) e (tagged e caller) fun t h => ⟨t, rfl, .inr h⟩).2 base
      have ready := (edge_ready hl P O he entry source).2
      rw [fixed] at ready
      exact (edge_arrives hl O he (ready s hs) hf).1
    have arrive : ∀ e ∈ liveEdges prm sp src f, ∀ s,
        S (edgeEnd prm sp src f e).1 = some s →
        Base f S want clean Res (edgeEnd prm sp src f e).1 →
        s.actsFormed (edgeEnd prm sp src f e).2 = true →
        At want Res e.dst.pos e.dst.phase (s.applyAll (edgeEnd prm sp src f e).2) := by
      intro e he s hs base hf
      obtain ⟨u, hu, dst, shape⟩ := end_origin entry he
      rw [shape] at hs base hf ⊢
      rw [← dst]
      exact rawArrive u hu (retained_fixed entry shape) s hs base hf
    have fin : ∀ (s : State σ), t.caller = none → Measured s st → At want Res t.pos t.phase s →
        Base f S want clean Res (SPt.of t) := by
      intro s caller m A
      rw [← of_tagged caller]
      refine base_edge (.inl tagClass_empty) fun s' hs' => ?_
      rw [of_tagged caller] at hs'
      have key := joined_key prm src f _ is
      rw [eq] at key
      dsimp only at key
      rw [key] at hst
      have eq := same hst hs'
      subst eq
      rw [SPt.of_plain caller]
      exact ⟨P.wf _ _ hst, typed_measured hl m A.wf A.typed, stable_measured hl (O.stable _ _) m A.wf A.res⟩
    have over : ∀ {pos phase} {s u : State σ}, At want Res pos phase s → FactsApart s u → At want Res pos phase u :=
      fun A apart => ⟨apart.wf A.wf, apart.typed A.typed, O.stable _ _ _ _ apart.keeps A.res⟩
    rcases joined_shape prm sp src f is with ⟨e, he, dst, _, one⟩ | ⟨j, fk, ins, one, each, e, he, e', he', dst, dst', ne⟩
    · rw [one] at eq
      cases eq
      obtain ⟨s, u, hs, base, hf, apart, m⟩ := from_
      obtain ⟨_, _, dcaller, _⟩ := live_arrives prm sp src f e he
      subst dst
      exact fin _ dcaller m (over (arrive e he s hs base hf) apart)
    · rw [one] at eq
      cases eq
      obtain ⟨fs, sts, hj, inputs, m⟩ := from_
      obtain ⟨_, _, dcaller, _⟩ := live_arrives prm sp src f e he
      subst dst
      have all : ∀ s ∈ sts, At want Res e.dst.pos e.dst.phase s := by
        intro s hs
        obtain ⟨x, hx, s0, h0, base, hf, apart⟩ := inputs s hs
        obtain ⟨e1, he1, dst1, _, rfl⟩ := each x hx
        rw [← dst1]
        exact over (arrive e1 he1 s0 h0 base hf) apart
      refine fin _ dcaller m ⟨wellFormed_iff.1 ((transfersExtend σ derives hl).2.2.2.2.2.2 j fs sts hj
        fun s hs => (all s hs).wf.wellFormed).1, fun r ty hr => ?_, O.resJoin e he e' he' dst'.symm ne _⟩
      obtain ⟨s, hs, h⟩ := rootTyOf_join hl hj (fun s hs => (all s hs).wf) hr
      exact (all s hs).typed r ty h
  · -- The ends of the activations.
    obtain ⟨r, hr, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    have here := (List.mem_filter.1 he).1
    rw [fnEdges_eq] at here
    obtain ⟨_, efn, caller, _⟩ := edge_at prm sp src f (List.mem_filter.1 here).1
    have end' : ∀ k : Nat, Base f S want clean Res { SPt.of e.src with tag := s!"exit {k}" } := fun k _ => by
      dsimp only
      rw [tagClass_exit]
      exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton, Prod.mk.injEq] at hi
        rw [hi.1]
        exact end' e.k
      | some call =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
        rcases hi with ⟨hp, hi⟩ | ⟨hp, _⟩
        · subst hi
          obtain ⟨_, _, _, _, base, _⟩ := from_
          have source := base_source caller efn (tagged e caller) base
          rw [hp]
          refine base_edge (.inr (.inl (tagClass_call e.k))) fun s hs => ?_
          rw [of_tagged caller] at hs
          have A := source s hs
          rw [SPt.of_plain caller]
          exact A
        · rw [hp]
          exact end' e.k

/-! ## The lists of acts -/

variable (f want) in
/-- Every state on the way through a list of acts from a point of the function
has the types the point wants. -/
def Fine (x : SPt × Option (State σ) × List (Act σ)) : Prop :=
  x.1.fn = f.name ∧ ∀ st, x.2.1 = some st → st.actsFormed x.2.2 = true → ∀ pre post, x.2.2 = pre ++ post →
    WF (st.applyAll pre) ∧ Typed (want x.1.pos x.1.phase) (st.applyAll pre)

theorem fine_acts (hl : StateLaws σ) {p : SPt} {o : Option (State σ)} {acts : List (Act σ)} (fn : p.fn = f.name)
    (h : ∀ s, o = some s → s.actsFormed acts = true →
      WF s ∧ Typed (want p.pos p.phase) s ∧ AllWanted (want p.pos p.phase) s acts) : Fine f want (p, o, acts) := by
  refine ⟨fn, fun st hs hf pre post e => ?_⟩
  dsimp only at hs hf e
  obtain ⟨w, typed, all⟩ := h st hs hf
  refine ⟨?_, typed_along hl w typed all e hf⟩
  rw [e, FormsProof.actsFormed_append, Bool.and_eq_true] at hf
  exact applyAll_wf hl w hf.1

theorem Ready.fine (hl : StateLaws σ) {passes : Prop} {W : String → σ.Ty → Prop} {off : List String} {Q : State σ → Prop}
    {x : SPt × List (Act σ)} (h : Ready S passes W off Q x) (fn : x.1.fn = f.name)
    (imp : ∀ r ty, W r ty → want x.1.pos x.1.phase r ty) : Fine f want (x.1, S x.1, x.2) := by
  refine ⟨fn, fun st hs hf pre post e => ?_⟩
  dsimp only at hs hf e
  have K := h st hs
  refine ⟨?_, fun r ty hr => imp r ty (K.along hl e hf r ty hr)⟩
  rw [e, FormsProof.actsFormed_append, Bool.and_eq_true] at hf
  exact applyAll_wf hl K.wf hf.1

variable (S) in
/-- A list of acts an entry of a table takes, with its point and the state
before it. After a call that is the state its writes and result leave. -/
def EntryList (into : Into σ SPt) (x : SPt × Option (State σ) × List (Act σ)) : Prop :=
  match into with
  | .entry _ => False
  | .step p acts | .header p acts _ | .invariant p acts _ _ => x = (p, S p, acts)
  | .join _ _ inputs => ∃ y ∈ inputs, x = (y.1, S y.1, y.2)
  | .continuation p before info after => x = (p, S p, before) ∨
      ∃ s u, S p = some s ∧ s.actsFormed before = true ∧ FactsApart (s.applyAll before) u ∧ info.formedIn u = true ∧
        x = (p, some (callContinuation σ u info), after)

variable (c derives) in
/-- The same lists of a code that has its own states. -/
def entryLists : Into σ SPt → List (SPt × Option (State σ) × List (Act σ))
  | .entry _ => []
  | .step p acts | .header p acts _ | .invariant p acts _ _ => [(p, stateAt c derives p, acts)]
  | .join _ _ inputs => inputs.map fun x => (x.1, stateAt c derives x.1, x.2)
  | .continuation p before info after =>
    [(p, stateAt c derives p, before),
      (p, (stateAt c derives p).map fun st => callContinuation σ (st.applyAll before) info, after)]

theorem Placed.lists (P : Placed prm sp src f settled c derives) {t : SPt × Into σ SPt}
    (ht : t ∈ (buildFn prm sp src f settled).table) {x : SPt × Option (State σ) × List (Act σ)}
    (hx : x ∈ entryLists c derives t.2) : EntryList (stateAt c derives) t.2 x := by
  obtain ⟨st, hst⟩ := P.stated t ht
  have came := P.came ht hst
  obtain ⟨q, i⟩ := t
  cases i with
  | entry sig => cases hx
  | join j fork inputs =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, rfl⟩
  | continuation p before info after =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.1 hx
      obtain ⟨s, hs, _, hf, hi, _, _⟩ := came
      exact .inr ⟨s, _, hs, hf, .refl _, hi, by rw [hs]; rfl⟩
  | step p acts =>
    have eq := List.mem_singleton.1 hx
    exact eq
  | header p acts h =>
    have eq := List.mem_singleton.1 hx
    exact eq
  | invariant p acts inv site =>
    have eq := List.mem_singleton.1 hx
    exact eq

/-- Every state on the way through a list of acts of a function's code has the
types that may come on the way from its point. -/
theorem lists_typed (hl : StateLaws σ) (P : StateTable prm sp src f settled derives S jump)
    (entry : sp.entry f = some sig)
    (O : WalkOk prm sp src f settled sig S jump want way clean Res gone)
    (L : ListsOk prm sp src f want way clean Res) :
    (∀ t ∈ (buildFn prm sp src f settled).table, ∀ x, EntryList S t.2 x → Fine f way x) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, Fine f way (x.1, S x.1, x.2)) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, Fine f way (s.1, S s.1, s.2.1) := by
  have table := buildFn_table prm sp src f settled entry
  have base := base_all hl P entry O
  have entryIn : ∀ x ∈ (entryChain (σ := σ) (sp.localInvariant f) f).1, x ∈ (buildFn prm sp src f settled).table := by
    intro x hx
    rw [table]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ hx)))))
  have source : ∀ p : SourcePt, p.caller = none → p.fn = f.name → ∀ s, S (SPt.of p) = some s →
      At want Res p.pos p.phase s := by
    intro p caller fn s hs
    have := (base _ s hs (by rw [SPt.of_plain caller]; exact fn)).1 (.inl (by rw [SPt.of_plain caller]; exact tagClass_empty)) s
      (by rw [of_tagged caller]; exact hs)
    rw [SPt.of_plain caller] at this
    exact this
  -- What the points of an edge's chain share with its source.
  have shares : ∀ e ∈ liveEdges prm sp src f, (fun q : SPt => q.fn = f.name ∧ q.pos = e.src.pos ∧ q.phase = e.src.phase)
        (SPt.of e.src) ∧ ∀ t, ChainTag e.k t →
      (fun q : SPt => q.fn = f.name ∧ q.pos = e.src.pos ∧ q.phase = e.src.phase) { SPt.of e.src with tag := t } := by
    intro e he
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    rw [SPt.of_plain caller]
    exact ⟨⟨efn, rfl, rfl⟩, fun _ _ => ⟨efn, rfl, rfl⟩⟩
  have wayed : ∀ {pos phase} {s : State σ}, At want Res pos phase s → Typed (way pos phase) s :=
    fun A r ty h => O.wantWay _ _ r ty (A.typed r ty h)
  have ready := fun e (he : e ∈ liveEdges prm sp src f) =>
    edge_ready hl P O he entry (source e.src (live_at prm sp src f he).2.2 (live_at prm sp src f he).2.1)
  have readFine : ∀ a ∈ fnReads prm sp src f,
      let z := EdgeLayout.readInput (fnReads prm sp src f) a
      Fine f way (z.1, S z.1, z.2) := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    have R := (ready e he).1 _ row _ _ _ _ rfl
    have fixed : EdgeLayout.output (fnReads prm sp src f) b.input.1 = b.input.1 := by
      rw [← raw]
      exact output_fixed entry a.input.1
    rw [fixed] at R
    rcases (chain_from (fun q : SPt => q.fn = f.name ∧ q.pos = e.src.pos ∧ q.phase = e.src.phase)
        f (sp.localInvariant f) e (shares e he).1 (shares e he).2).1 _ row with
      ⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq, fn, pos, phase⟩
    · cases eq
    · simp only [Into.invariant.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      rw [raw]
      exact R.fine hl fn fun r ty h => by rw [pos, phase]; exact h
  have joinFine : ∀ p j fk ins, (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f →
      Fine f way (p, S p, []) := by
    intro p j fk ins row
    obtain ⟨_, a, ha, point, n, slot⟩ := staged_join entry row
    obtain ⟨e, he, _, _, _, raw⟩ := read_origin prm sp src f ha
    obtain ⟨t, atP, tag⟩ := (chain_facts f (sp.localInvariant f) e).1 _ raw
    have loc : p.fn = f.name ∧ p.pos = e.src.pos ∧ p.phase = e.src.phase := by
      rw [← point, show a.point = _ from atP]
      exact (shares e he).2 t tag
    refine fine_acts hl loc.1 fun s hs _ => ?_
    obtain ⟨u, hu, hf, types⟩ := P.joins p j fk ins row s hs _ _ (List.mem_of_getElem? slot)
    have K := ((ready e he).1 _ raw _ _ _ _ rfl u hu).done hl stable_true hf
    refine ⟨P.wf _ _ hs, ?_, ?_⟩
    · rw [loc.2.1, loc.2.2]
      exact fun r ty h => (K.2.2 r ty (types r ty h)).1
    · exact trivial
  have ends : ∀ e ∈ liveEdges prm sp src f, edgeEnd prm sp src f e = (chainOf f (sp.localInvariant f) e).2.2.1 → Fine f way ((chainOf f (sp.localInvariant f) e).2.2.1.1,
      S (chainOf f (sp.localInvariant f) e).2.2.1.1, (chainOf f (sp.localInvariant f) e).2.2.1.2) := by
    intro e he fixed
    obtain ⟨fn, pos, phase⟩ := (chain_from (fun q : SPt => q.fn = f.name ∧ q.pos = e.src.pos ∧ q.phase = e.src.phase)
      f (sp.localInvariant f) e (shares e he).1 (shares e he).2).2
    have atEnd := (ready e he).2
    rw [fixed] at atEnd
    exact atEnd.fine hl fn fun r ty h => by rw [pos, phase]; exact h
  have retained : ∀ e ∈ liveEdges prm sp src f, Fine f way ((edgeEnd prm sp src f e).1,
      S (edgeEnd prm sp src f e).1, (edgeEnd prm sp src f e).2) := by
    intro e he
    obtain ⟨u, hu, _, shape⟩ := end_origin entry he
    rw [shape]
    exact ends u hu (retained_fixed entry shape)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    rw [table] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · -- The entry's points.
      have R := still_ready hl P entryIn fun s hs => (base _ s hs rfl).2.1 tagClass_entry s hs
      obtain ⟨came, last⟩ := passChain_from (σ := σ) (fun q => q.fn = f.name ∧ q.pos = [] ∧ q.phase = 0)
        f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (fun n => ⟨rfl, rfl, rfl⟩) (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        ⟨rfl, rfl, rfl⟩
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact (hx : False).elim
        · rcases came _ ht with none' | ⟨p, now, inv, site, eq, fn, pos, phase⟩
          · cases none'
          · rw [eq] at hx
            have hx : x = (p, S p, now) := hx
            subst hx
            exact (R.1 _ ht p now inv site eq).fine hl fn fun r ty h => by rw [pos, phase]; exact L.walks _ r ty h
      · cases List.mem_singleton.1 ht
        obtain rfl : x = _ := hx
        exact R.2.fine hl last.1 fun r ty h => by rw [last.2.1, last.2.2]; exact L.walks _ r ty h
    · -- The points of the chains.
      rcases assigned_stage entry ht with ⟨e, he, raw, _, _, _, cont⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
        rcases (chain_from (fun q : SPt => q.fn = f.name ∧ q.pos = e.src.pos ∧ q.phase = e.src.phase)
          f (sp.localInvariant f) e (shares e he).1 (shares e he).2).1 _ raw with
          ⟨call, keep, called, _, plain, eq⟩ | ⟨q, now, inv, site, eq, fn, pos, phase⟩
        · rw [eq] at hx
          have ofFn : (SPt.of e.src).fn = f.name := by rw [SPt.of_plain caller]; exact efn
          rcases hx with hx | ⟨s0, u, h0, hf, apart, hi, hx⟩
          · subst hx
            refine fine_acts hl ofFn fun s hs hf => ?_
            have A := source e.src caller efn s hs
            rw [SPt.of_plain caller]
            exact ⟨A.wf, wayed A, (O.edge e he s hs A).before call called hf⟩
          · subst hx
            refine fine_acts hl ofFn fun s hs ha => ?_
            cases hs
            have A := source e.src caller efn s0 h0
            have K := O.edge e he s0 h0 A
            rw [SPt.of_plain caller]
            obtain ⟨w, typed⟩ := call_typed hl A.wf (wayed A) hf (K.before call called hf) apart hi
            obtain ⟨core, left, e', plain', cond⟩ := K.after call called hf _ w
              (callContinuation_value hl (apart.wf (applyAll_wf hl A.wf hf)) hi) (call_kept hl A.wf hf apart hi)
            have e2 := (partition_leaving e' fun a ha => plain a (by
              by_cases none_ : e.passed = []
              · exact .inr none_
              · exact .inl (plain' none_ a ha))).2
            rw [e2] at ha ⊢
            rw [FormsProof.actsFormed_append, Bool.and_eq_true] at ha
            exact ⟨w, typed, AllWanted.append.2 ⟨(cond ha.1).1, leaving_wanted _ _⟩⟩
        · rw [cont] at eq
          cases eq
      · obtain ⟨i, site, direct | joined⟩ := stage_slot entry ha made
        · rw [direct] at row
          rw [List.mem_singleton.mp row] at hx
          obtain rfl : x = _ := hx
          exact readFine a ha
        obtain ⟨p, j, fk, ins, _, shape, _, _, inputs⟩ := joined
        rw [shape] at row
        rcases List.mem_cons.mp row with eq | row
        · rw [eq] at hx
          obtain ⟨z, hz, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := inputs z hz
          exact readFine b hb
        · rw [List.mem_singleton.mp row] at hx
          obtain rfl : x = _ := hx
          exact joinFine p j fk ins (stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
            (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩))
    · -- A header's points.
      obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, own, headed, rest, o, _, shape, _⟩ := headerPart_shape prm sp src f settled found
      have headIn : ∀ x ∈ (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" }
          "header" ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).1,
          x ∈ (buildFn prm sp src f settled).table := by
        intro x hx
        rw [table]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨part, hp, ?_⟩)))
        rw [shape]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
      have R := still_ready hl P headIn fun s hs => (base _ s hs rfl).2.2 tagClass_header s hs
      obtain ⟨came, last⟩ := passChain_from (σ := σ) (fun p => p.fn = f.name ∧ p.pos = q ∧ p.phase = 0)
        f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
        (fun n => ⟨rfl, rfl, rfl⟩) rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 [] ⟨rfl, rfl, rfl⟩
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          obtain rfl : x = _ := hx
          exact ends e he (own_fixed he own headed)
        · rcases came _ ht with none' | ⟨p, now, inv, site, eq, fn, pos, phase⟩
          · cases none'
          · rw [eq] at hx
            have hx : x = (p, S p, now) := hx
            subst hx
            exact (R.1 _ ht p now inv site eq).fine hl fn fun r ty h => by rw [pos, phase]; exact L.walks _ r ty h
      · cases List.mem_singleton.1 ht
        obtain rfl : x = _ := hx
        exact R.2.fine hl last.1 fun r ty h => by rw [last.2.1, last.2.2]; exact L.walks _ r ty h
    · -- A point that is no header's.
      obtain ⟨r, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, is⟩ := List.mem_filterMap.1 hr
      subst eq
      rcases joined_shape prm sp src f is with ⟨e, he, _, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
      · rw [one] at hx
        obtain rfl : x = _ := hx
        exact retained e he
      · rw [one] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨e, he, _, _, rfl⟩ := each y hy
        exact retained e he
    · -- The ends of the activations.
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      have here := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at here
      obtain ⟨_, efn, caller, _⟩ := edge_at prm sp src f (List.mem_filter.1 here).1
      have ofFn : (SPt.of e.src).fn = f.name := by rw [SPt.of_plain caller]; exact efn
      have own : Fine f way (SPt.of e.src, S (SPt.of e.src), e.acts) := by
        refine fine_acts hl ofFn fun s hs hf => ?_
        have A := source e.src caller efn s hs
        rw [SPt.of_plain caller]
        exact ⟨A.wf, wayed A, (L.exit e he s A).1 hf⟩
      have whole : ∀ r, e.exitPoints = some r → ∀ y ∈ r.1, y ∈ (buildFn prm sp src f settled).table := by
        intro r found y hy
        rw [table]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_filterMap.2 ⟨e, he, found⟩, hy⟩)
      unfold SymEdge.exitPoints at found whole
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        rw [ex, Option.map_some] at whole
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton] at ht
          subst ht
          obtain rfl : x = _ := hx
          exact own
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          -- What the state after the call has.
          have called' : ∀ s, S e.callPoint = some s → WF s ∧ Typed (way e.src.pos e.src.phase) s ∧
              AllWanted (way e.src.pos e.src.phase) s call.after := by
            intro s hs
            have at' : ((e.callPoint, .continuation (SPt.of e.src) e.acts call.info []) : SPt × Into σ SPt) ∈
                (buildFn prm sp src f settled).table := by
              refine whole _ rfl _ ?_
              rw [called]
              exact List.mem_cons_self
            obtain ⟨s0, u, t', h0, _, hf, apart, hi, _, apart', m⟩ := P.came _ at' s hs trivial
            have A := source e.src caller efn s0 h0
            obtain ⟨w, typed⟩ := call_typed hl A.wf (wayed A) hf ((L.exit e he s0 A).1 hf) apart hi
            exact ⟨P.wf _ _ hs, typed_measured hl m (apart'.wf w) (apart'.typed typed),
              (L.exit e he s0 A).2 call called s⟩
          have cp : e.callPoint.fn = f.name ∧ e.callPoint.pos = e.src.pos ∧ e.callPoint.phase = e.src.phase := by
            unfold SymEdge.callPoint
            rw [SPt.of_plain caller]
            exact ⟨efn, rfl, rfl⟩
          rcases ht with rfl | rfl
          · rcases hx with hx | ⟨s0, u, h0, hf, apart, hi, hx⟩
            · subst hx
              exact own
            · subst hx
              refine fine_acts hl ofFn fun s hs _ => ?_
              cases hs
              have A := source e.src caller efn s0 h0
              rw [SPt.of_plain caller]
              obtain ⟨w, typed⟩ := call_typed hl A.wf (wayed A) hf ((L.exit e he s0 A).1 hf) apart hi
              exact ⟨w, typed, trivial⟩
          · obtain rfl : x = _ := hx
            refine fine_acts hl cp.1 fun s hs _ => ?_
            rw [cp.2.1, cp.2.2]
            exact called' s hs
  · intro n hn x hx
    rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := headerPart_shape prm sp src f settled found
    obtain ⟨y, hy, eq⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    obtain ⟨e, he, rfl⟩ := each y hy
    rw [eq]
    exact retained e he
  · intro s hs
    have starts : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [starts] at hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 eq
    obtain ⟨_, efn, caller⟩ := live_at prm sp src f he
    refine fine_acts hl (by rw [SPt.of_plain caller]; exact efn) fun st hst hf => ?_
    have A := source e.src caller efn st hst
    rw [SPt.of_plain caller]
    exact ⟨A.wf, wayed A, L.start e he x hx st A hf⟩

end Function

end Kernel.DescribeProof.RootTypes

namespace Kernel.DescribeProof.RootTypes

open _root_.Kernel.DescribeProof.Formed (buildFn_table)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {c : SrcCode σ}
  {derives : State σ → Obligation → Bool}

theorem entry_formed (P : Placed prm sp src f settled c derives) (entry : sp.entry f = some sig) :
    sig.formed = true := by
  have mem : (({ fn := f.name, pos := [], tag := "entry" }, .entry sig) : SPt × Kernel.Into σ SPt) ∈
      (buildFn prm sp src f settled).table := by
    rw [buildFn_table prm sp src f settled entry]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))
  obtain ⟨st, hst⟩ := P.stated _ mem
  exact (P.came mem hst).1

end Kernel.DescribeProof.RootTypes
