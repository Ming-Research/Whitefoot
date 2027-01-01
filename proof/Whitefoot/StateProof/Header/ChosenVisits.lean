module

public import Whitefoot.StateProof.Header.RowPaths
public import Whitefoot.StateProof.Header.CaptureAnswers
public import Whitefoot.OwnProofs.CaptureRun
public import Whitefoot.QueryOrigins

/-! # The states' values follow the chosen visits of one activation

An activation's turns are walked in their order. At each header the state's
valuation is chosen from the arrival that the ownership side's choice came
from, and the turns between carry it to the node that asks. What is assumed of
a turn is what the program's reading and the row that ran say of it. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof CaptureArrival

variable {σ : StateSetting} {T : Type}

/-- The state side of an activation at one turn: the state of its node, the
arrival, the valuations of the run standing there, and which header symbols,
saved references and whole paths of their holders its last visits still give. -/
structure VisitPoint (σ : StateSetting) (T : Type) where
  state : State σ
  arrival : ArrivalAt σ
  admits : SValuation → Prop
  holders : List (Holder T)
  known : Sym → Prop
  saved : Nat → String → Option Held
  visited : Visits T

/-- One valuation of the run agrees with the ownership side's choices. -/
def VisitPoint.Holds (tc : TypeCells T) (act : ActId) (heads : Nat → Option String) (p : VisitPoint σ T)
    (val : Valuation) (tracks : Holder T → Loc T → Prop) : Prop :=
  ∃ u, p.admits u ∧ Carried tc act heads p.state u val p.holders tracks p.known p.saved p.visited

/-- An activation starts with each parameter naming its own referent. -/
theorem VisitPoint.started {tc : TypeCells T} {heads : Nat → Option String} {p : VisitPoint σ T} {val : Valuation}
    {tracks : Holder T → Loc T → Prop} {b : Body T} {s : Store} {act : ActId}
    (origin : tracks = FromArgument b s act) (new : ∀ i, ¬ p.known i) (unsaved : ∀ l g, p.saved l g = none)
    (admitted : ∃ u, p.admits u ∧ ∀ g ∈ p.holders, g.invalid = none →
      ∃ t, Picks p.state u g.name t ∧ (SRoot.refParam g.name).isRootOf p.state t.root = true) :
    p.Holds tc act heads val tracks := by
  obtain ⟨u, ok, params⟩ := admitted
  refine ⟨u, ok, ?_, fun i known => (new i known).elim, fun i known => (new i known).elim, ?_, ?_⟩
  · intro g mem valid L _ track
    rw [origin] at track
    obtain ⟨_, _, _, _, _, root, steps⟩ := track
    obtain ⟨t, picked, rooted⟩ := params g mem valid
    refine ⟨t, picked, root ▸ rooted, ?_⟩
    intro k y i _ atI
    rw [steps] at atI
    simp at atI
  · intro l g _ y _ stored
    rw [unsaved] at stored
    cases stored
  · intro l g _ _ _ _ _ _ _ _ _ _ _ stored
    rw [unsaved] at stored
    cases stored

variable [DecidableEq T]

/-- What the program's reading and the arrival say at the edge into a header.
No answer of the header is part of it. -/
structure HeaderEdge (tc : TypeCells T) (own : σ.Ty → Option T) (rt : Root → Option T) (b : Body T)
    (pr : Nat → Query T → Bool) (j : Nat) (heads : Nat → Option String) (input : AState T) (E I : State σ)
    (h : HeaderInfo) (nexts : List (State σ)) (a : ArrivalAt σ) (act : ActId) (v : SValuation) : Prop where
  read : Reading tc own b pr j heads E I h input
  slots : Slots σ tc own
  arrives : ArrivesAtHeader σ E h nexts I a v
  describes : h.describesInput I = true
  selecting : HeaderArrived.InputSelects I a v
  led : HeaderLed σ E I h v a
  resolved : HeaderPlaced σ E I h v a
  distinct : Distinct (headerSummaries E h) b j input
  nodes : ∀ n ∈ E.nodes, n ∈ I.nodes
  kept : ∀ u, Kernel.HeaderInputs σ E h a v u → ∀ g ∈ input.holders, g.invalid = none →
    g.name ∉ reboundAt b j → Follows I (headerSummaries E h) v u g.name
  bound : ∀ g ∈ input.holders, required (reboundAt b j) g = true →
    a.place g.name = some (Place.binding act g.name)
  live : ∀ g ∈ input.holders, required (reboundAt b j) g = true →
    σ.refValid a.history (Place.binding act g.name).root = true
  facts : ∀ g ∈ input.holders, required (reboundAt b j) g = true →
    LocalFacts tc own rt E h j a (h.atArrival E I a v (h.indexValues I v)) act g

/-- The states of the row that leaves `p`, for a valuation there: the row's
events end in `I` under `v`. -/
def RowFrom {C P : Type} [Code C P] (d : RowDone C P T) (p : VisitPoint σ T) (u : SValuation) (I : State σ)
    (v : SValuation) : Prop :=
  ∃ at_ reads, at_ 0 = p.state ∧ reads 0 = u ∧ RowStates d at_ reads (d.R.val d.m d.f) ∧
    at_ d.node.evs.length = I ∧ reads d.node.evs.length = v ∧ Between p.state p.state I u v

/-- The state side of a turn that leaves the activation at its node: the values
of the run there may be read anew, but every target and index stays. -/
structure StayTurn (p q : VisitPoint σ T) : Prop where
  state : q.state = p.state
  holders : q.holders = p.holders
  known : q.known = p.known
  saved : q.saved = p.saved
  visited : q.visited = p.visited
  moves : ∀ u, p.admits u → ∃ w, q.admits w ∧ Between p.state p.state p.state u w ∧
    ∀ g ∈ p.holders, g.invalid = none → Follows p.state p.state u w g.name

/-- The state side of a completed row and the edge it takes to the node `l`. It
says nothing of the values the ownership side gives that node. -/
inductive RowTurn {C P : Type} [Code C P] (tc : TypeCells T) (act : ActId) (heads : Nat → Option String)
    (p q : VisitPoint σ T) (d : RowDone C P T) (l : Nat) : Prop where
  /-- The node renames no path in use. -/
  | passes
      (usable : ∀ x ∈ q.holders, x.invalid = none → ∀ g ∈ d.output.holders, g.name = x.name → g.invalid = none)
      (quiet : ∀ x ∈ q.holders, x.invalid = none → x.name ∉ reboundAt d.b l)
      (known : ∀ i, q.known i → p.known i ∧ ∀ g root tags e, i ≠ .header l g root tags e)
      (saved : ∀ k g y, q.saved k g = some y → p.saved k g = some y)
      (visited : ∀ k g y s, q.visited k g y s → p.visited k g y s)
      (row : ∀ u, p.admits u → ∃ I v w, RowFrom d p u I v ∧ q.admits w ∧ Between I I q.state v w ∧
        ∀ x ∈ q.holders, x.invalid = none → Follows I q.state v w x.name)
  /-- The node is a header. -/
  | visits (dest : AState T) (holders : q.holders = dest.holders)
      (usable : ∀ x ∈ dest.holders, x.invalid = none → ∀ g ∈ d.output.holders, g.name = x.name → g.invalid = none)
      (own : σ.Ty → Option T) (rt : Root → Option T) (pr : Nat → Query T → Bool)
      (E : State σ) (h : HeaderInfo) (nexts : List (State σ))
      (state : q.state = headerSummaries E h)
      (known : ∀ i, q.known i → AfterVisit heads E d.b l dest p.known i)
      (saved : ∀ k g y, q.saved k g = some y →
        savedAfter heads E d.b l dest act q.arrival.store p.saved k g = some y)
      (visited : ∀ k g y s, q.visited k g y s → visitedAfter d.b l dest q.arrival.store p.visited k g y s)
      (row : ∀ u, p.admits u → ∃ I v, RowFrom d p u I v ∧
        HeaderEdge tc own rt d.b pr l heads dest E I h nexts q.arrival act v ∧
        ∀ w, CoversUnder σ q.state q.arrival w → Kernel.HeaderInputs σ E h q.arrival v w →
          SummaryFrom σ E I h v w q.arrival → q.admits w)

/-- One turn of the run on both sides. Each path of the history after a row has
the length of what its holder has saved. -/
inductive VisitStep (C P : Type) [Code C P] (tc : TypeCells T) (act : ActId) (heads : Nat → Option String)
    (p q : VisitPoint σ T)
    (old next : Valuation) (before after : Holder T → Loc T → Prop) : Prop where
  | stays (headers : ∀ k g root tags e, next (.header k g root tags e) = old (.header k g root tags e))
      (value : ∀ g ∈ p.holders, ∀ L ∈ g.targets, ∀ i ∈ L.syms, next i = old i) (origin : after = before)
      (turn : StayTurn p q)
  | row (d : RowDone C P T) (l : Nat) (G : TargetMap) (value : d.R.val d.m d.f = old)
      (origin : after = Arrived d l G before next) (renewed : Update d.b l old next)
      (input : d.input.holders = p.holders)
      (chosen : ∀ x ∈ q.holders, x.invalid = none → ∃ L ∈ x.targets, after x L ∧
        Measures tc next q.arrival.store act x L)
      (fits : ∀ i, inTypeRange σ (.owned (.int 64 false (Int.ofNat (next i)))) (σ.int 64 false) = true)
      (turn : RowTurn tc act heads p q d l)

omit [DecidableEq T] in
/-- A header's own symbols are the only header symbols an arrival there renews. -/
theorem update_other {b : Body T} {l : Nat} {old next : Valuation} (renewed : Update b l old next) {i : Sym}
    (header : ∃ k g root tags e, i = .header k g root tags e) (other : ∀ g root tags e, i ≠ .header l g root tags e) :
    next i = old i := by
  rcases renewed with same | ⟨picked, reads, _, _, eq⟩
  · rw [same]
  · obtain ⟨k, g, root, tags, e, rfl⟩ := header
    have ne : k ≠ l := fun same => other g root tags e (same ▸ rfl)
    rw [eq]
    simp [CaptureFresh.renew, CaptureTransport.combine, ne]

/-- Installing the operands of the node an activation resumes at leaves its
header symbols and the paths of its references. -/
theorem resumes_same {C P : Type} [Code C P] {R : Realized C P T} {n : Machine P} {act : ActId}
    {old next : Valuation} (value : Resumes R n act old next) :
    (∀ k g root tags e, next (.header k g root tags e) = old (.header k g root tags e)) ∧
      ∀ {hs : List (Holder T)}, (∀ s st g fn k c, n.strand? s = some st → g ∈ st.frames → g.act = act →
        R.nodeOf g.point = some (fn, k) → R.prog[fn]? = some c →
          ∃ x, (analyzeBody R.tc (R.pr fn) c).pass.ins[k]? = some (some x) ∧ x.holders = hs) →
        ∀ g ∈ hs, ∀ L ∈ g.targets, ∀ i ∈ L.syms, next i = old i := by
  rcases value with rfl | ⟨s, st, g, fn, k, c, reads, found, mem, same, point, body, shape, comp, rfl⟩
  · exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · refine ⟨fun l g root tags e => ?_, fun settled x mem' L hL i hi => ?_⟩
    · exact CaptureTransport.unchanged k (fun _ => (none : Option (Loc T))) old (.header l g root tags e)
        (fun _ _ hit => by cases hit)
    · obtain ⟨a, state, rfl⟩ := settled s st g fn k c found mem same point body
      exact CaptureFresh.resumed shape state comp old mem' hL i hi

omit [DecidableEq T] in
/-- What a known symbol is, for a visit still in force. -/
theorem Carried.header {tc : TypeCells T} {act : ActId} {visited : Visits T}
    {heads : Nat → Option String} {S : State σ} {u : SValuation} {val : Valuation}
    {hs : List (Holder T)} {tracks : Holder T → Loc T → Prop} {Known : Sym → Prop}
    {saved : Nat → String → Option Held} (c : Carried tc act heads S u val hs tracks Known saved visited)
    {i : Sym}
    (known : Known i) : ∃ k g root tags e, i = .header k g root tags e := by
  obtain ⟨l, g, root, tags, e, _, eq, _⟩ := c.named i known
  exact ⟨l, g, root, tags, e, eq⟩

section Turn

variable {C P : Type} [Code C P] {heads : Nat → Option String} {p q : VisitPoint σ T} {old next : Valuation}
  {before after : Holder T → Loc T → Prop} {tc : TypeCells T} {act : ActId}

/-- The row carries the paths and the visits in force to its end. -/
theorem RowFrom.carries {d : RowDone C P T} {u v : SValuation} {I : State σ} (row : RowFrom d p u I v)
    (value : d.R.val d.m d.f = old) (input : d.input.holders = p.holders)
    (c : Carried tc act heads p.state u old p.holders before p.known p.saved p.visited) :
    Carried tc act heads I v old d.output.holders (CaptureArrival.history d before d.node.evs.reverse) p.known p.saved
      p.visited := by
  obtain ⟨at_, reads, rfl0, rflu, states, rfl, rfl, B⟩ := row
  refine c.grown B (fun _ known => known) (fun _ _ _ stored => stored) (fun _ _ _ _ seen => seen)
    (fun _ _ => rfl) ?_
  rw [value] at states
  refine states.finished ?_
  rw [rfl0, rflu, input]
  exact c.paths

/-- One turn keeps the agreement, and a visit makes it anew. -/
theorem VisitStep.holds (step : VisitStep C P tc act heads p q old next before after)
    (here : p.Holds tc act heads old before) : q.Holds tc act heads next after := by
  obtain ⟨u, admitted, c⟩ := here
  cases step with
  | stays headers value origin turn =>
    obtain ⟨state, holders, known, saved, visited, moves⟩ := turn
    obtain ⟨w, ok, B, follows⟩ := moves u admitted
    refine ⟨w, ok, ?_⟩
    rw [origin, state, holders, known, saved, visited]
    refine c.grown B (fun _ known => known) (fun _ _ _ stored => stored) (fun _ _ _ _ seen => seen) ?_ ?_
    · intro i now
      obtain ⟨k, g, root, tags, e, rfl⟩ := c.header now
      exact headers k g root tags e
    · intro g mem valid L hL track
      exact (c.paths g mem valid L hL track).moved (follows g mem valid) (fun _ => rfl) rfl (List.prefix_refl _)
        fun i hi => value g mem L hL i (Loc.mem_syms_of_known hi)
  | row d l G value origin renewed input chosen fits turn =>
    cases turn with
    | passes usable quiet known saved visited row =>
      obtain ⟨I, v, w, from_, ok, B, follows⟩ := row u admitted
      have done := from_.carries value input c
      refine ⟨w, ok, done.grown B (fun i now => (known i now).1) saved visited ?_ ?_⟩
      · intro i now
        exact update_other renewed (c.header (known i now).1) (known i now).2
      · intro x mem valid L _ track
        rw [origin] at track
        exact carried_over B.formalAfter (by rw [value]; exact done.paths) track (quiet x mem valid)
          (usable x mem valid) (follows x mem valid)
    | visits dest holders usable own rt pr E h nexts state known saved visited row =>
      rw [holders] at chosen
      obtain ⟨I, v, from_, edge, admits⟩ := row u admitted
      have done := from_.carries value input c
      obtain ⟨_, _, A⟩ := arrived edge.arrives edge.describes
      obtain ⟨cover, _, summary⟩ := covered edge.arrives A edge.selecting edge.led edge.resolved
      have paths := correspondence (rt := rt) (act := act) edge.read edge.slots edge.arrives edge.describes
        edge.selecting cover summary
      obtain ⟨w, now, inputs, origins, result⟩ := done.visited (act := act) (tracks := after) (next := next) edge.read A
        edge.arrives summary edge.distinct edge.nodes chosen
        (fun g mem req L _ track => by
          have parts := Bool.and_eq_true_iff.1 req
          have valid : g.invalid = none := by simpa using parts.1
          rw [origin] at track
          exact edge_selects A paths (by rw [value]; exact done.paths) mem req (edge.bound g mem req)
            (edge.live g mem req) (edge.facts g mem req) track (List.contains_iff_mem.1 parts.2) (usable g mem valid))
        (fun w inputs B g mem valid off L _ track => by
          rw [origin] at track
          exact carried_over (fun x => (B.formalAfter x).trans (B.formalBefore x).symm) (by rw [value]; exact done.paths)
            track off (usable g mem valid) (edge.kept w inputs g mem valid off))
        edge.bound (fun i _ => fits i)
        (fun i before other => update_other renewed (c.header before) other)
      refine ⟨w, admits w (state ▸ now) inputs origins, ?_⟩
      rw [state, holders]
      exact ⟨result.paths, fun i yes => result.named i (known i yes), fun i yes => result.reads i (known i yes),
        fun k g head y loop stored => result.ranges k g head y loop (saved k g y stored),
        fun k g head y s t ty lo hi base es ks loop stored seen single rooted last syms =>
          result.lengths k g head y s t ty lo hi base es ks loop (saved k g _ stored) (visited k g y s seen) single
            rooted last fun i mem => ⟨known i (syms i mem).1, (syms i mem).2⟩⟩

/-- The agreement at every turn from the activation's start. -/
theorem visits_hold {points : Nat → VisitPoint σ T} {val : Nat → Valuation} {tracks : Nat → Holder T → Loc T → Prop}
    {start n : Nat} (first : (points start).Holds tc act heads (val start) (tracks start))
    (steps : ∀ i, start ≤ i → i < n →
      VisitStep C P tc act heads (points i) (points (i+1)) (val i) (val (i+1)) (tracks i) (tracks (i+1))) :
    ∀ i, start ≤ i → i ≤ n → (points i).Holds tc act heads (val i) (tracks i) := by
  intro i from_
  induction from_ with
  | refl => exact fun _ => first
  | @step i from_ ih => exact fun le => (steps i from_ le).holds (ih (Nat.le_of_lt le))

end Turn

section Asked

variable {tc : TypeCells T} {prog : OwnProgram T} {heads : Nat → Nat → Option String}
  {pr : Nat → Nat → Query T → Bool} {fn j : Nat} {S : State σ} {a : ArrivalAt σ} {u : SValuation} {act : ActId}
  {val : Valuation} {hs : List (Holder T)} {tracks : Holder T → Loc T → Prop} {Known : Sym → Prop}
  {saved : Nat → String → Option Held} {visited : Visits T}

/-- What the program's reading says of the symbols and ranges a header question
compares. A range it counts is the whole path by which a visited header
described a holder that has saved a range. `storage` alone speaks of the current
store: the steps above that range still select storage there. -/
structure Asked (tc : TypeCells T) (prog : OwnProgram T) (heads : Nat → Nat → Option String)
    (pr : Nat → Nat → Query T → Bool) (fn j : Nat) (S : State σ) (a : ArrivalAt σ) (u : SValuation) (act : ActId)
    (val : Valuation) (Known : Sym → Prop) (saved : Nat → String → Option Held) (visited : Visits T) : Prop where
  fixed : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j S = none →
    q.toValues (heads fn) b j S = some clause → ∀ n, Sym.at n ∈ q.compared.1 →
      ArrivalValues.OffsetAt b j S (.at n) ∧ ∀ r, b.syms.lookup (.at n) = some r → S.formal? r = none
  known : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j S = none →
    q.toValues (heads fn) b j S = some clause → ∀ l g root tags e, Sym.header l g root tags e ∈ q.compared.1 →
      Known (.header l g root tags e)
  ranges : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j S = none →
    q.toValues (heads fn) b j S = some clause → ∀ p, q.compared.2 = some p →
      (∀ i ∈ p.steps.flatMap StepR.syms, i.keyed = false) ∧
      ∀ t l g root path l' g' root' path' head,
        p.steps.getLast? = some (.range t (.header l g root path 0) (.header l' g' root' path' 1)) →
        heads fn l = some head → (rangeLength (heads fn) S p).isSome = true →
          ∃ base es ks s, saved l g = some (.range base es ks) ∧ visited l g p s ∧
            (∀ i ∈ p.steps.flatMap StepR.syms, Known i ∧ ∃ root tags e, i = .header l g root tags e) ∧
            ArrivalValues.QueryOrigins.ExtentFacts S u (headSummary head g) es.length
  storage : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j S = none →
    q.toValues (heads fn) b j S = some clause → ∀ p, q.compared.2 = some p →
      ∀ t lo hi, p.steps.getLast? = some (.range t lo hi) → ∀ l g s, visited l g p s →
        StorageKept tc val s a.store act p

omit [DecidableEq T] in
/-- Every header question at the asking node reads the ownership side's
integers, whichever targets the visits selected. The length of a range is the
one its visit gave it. -/
theorem Carried.inputs (c : Carried tc act (heads fn) S u val hs tracks Known saved visited)
    (pt : ArrivalValues.AtPoint S a u)
    (formed : ∀ b, prog[fn]? = some b → ArrivalValues.Formation b j S a act val)
    (asked : Asked tc prog heads pr fn j S a u act val Known saved visited) :
    ArrivalValues.HeaderInputs tc prog heads pr fn j S a u act val := by
  refine ArrivalValues.header_inputs_of_readings ?_ ?_
  · intro b q clause body yes ordinary values i mem x name
    refine ⟨Int.ofNat (val i), ?_, Int.natCast_nonneg _, rfl⟩
    cases i with
    | «at» n =>
      obtain ⟨site, plain⟩ := asked.fixed b q clause body yes ordinary values n mem
      exact ArrivalValues.QueryOrigins.ordinary pt (formed b body) site plain name
    | header l g root tags e =>
      exact c.reads _ (asked.known b q clause body yes ordinary values l g root tags e mem) x name
  · intro b q clause body yes ordinary values p mem x lookup
    obtain ⟨unkeyed, ranges⟩ := asked.ranges b q clause body yes ordinary values p mem
    refine ⟨unkeyed, ?_⟩
    have present : (rangeLength (heads fn) S p).isSome = true := by
      rw [lookup]
      rfl
    unfold rangeLength at lookup
    split at lookup
    · next t l g root path l' g' root' path' last =>
      split at lookup
      · next fields =>
        split at lookup
        · cases lookup
        · next head loop =>
          split at lookup
          · next target single =>
            split at lookup
            · next rooted =>
              obtain ⟨base, es, ks, s, stored, seen, syms, facts⟩ :=
                ranges t l g root path l' g' root' path' head last loop present
              have sameRoot : root = p.root := by
                simp only [Bool.and_eq_true, beq_iff_eq] at fields
                exact fields.1.1.2
              have rootP : p.root.isRootOf S target.root = true := by
                rw [← sameRoot]
                exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 rooted).1).1
              have before := c.lengths l g head p s target t _ _ base es ks loop stored seen single rootP last syms
              have kept := asked.storage b q clause body yes ordinary values p mem t _ _ last l g s seen
              have length := range_length kept last before
              have content := (c.ranges l g head _ loop stored).2
              exact ⟨_, ArrivalValues.QueryOrigins.extent pt.wf content facts lookup, Int.natCast_nonneg _,
                by simpa using length⟩
            · cases lookup
          · cases lookup
      · cases lookup
    · cases lookup

/-- The universal agreement, from the visits' reads at each aligned arrival. The
valuation there is chosen before any question of the arrival. -/
theorem headersAgree_of_visits {C P : Type} [Code C P] [BEq P] [PointReading P] {reading : ArrivalReading σ P}
    {code : C} {env : Env} {nodeOf : P → Option (Nat × Nat)} {stAt : Nat → Nat → Option (State σ)}
    {values : Machine P → Frame P → Valuation}
    (arrivals : AtRunningArrivals reading code env nodeOf stAt fun m f fn j st a => a.store = m.store ∧
      ∃ (hs : List (Holder T)) (tracks : Holder T → Loc T → Prop) (known : Sym → Prop)
        (kept : Nat → String → Option Held) (visited : Visits T) (u : SValuation),
        Carried tc f.readAct (heads fn) st u (values m f) hs tracks known kept visited ∧
        ArrivalValues.AtPoint st a u ∧
        (∀ b, prog[fn]? = some b → ArrivalValues.Formation b j st a f.readAct (values m f)) ∧
        Asked tc prog heads pr fn j st a u f.readAct (values m f) known kept visited) :
    HeadersAgree reading code env nodeOf stAt heads prog pr tc values := by
  refine ArrivalValues.headersAgree_of_inputs fun m strand s f running prior run fn j st a aligned => ?_
  obtain ⟨store, _, _, _, _, _, u, carried, point, formed, asked⟩ :=
    arrivals m strand s f running prior run fn j st a aligned
  exact ⟨u, point.cover, point.wf, store, carried.inputs point formed asked⟩

end Asked

#print axioms headersAgree_of_visits
#print axioms visits_hold
#print axioms Carried.inputs

end Kernel.HeaderPaths
