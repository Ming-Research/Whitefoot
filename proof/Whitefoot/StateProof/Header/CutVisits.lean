module

public import Whitefoot.StateProof.Header.ChosenVisits
public import Whitefoot.OwnProofs.CaptureInduction

/-! # The visits of one activation along the choices of a prefix

The choices up to a turn say, for each earlier turn, whether an activation
stayed where it stood, was made, or completed a row. The state side reads the
same turns. Nothing here asks for an answer or a row input of the last turn. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof CaptureArrival

variable {σ : StateSetting} {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {Q : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource} {b : Body Ty}
  {reads : Nat → ActId → List (Nat × Nat)} {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {vs : Nat → ActId → Valuation} {heads : Nat → Option String} {points : Nat → VisitPoint σ Ty}
  {act : ActId} {start i n : Nat}

/-- An activation stands in a machine at a node whose entering references are
`hs`. -/
structure StandsAt (Q : Realized C P Ty) (m : Machine P) (act : ActId) (hs : List (Holder Ty)) : Prop where
  live : ∃ s st g fn k c x, m.strand? s = some st ∧ g ∈ st.frames ∧ g.act = act ∧ g ∈ speakers st.frames ∧
    g.readAct = act ∧ Q.nodeOf.stateNode g.point = some (fn, k) ∧ Q.prog[fn]? = some c ∧
    (analyzeBody Q.tc (Q.pr fn) c).pass.ins[k]? = some (some x) ∧ x.holders = hs
  every : ∀ s st g fn k c, m.strand? s = some st → g ∈ st.frames → g.act = act →
    Q.nodeOf g.point = some (fn, k) → Q.prog[fn]? = some c →
      ∃ x, (analyzeBody Q.tc (Q.pr fn) c).pass.ins[k]? = some (some x) ∧ x.holders = hs

/-- A row of the activation that goes on at the node `l` in turn `i`: it ran in
that turn, or the turn ended the wait it had entered. -/
inductive Completes (ms : Nat → Machine P) (ss : Nat → StepSource) (i : Nat) (act : ActId)
    (d : RowDone C P Ty) (l : Nat) : Prop where
  | now {p : P} (source : d.m = ms i) (turn : ss i = .strand d.strand)
      (step : d.R.Goes d.m (.strand d.strand) (ms (i+1))) (same : d.f.act = act)
      (point : d.R.nodeOf p = some (d.fn, l)) (leaves : CaptureArrival.GoesOn d.ctl p) : Completes ms ss i act d l
  | waited {p : P} {y z : Strand P} {start : Nat} (wait : WaitingOn d p ms ss start i y)
      (turn : ss i = .strand d.strand) (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
      (same : d.f.act = act) (point : d.R.nodeOf p = some (d.fn, l)) : Completes ms ss i act d l

/-- What the program's reading and the arrivals say of an activation from the
turn `start` that made it to the turn `n`. The values a row starts with are
those chosen for its turn. The values chosen for the node it reaches do not
occur. -/
structure ActivationReads (Q : Realized C P Ty) (ms : Nat → Machine P) (ss : Nat → StepSource)
    (vs : Nat → ActId → Valuation) (heads : Nat → Option String) (points : Nat → VisitPoint σ Ty)
    (act : ActId) (start n : Nat) : Prop where
  new : ∀ i < start, ∀ y ∈ (ms i).strands, ∀ g ∈ y.frames, g.act ≠ act
  unknown : ∀ i, ¬ (points start).known i
  unsaved : ∀ l g, (points start).saved l g = none
  admitted : ∃ u, (points start).admits u ∧ ∀ g ∈ (points start).holders, g.invalid = none →
    ∃ t, Picks (points start).state u g.name t ∧ (SRoot.refParam g.name).isRootOf (points start).state t.root = true
  stands : ∀ i, start ≤ i → i ≤ n → StandsAt Q (ms i) act (points i).holders
  stores : ∀ i, start ≤ i → i ≤ n → (points i).arrival.store = (ms i).store
  stays : ∀ i, start ≤ i → i < n → Idle (ms i) (ms (i+1)) (ss i) act → StayTurn (points i) (points (i+1))
  rows : ∀ i, start ≤ i → i < n → ∀ (d : RowDone C P Ty) l, d.R.toRealized = { Q with val := d.R.val } →
    d.R.val d.m d.f = vs i act → Completes ms ss i act d l →
      d.input.holders = (points i).holders ∧ RowTurn Q.tc act heads (points i) (points (i+1)) d l

/-- An activation no machine has had yet has the paths of its arguments. -/
theorem Cut.unborn (cut : Cut Q ms ss b reads n tracks vs) :
    ∀ i ≤ n, (∀ j < i, ∀ y ∈ (ms j).strands, ∀ g ∈ y.frames, g.act ≠ act) →
      ∃ c s, tracks i act = FromArgument c s act := by
  intro i
  induction i with
  | zero => exact fun _ _ => ⟨b, (ms 0).store, cut.entry act⟩
  | succ i ih =>
    intro le new
    have absent := new i (Nat.lt_succ_self i)
    have turn := (cut.history i le act).origin
    generalize tracks (i+1) act = origin at turn ⊢
    cases turn with
    | ordinary source =>
      cases source with
      | kept _ _ => exact ih (Nat.le_of_succ_le le) fun j lt => new j (Nat.lt_succ_of_lt lt)
      | entry _ _ _ _ _ _ => exact ⟨_, _, rfl⟩
      | edge d _ _ _ source _ _ same _ _ _ _ _ =>
        refine (absent d.st ?_ d.f ?_ same).elim
        · rw [← source]
          exact List.mem_of_find?_eq_some d.running.2.2.1
        · obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
          rw [stack]
          exact List.mem_cons_self
    | delayed _ same _ wait _ _ _ _ _ _ =>
      obtain ⟨_, _, _, look, paused⟩ := wait.current
      obtain ⟨f, _, frames, act', _, _⟩ := paused.stack
      exact (absent _ (List.mem_of_find?_eq_some look) f (by rw [frames]; exact List.mem_cons_self)
        (act'.trans same)).elim

/-- Each reference in use where an activation stands has a path of its history,
which selects what the reference holds in that machine. -/
theorem StandsAt.chosen {hs : List (Holder Ty)} (stands : StandsAt Q (ms i) act hs)
    (cut : Cut Q ms ss b reads n tracks vs) (le : i ≤ n) :
    ∀ x ∈ hs, x.invalid = none → ∃ L ∈ x.targets, tracks i act x L ∧
      Measures Q.tc (vs i act) (ms i).store act x L := by
  obtain ⟨s, st, g, fn, k, c, x, found, _, _, speaks, same, point, decl, state, rfl⟩ := stands.live
  obtain ⟨G, paths, _⟩ := cut.path le found speaks point decl state
  intro h mem valid
  obtain ⟨w, wit, track⟩ := paths.selected h mem valid
  subst same
  exact ⟨w.loc, wit.1.2.2.1, track, measures_of_known wit.1⟩

/-- The two sides take the same turn. The choice for the turn's end is the one
already made for the paths; the state's valuation is found for it. -/
theorem ActivationReads.step (h : ActivationReads Q ms ss vs heads points act start n)
    (cut : Cut Q ms ss b reads n tracks vs)
    (fits : ∀ i ≤ n, ∀ x, inTypeRange σ (.owned (.int 64 false (Int.ofNat (vs i act x)))) (σ.int 64 false) = true)
    (lo : start ≤ i) (hi : i < n) :
    VisitStep C P Q.tc act heads (points i) (points (i+1)) (vs i act) (vs (i+1) act) (tracks i act)
      (tracks (i+1) act) := by
  have chosen := (h.stands (i+1) (Nat.le_succ_of_le lo) hi).chosen cut hi
  rw [← h.stores (i+1) (Nat.le_succ_of_le lo) hi] at chosen
  have turn := (cut.history i hi act).origin
  generalize tracks (i+1) act = origin at turn chosen ⊢
  cases turn with
  | ordinary source =>
    cases source with
    | kept value idle =>
      have stay := h.stays i lo hi idle
      have same := resumes_same value
      exact .stays same.1 (same.2 fun s st g fn k c found mem eq point body => by
        rw [← stay.holders]
        exact (h.stands (i+1) (Nat.le_succ_of_le lo) hi).every s st g fn k c found mem eq point body) rfl stay
    | entry fresh _ _ _ _ _ =>
      obtain ⟨s, st, g, _, _, _, _, found, mem, same, _⟩ := (h.stands i lo (Nat.le_of_lt hi)).live
      exact (fresh st (List.mem_of_find?_eq_some found) g mem same).elim
    | edge d l G program source turn step same read _ point leaves renews =>
      obtain ⟨input, row⟩ := h.rows i lo hi d l program read (.now source turn step same point leaves)
      exact .row d l G read rfl renews.update input chosen (fits (i+1) hi) row
  | delayed program same value wait turn found run _ point renews =>
    obtain ⟨input, row⟩ := h.rows i lo hi _ _ program value (.waited wait turn found run same point)
    exact .row _ _ _ value rfl renews.update input chosen (fits (i+1) hi) row

/-- At every turn of the activation some valuation the state admits gives each
path, each header index and each saved range what the choices give it, the
length of a saved range included. -/
theorem ActivationReads.holds (h : ActivationReads Q ms ss vs heads points act start n) (le : start ≤ n)
    (cut : Cut Q ms ss b reads n tracks vs)
    (fits : ∀ i ≤ n, ∀ x, inTypeRange σ (.owned (.int 64 false (Int.ofNat (vs i act x)))) (σ.int 64 false) = true) :
    ∀ i, start ≤ i → i ≤ n → (points i).Holds Q.tc act heads (vs i act) (tracks i act) := by
  obtain ⟨c, s, origin⟩ := Cut.unborn cut start le h.new
  exact visits_hold (C := C) (P := P) (val := fun i => vs i act) (tracks := fun i => tracks i act)
    (VisitPoint.started origin h.unknown h.unsaved h.admitted) fun i lo hi => h.step cut fits lo hi

#print axioms ActivationReads.holds

end Kernel.HeaderPaths
