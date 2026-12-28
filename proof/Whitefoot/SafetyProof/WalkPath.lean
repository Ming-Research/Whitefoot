import Whitefoot.SafetyProof.ReaderPath

/-! # The path of edges a walk of a source activation takes

`Reader.Walked` reads the execution, and each of its edges is on the way to a
machine's arrival. `MeasureSteps.path` lists the same edges as a `StatePath`,
each with what `MeasureSteps` gives there. No state is said to cover an
arrival, and no valuation is chosen.

The path is inside the loops whose body or header its last point is in. Each has the
last visit of its header, which is the visit `Headers.Visits` keeps, so what
`IterationKeeps` says of the stretch since is said of that visit. -/

namespace Kernel.StateProof
open DescribeProof ReferentVersions DescribeProof.Formed

variable {R : Reader} {src : SourceProgram}

/-- The visit of the header `q` at the arrival `a` is among `inside`. -/
def VisitListed (R : Reader) (src : SourceProgram) (inside : List (Visit (R.setting src))) (q : SPt)
    (a : ArrivalAt (R.setting src)) (prior : SValuation → Prop) (_ : SValuation) : Prop :=
  ∀ e eacts h est, SymCode.into (R.symbolic src) q = .header e eacts h →
    stateAt (R.symbolic src) (R.derives src) e = some est → ⟨q, a, prior, est.applyAll eacts, h⟩ ∈ inside

/-- `Headers.Visits` compares valuations too. A list of visits has none, so
one valuation stands for each of them. -/
private def anyValues : SValuation := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- The loops the point `p` of a run is in are listed by the last visits of
their headers, and only visits of the code's own headers are listed. -/
structure LoopsListed (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId)
    (inside : List (Visit (R.setting src))) (ms : List (Machine SourcePt)) (p : SPt) (a : ArrivalAt (R.setting src))
    (prior : SValuation → Prop) : Prop where
  around : Headers.Visits R src s act (VisitListed R src inside) ms p a prior anyValues
  here : ∀ e eacts h, SymCode.into (R.symbolic src) p = .header e eacts h →
    VisitListed R src inside p a prior anyValues
  entered : ∀ V ∈ inside, ∃ e eacts est, SymCode.into (R.symbolic src) V.point = .header e eacts V.info ∧
    stateAt (R.symbolic src) (R.derives src) e = some est ∧ V.enter = est.applyAll eacts

open Classical in
/-- The visits whose loops have the point `r` in their body. -/
noncomputable def staying (inside : List (Visit (R.setting src))) (r : SPt) : List (Visit (R.setting src)) :=
  inside.filter fun V => decide (InLoop V.point r)

private theorem mem_staying {inside : List (Visit (R.setting src))} {r : SPt} {V : Visit (R.setting src)} :
    V ∈ staying inside r ↔ V ∈ inside ∧ InLoop V.point r := by
  simp [staying]

variable {s : StrandId} {act : ActId} {inside : List (Visit (R.setting src))} {ms : List (Machine SourcePt)}
  {p q r : SPt} {a b : ArrivalAt (R.setting src)} {prior after : SValuation → Prop}

/-- The state at a point of a loop's body has every node the loop was entered
with. -/
private theorem LoopsListed.stay (rules : MeasureRules R src) (h : LoopsListed R src s act inside ms p a prior)
    {t : State (R.setting src)} (state : stateAt (R.symbolic src) (R.derives src) r = some t) :
    StaysInside inside (staying inside r) t := by
  intro V mem
  obtain ⟨old, within⟩ := mem_staying.1 mem
  obtain ⟨_, _, _, into, entered, eq⟩ := h.entered V old
  rw [eq]
  exact ⟨old, (body_grows rules.accepts rules.reads rules.laws into entered state (.inr within)).nodes⟩

/-- So has the state an inner loop is entered with. -/
private theorem LoopsListed.stayOuter (rules : MeasureRules R src)
    (h : LoopsListed R src s act inside ms p a prior) {e : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo}
    {est : State (R.setting src)} (into : SymCode.into (R.symbolic src) r = .header e eacts i)
    (state : stateAt (R.symbolic src) (R.derives src) e = some est) :
    StaysInside inside (staying inside r) (est.applyAll eacts) := by
  intro V mem
  obtain ⟨old, within⟩ := mem_staying.1 mem
  obtain ⟨_, _, _, enters, entered, eq⟩ := h.entered V old
  rw [eq]
  exact ⟨old, (Headers.body_entering rules.accepts rules.reads rules.laws enters entered into state within).nodes⟩

/-- The visits of the loops a point is in stay listed in each list that keeps
those loops. -/
private theorem listed_in {new : List (Visit (R.setting src))}
    (sub : ∀ V ∈ inside, InLoop V.point r → V ∈ new)
    (h : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues) :
    Headers.Visits R src s act (VisitListed R src new) ms r b after anyValues := by
  intro q e eacts i est into state within
  obtain ⟨visited, previous, earlier, u, since, known, keep⟩ := h q e eacts i est into state within
  exact ⟨visited, previous, earlier, u, since,
    fun e' eacts' i' est' into' state' => sub _ (known e' eacts' i' est' into' state') within, keep⟩

private theorem LoopsListed.plain (h : LoopsListed R src s act inside ms p a prior)
    (around : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues)
    (other : ∀ e eacts i, SymCode.into (R.symbolic src) r ≠ .header e eacts i) :
    LoopsListed R src s act (staying inside r) ms r b after where
  around := listed_in (fun _ mem within => mem_staying.2 ⟨mem, within⟩) around
  here := fun e eacts i into => (other e eacts i into).elim
  entered := fun V mem => h.entered V (mem_staying.1 mem).1

private theorem LoopsListed.header (h : LoopsListed R src s act inside ms p a prior)
    (around : Headers.Visits R src s act (VisitListed R src inside) ms r b after anyValues) {e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) r = .header e eacts i)
    (state : stateAt (R.symbolic src) (R.derives src) e = some est) :
    LoopsListed R src s act (⟨r, b, after, est.applyAll eacts, i⟩ :: staying inside r) ms r b after where
  around := listed_in (fun _ mem within => List.mem_cons_of_mem _ (mem_staying.2 ⟨mem, within⟩)) around
  here := by
    intro _ _ _ _ e' eacts' i' est' into' state'
    rw [into] at into'
    cases into'
    obtain rfl := Option.some.inj (state.symm.trans state')
    exact List.mem_cons_self
  entered := by
    intro V mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨e, eacts, est, into, state, rfl⟩
    · exact h.entered V (mem_staying.1 mem).1

private theorem keeps_any : Headers.StepKeeps R src p r anyValues anyValues :=
  fun E _ _ _ => Identities.keeps_refl E anyValues

variable {x : MeasureHistory R src} {row : List RowEntry}

private theorem MeasureSteps.path_at (steps : MeasureSteps x row) (rules : MeasureRules R src) (k : Nat) (le : k ≤ x.n)
    (walk : R.Walked src x.strand x.act (x.cut k le).turns p a prior) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) row x.act inside p a prior ∧
      LoopsListed R src x.strand x.act inside (x.cut k le).turns p a prior := by
  have forms := acceptedTransfersFormed R src rules.accepts rules.reads rules.laws
  induction k using Nat.strongRecOn generalizing p a prior with
  | ind k past =>
    generalize eq : (x.cut k le).turns = ms at walk
    induction walk with
    | entry ms p sig a into arr atMachine begins =>
      obtain ⟨t, here, _⟩ := forms.state p a _ (.entry p sig a into arr)
      exact ⟨[], .entry p sig a t into here arr, Headers.visits_entry rules.reads into,
        fun _ _ _ is => (by rw [into] at is; cases is), fun _ mem => absurd mem List.not_mem_nil⟩
    | edge m prior f p q a b before after earlier ready arrives same step way run ih =>
      obtain ⟨inside, path, loops⟩ := ih eq
      obtain ⟨t, atQ, _⟩ := forms.state q b after run
      have trace := earlier.traced
      rw [← eq] at trace
      have around := Headers.visits_edge rules.accepts rules.reads rules.laws trace loops.around loops.here step run
        (keeps_any (R := R) (src := src))
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨acts, st, mid, out, found, taken, goes⟩ := FormsProof.arriving_of_step step
      have support := steps.acts k le f ready arrives same _ _ _ _ found _ _ _ taken _ _ _ goes way
      have stay := loops.stay rules atQ
      cases goes with
      | step into =>
        exact ⟨_, .acts inside _ p q a mid mid before out out acts st t path found atQ taken support
            (.inl ⟨into, rfl, rfl⟩) stay,
          loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
      | join j fork inputs i into input =>
        exact ⟨_, .acts inside _ p q a mid _ before out _ acts st t path found atQ taken support
            (.inr ⟨j, fork, inputs, i, into, input, rfl, rfl⟩) stay,
          loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
      | invariant inv site into =>
        have apart := (steps.joins k le).apart _ _ _ inv site _ into found
        obtain ⟨available, held⟩ := (steps.reads k le).invariants _ f ready arrives _ _ _ inv site _ _ _ _ _ into found
          taken way
        exact ⟨_, .invariant inside _ p q a mid before out acts st t inv site path found atQ taken support into apart
            available held stay,
          loops.plain around fun _ _ _ is => by rw [into] at is; cases is⟩
      | headerEnter info into =>
        obtain ⟨binder, summary, _⟩ := (steps.joins k le).enters _ f ready arrives _ _ _ info _ _ _ _ _ into found
          taken way
        obtain ⟨available, ends, batch, sources⟩ := (steps.reads k le).enters _ f ready arrives _ _ _ info _ _ _ _ _
          into found taken way
        exact ⟨_, .enters inside _ p q a mid before out acts st t info path found atQ taken support into
            ⟨binder, summary, ends, batch, sources, available, fun u input covered =>
              steps.enterCuts k le f ready arrives same _ _ _ _ found _ _ _ taken _ info into way u input covered⟩ stay,
          loops.header around into found⟩
      | headerNext e eacts info est into next entering =>
        obtain ⟨visited, prev, last, u, since, seen, _⟩ :=
          Headers.visits_next rules.accepts rules.reads rules.laws loops.around into next entering
            (keeps_any (R := R) (src := src))
        have since : R.Since src x.strand f.readAct (· ≠ q) q visited prev last (x.ms k :: x.past k) p a before := by
          rw [same]
          exact since
        obtain ⟨unchanged, binder, counts, took, keeps⟩ := ((steps.iterates k le) _ f ready arrives _ _ _ _ _ info _ _ _ _
          _ _ into next entering found taken way).2 visited prev last since
        obtain ⟨available, batch, sources⟩ := (steps.reads k le).goesOn _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into
          next entering found taken way
        exact ⟨_, .repeats inside _ p q e a mid prev before out last acts eacts st t est info path
            (seen _ _ _ _ into entering) found atQ entering taken support into next
            ⟨unchanged, binder, counts, took, fun y input covered =>
              (steps.joins k le).describes _ f ready arrives _ _ _ _ _ info _ _ _ _ _ _ into next entering found taken way
                prev last (traced_run (Headers.since_visit since)) unchanged y input covered (keeps y input covered),
              batch, sources, available, fun u input covered =>
              steps.nextCuts k le f ready arrives same _ _ _ _ found _ _ _ taken _ _ _ info _ into next entering way u
                input covered⟩
            stay (loops.stayOuter rules into entering),
          loops.header around into entering⟩
    | returned ms p q a b before after a1 args a2 earlier back ended ih =>
      subst eq
      obtain ⟨inside, path, loops⟩ := ih rfl
      have trace := earlier.traced
      obtain ⟨s, atP, _⟩ := forms.state p a before (traced_run trace)
      obtain ⟨t, atQ, _⟩ := forms.state q b after
        (traced_run (Reader.Traced.returned _ _ _ _ _ _ _ _ _ _ trace back ended))
      obtain ⟨pre, info, post, into⟩ := RootsLive.return_into back
      exact ⟨_, .returned inside _ p q a a1 a2 b before args after s t path atP atQ back
          (steps.returned k le _ _ _ _ earlier atP _ _ _ _ _ _ back ended) (loops.stay rules atQ),
        loops.plain (Headers.visits_return rules.accepts rules.reads rules.laws trace loops.around loops.here back ended
          keeps_any) fun _ _ _ is => by rw [into] at is; cases is⟩
    | later m ms p a inputs earlier ih =>
      cases k with
      | zero => exact absurd (List.cons.inj eq).2.symm (traced_machine earlier.traced)
      | succ j =>
        have shorter : j ≤ x.n := Nat.le_trans (Nat.le_succ j) le
        have tail : (x.cut j shorter).turns = ms := by
          simp only [MeasureHistory.turns, List.range_succ, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.map_cons, List.cons.injEq] at eq
          exact eq.2
        obtain ⟨inside, path, loops⟩ := past j (Nat.lt_succ_self j) shorter (tail ▸ earlier)
        refine ⟨inside, path, ?_, loops.here, loops.entered⟩
        have around := loops.around
        rw [tail] at around
        rw [eq]
        exact Headers.visits_later around _
    | settles m prior f a inputs earlier ready same settled valid took ih =>
      obtain ⟨inside, path, loops⟩ := ih eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨inside, .others inside _ a _ inputs path settled.1 settled.2.1 took settled.2.2,
        Headers.visits_settles loops.around ready same settled valid took,
        fun _ _ _ into => (machine_no_header rules.reads f.point into).elim, loops.entered⟩

/-- Each point an activation's walk reaches, up to the newest machine, is
reached by a path of edges with their own evidence. -/
theorem MeasureSteps.path (steps : MeasureSteps x row) (rules : MeasureRules R src)
    (walk : R.Walked src x.strand x.act x.turns p a prior) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) row x.act inside p a prior := by
  obtain ⟨inside, path, _⟩ := steps.path_at rules x.n (Nat.le_refl _) walk
  exact ⟨inside, path⟩

end Kernel.StateProof
