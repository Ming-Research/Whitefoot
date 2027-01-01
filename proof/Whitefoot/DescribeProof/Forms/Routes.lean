module

public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.SiteWays

/-!
# The way of the symbolic code along an edge (part L8, #2026)

An edge of a machine's point has its acts at one transfer
of the code or spread over several: an invariant statement on the way takes
the acts before it, and leaves the roots still in its scope to the transfers
after it (`Spread`). `Route` is such a way with the acts still to take, and
`edge_route` says that the code has one from the source of each edge that leaves
a point with a state (`edge_live`) to where the edge goes. The way of an edge
that makes a call begins at the call's continuation (`call_route`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

variable {σ : StateSetting}

/-! ## One transfer -/

/-- The code has the acts `acts` from the point `p` at a transfer into `q`. -/
inductive TransfersInto (c : SrcCode σ) (p : SPt) (acts : List (Act σ)) (q : SPt) : Prop
  | step : SymCode.into c q = .step p acts → TransfersInto c p acts q
  | join (j : String) (fork : SPt) (inputs : List (SPt × List (Act σ))) (i : Nat) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) → TransfersInto c p acts q
  | headerEnter (h : HeaderInfo) : SymCode.into c q = .header p acts h → TransfersInto c p acts q
  | headerNext (e : SPt) (eacts : List (Act σ)) (h : HeaderInfo) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q → TransfersInto c p acts q
  | invariant (inv : LocalInvariant) (site : String) : SymCode.into c q = .invariant p acts inv site →
      TransfersInto c p acts q

/-- Of the acts `all`, a transfer takes `now` and leaves `later`: the leaving of
roots in scope before a statement of `f`. -/
def Spread (f : SourceFn) (all now later : List (Act σ)) : Prop :=
  ∃ keep : Act σ → Bool, (∀ a, keep a = true → ∃ r pos, a = .leave r ∧ r ∈ rootsBefore f pos) ∧
    now = all.filter (fun a => !keep a) ∧ later = all.filter keep

theorem spread_all (f : SourceFn) (all : List (Act σ)) : Spread f all all [] :=
  ⟨fun _ => false, fun _ h => absurd h Bool.false_ne_true, (List.filter_eq_self.2 fun _ _ => rfl).symm,
    (List.filter_eq_nil_iff.2 fun _ _ => Bool.false_ne_true).symm⟩

/-- The join's input a transfer from `p` to `d` takes, by the join's name and the
input's place among them, or none where no join is at `d`. -/
def TakesInput (c : SrcCode σ) (p : SPt) (acts : List (Act σ)) (d : SPt) : Option (String × Nat) → Prop
  | none => ∀ j fork ins, SymCode.into c d ≠ .join j fork ins
  | some (j, i) => ∃ fork ins, SymCode.into c d = .join j fork ins ∧ ins[i]? = some (p, acts)

/-- The ordered choices on this machine transition, omitting read markers. -/
def chosenInputs (log : List EdgeEvent) : List (String × Nat) :=
  log.filterMap fun | .choose j n => some (j, n) | .read _ => none

private theorem chosenInputs_reads (log : List EdgeEvent) (ps : List SPos) :
    chosenInputs (log ++ ps.map EdgeEvent.read) = chosenInputs log := by
  have empty : chosenInputs (ps.map EdgeEvent.read) = [] := by
    induction ps with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold chosenInputs at empty ⊢
  rw [List.filterMap_append, empty, List.append_nil]

def RecordsInput (c : SrcCode σ) (from_ d : SourcePt) (used : List (String × Nat)) : Prop :=
  ∃ log, c.joinOf.itinerary from_ d = some log ∧ chosenInputs log = used

/-- Each transfer contributes its choice before the remainder of the route.
A join immediately before an invariant can defer the same scope exits as
the invariant. -/
inductive Route (c : SrcCode σ) (f : SourceFn) (H : Prop) :
    (List (String × Nat) → Prop) → SPt → List (Act σ) → SPt → Prop
  | last {End : List (String × Nat) → Prop} (p : SPt) (acts : List (Act σ)) (d : SPt) (used : Option (String × Nat)) :
      TransfersInto c p acts d →
      (∀ e eacts h, SymCode.into c d = .header e eacts h → H) → TakesInput c p acts d used → End used.toList →
      Route c f H End p acts d
  | via {End : List (String × Nat) → Prop} (p : SPt) (all now later : List (Act σ)) (q d : SPt)
      (used : Option (String × Nat)) : TransfersInto c p now q →
      (∀ e eacts h, SymCode.into c q = .header e eacts h → H) → TakesInput c p now q used →
      q.tag ≠ "" → Spread f all now later →
      (later = [] ∨ used.isSome ∨ ∃ inv site, SymCode.into c q = .invariant p now inv site) →
      Route c f H (fun xs => End (used.toList ++ xs)) q later d → Route c f H End p all d

open EdgeLayout

private theorem spread_again {f : SourceFn} {all now later : List (Act σ)}
    (h : Spread f all now later) : Spread f later [] later := by
  obtain ⟨keep, ok, _, rfl⟩ := h
  refine ⟨keep, ok, ?_, ?_⟩
  · exact (List.filter_eq_nil_iff.mpr fun a ha => by simp [(List.mem_filter.mp ha).2]).symm
  · exact (List.filter_eq_self.mpr fun a ha => (List.mem_filter.mp ha).2).symm

/-- Follow the slots in the order emitted by passChain. The induction
retains the unconsumed acts, including exits deferred past a shared read. -/
private theorem staged_route {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {sig : EntrySig σ} (entry : sp.entry f = some sig) {c : SrcCode σ}
    (whole : ∀ x ∈ fnPointsOnEdges prm sp src f, SymCode.into c x.1 = x.2)
    (e : SymEdge σ) (H : Prop) (d : SPt) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt))
      (ss : List (ReadSlot σ)) (End : List (String × Nat) → Prop),
      let inv := sp.localInvariant f
      let walk := passChain f inv (SPt.of e.src) s!"edge {e.k}" start passed j pts
      let edge := plannedReads e walk.2.1 (readPositions inv passed) ss
      let rs := fnReads prm sp src f
      let log := events rs (fnStages prm sp src f) edge
      walk.1.filterMap readSlot = pts.filterMap readSlot ++ ss →
      (∀ a ∈ edge, a ∈ rs) →
      Route c f H (fun xs => End (chosenInputs log ++ xs)) (output rs walk.2.1.1) walk.2.1.2 d →
      Route c f H End (output rs start.1) start.2 d := by
  have tagged : ∀ x ∈ fnPointsOnEdges prm sp src f, x.1.tag ≠ "" := by
    intro x hx empty
    obtain ⟨_, _, t, eq, tag⟩ := point_slot prm sp src f hx
    rw [eq] at empty
    change t = "" at empty
    have k := chainTag_class tag
    rw [empty, tagClass_empty] at k
    omega
  intro passed
  induction passed with
  | nil =>
    intro start j pts ss End inv walk edge rs log shape _ tail
    have h : pts.filterMap readSlot = pts.filterMap readSlot ++ ss := shape
    have : ss = [] := List.append_cancel_left ((List.append_nil _).trans h).symm
    subst ss
    exact tail
  | cons item rest ih =>
    intro start j pts ss End inv walk edge rs log shape sub tail
    cases item with
    | header q =>
      have h : pts.filterMap readSlot = pts.filterMap readSlot ++ ss := shape
      have : ss = [] := List.append_cancel_left ((List.append_nil _).trans h).symm
      subst ss
      exact tail
    | invariant pos =>
      cases found : inv pos with
      | none =>
        simp only [log, edge, walk, passChain, readPositions, found] at shape sub tail
        exact ih start (j+1) pts ss End shape sub tail
      | some i =>
        let keep := fun (a : Act σ) => match a with
          | .leave r => (rootsBefore f pos).contains r
          | _ => false
        let parts := start.2.partition keep
        let v := { SPt.of e.src with tag := s!"edge {e.k} invariant {j}" }
        let row := (v, Into.invariant start.1 parts.2 i s!"invariant {pos}")
        let slot : ReadSlot σ := (v, (start.1, parts.2), i, s!"invariant {pos}")
        let next := passChain f inv (SPt.of e.src) s!"edge {e.k}" (v, parts.1) rest (j+1) (pts ++ [row])
        have step : walk = next := by simp only [walk, passChain, found]; rfl
        have split : Spread f start.2 parts.2 parts.1 := by
          refine ⟨keep, fun a h => ?_, ?_, ?_⟩
          · cases a <;> first | exact ⟨_, pos, rfl, List.contains_iff_mem.mp h⟩ | exact absurd h Bool.false_ne_true
          · simp only [parts, List.partition_eq_filter_filter]
            rfl
          · simp only [parts, List.partition_eq_filter_filter]
        obtain ⟨more, list, _⟩ := passChain_facts f inv (SPt.of e.src) s!"edge {e.k}" rest
          (v, parts.1) (j+1) (pts ++ [row])
        have list' : next.1 = pts ++ [row] ++ more := list
        rw [step, list', List.filterMap_append, List.filterMap_append, List.append_assoc] at shape
        have slots : slot :: more.filterMap readSlot = ss := List.append_cancel_left shape
        subst ss
        let later := plannedReads e next.2.1 (readPositions inv rest) (more.filterMap readSlot)
        obtain ⟨a, head, input, point⟩ : ∃ a, edge = a :: later ∧ a.input = (start.1, parts.2) ∧ a.point = v := by
          simp only [edge, step, readPositions, found]
          exact ⟨_, rfl, rfl, rfl⟩
        rw [head] at sub
        have ha := sub a List.mem_cons_self
        have logs : log = events rs (fnStages prm sp src f) [a] ++ events rs (fnStages prm sp src f) later := by
          unfold log
          rw [head]
          simp only [events, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have finish : ∀ used : List (String × Nat), chosenInputs (events rs (fnStages prm sp src f) [a]) = used →
            Route c f H (fun xs => End (used ++ xs)) (output rs v) parts.1 d := by
          intro used eq
          refine ih (v, parts.1) (j+1) (pts ++ [row]) _ _ ?_ (fun b hb => sub b (List.mem_cons_of_mem _ hb)) ?_
          · rw [list', List.filterMap_append]
          · rw [logs, step] at tail
            simp only [chosenInputs, List.filterMap_append, List.append_assoc] at tail
            rw [← eq]
            exact tail
        obtain ⟨iv, site, ⟨row', one⟩ | ⟨p, name, fk, ins, n, join, at', row', two⟩⟩ := read_path entry ha
        · unfold readInput at row'
          rw [input, point] at row'
          have into := whole _ row'
          dsimp only at into
          refine .via _ _ _ _ _ _ none (.invariant iv site into) ?_ ?_ (tagged _ row') split
            (.inr (.inr ⟨iv, site, into⟩)) (finish [] (by rw [one]; rfl))
          all_goals intro _ _ _ eq; rw [into] at eq; cases eq
        · unfold readInput at at'
          rw [input] at at'
          rw [point] at row'
          have before := whole _ join
          dsimp only at before
          have into := whole _ row'
          dsimp only at into
          refine .via _ _ _ _ _ _ (some (name, n)) (.join name fk ins n before at') ?_
            ⟨fk, ins, before, at'⟩ (tagged _ join) split (.inr (.inl rfl)) ?_
          · intro _ _ _ eq; rw [before] at eq; cases eq
          refine .via _ _ _ _ _ _ none (.invariant iv site into) ?_ ?_ (tagged _ row') (spread_again split)
            (.inr (.inr ⟨iv, site, into⟩)) (finish [(name, n)] (by rw [two]; rfl))
          all_goals intro _ _ _ eq; rw [into] at eq; cases eq

/-! ## A walk -/

/-- The code goes on from the start of a walk as it does from its end: each
invariant statement of the walk is a point of its own, whose transfer takes the
acts of roots no more in its scope. -/
theorem chain_route (c : SrcCode σ) (f : SourceFn) (H : Prop) (End : List (String × Nat) → Prop)
    (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (tagged : ∀ j : Nat, s!"{label} invariant {j}" ≠ "") (d : SPt) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label start passed j pts).1, SymCode.into c x.1 = x.2) →
      Route c f H End (passChain f inv base label start passed j pts).2.1.1
        (passChain f inv base label start passed j pts).2.1.2 d → Route c f H End start.1 start.2 d := by
  intro passed
  induction passed with
  | nil => intro start j pts _ h; simpa [passChain] using h
  | cons p rest ih =>
    intro start j pts whole h
    cases p with
    | header q => simpa [passChain] using h
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step] at whole h
        exact ih start (j + 1) pts whole h
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool,
            (∀ a, keep a = true → ∃ r pos, a = .leave r ∧ r ∈ rootsBefore f pos) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | exact ⟨_, ipos, rfl, List.contains_iff_mem.1 h⟩ | exact absurd h Bool.false_ne_true
          · rw [passChain]
            simp only [found]
            rfl
        obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
        rw [step] at whole h
        have rest := ih _ _ _ whole h
        have here := whole ({ base with tag := s!"{label} invariant {j}" },
          .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}") (by rw [list]; simp)
        refine .via _ _ _ _ _ _ none (.invariant i _ here)
          (fun _ _ _ eq => by rw [here] at eq; cases eq) (fun _ _ _ eq => by rw [here] at eq; cases eq)
          (tagged j) ⟨keep, plain, ?_, ?_⟩ (.inr (.inr ⟨i, _, here⟩)) rest
        · rw [List.partition_eq_filter_filter]
          rfl
        · rw [List.partition_eq_filter_filter]

/-! ## The points a function reaches -/

section Source

variable {R : Reader} {src : SourceProgram}

/-- All edges at a point with a state have a reachable source,
including those which return directly from the activation. -/
theorem edge_reached (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {f : SourceFn}
    (found : (R.source src).fn? p.fn = some f) {e : SymEdge (R.setting src)}
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p) :
    f ∈ (R.source src).fns ∧ e.src = p ∧
    e ∈ (fnPoints f).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) f) ∧
    (reachable (entryOf f) (fnEdges (R.params src) (R.stateParams src) (R.source src) f).2).contains e.src = true := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have own : f.name = p.fn := by simpa using List.find?_some found
  have source : e.src = p := ((symEdges_fine _ _ _).2.1 e edge).1
  obtain ⟨g, hg, _, _, _, e0, some_, at0⟩ := point_edge accepts reads caller state
  obtain ⟨mem, live⟩ : e0 ∈ (fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) ∧
      (reachable (entryOf g) (fnEdges (R.params src) (R.stateParams src) (R.source src) g).2).contains e0.src := by
    rcases some_ with h | h
    · exact ⟨(live_edge h).1, (List.mem_filter.1 h).2⟩
    · exact ⟨(exit_edge h).1, (List.mem_filter.1 h).2⟩
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
    ((edge_at _ _ _ g mem).2.1.symm.trans ((congrArg SourcePt.fn at0).trans own.symm))
  subst same
  obtain ⟨pt, hpt, he0⟩ := List.mem_flatMap.1 mem
  have at' : p = pt := at0.symm.trans ((symEdges_fine _ _ _).2.1 e0 he0).1
  exact ⟨hf, source, List.mem_flatMap.2 ⟨pt, hpt, at' ▸ edge⟩, by rw [source, ← at0]; exact live⟩

/-- An edge that goes on from a point with a state is one its function
reaches. -/
theorem edge_live (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {f : SourceFn}
    (found : (R.source src).fn? p.fn = some f) {e : SymEdge (R.setting src)}
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p) (goes : e.exit = none) :
    f ∈ (R.source src).fns ∧ e.src = p ∧ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f := by
  obtain ⟨hf, source, mem, live⟩ := edge_reached accepts reads caller state found edge
  refine ⟨hf, source, List.mem_filter.2 ⟨?_, live⟩⟩
  rw [fnEdges_eq]
  exact List.mem_filter.2 ⟨mem, by rw [goes]; rfl⟩

/-! ## The way along an edge -/

/-- The next-header inputs of a header are those its function lists. -/
theorem nextInputs_listed (reads : R.Reads src) {H : SPt} {ins : List (SPt × List (Act (R.setting src)))}
    (h : (H, ins) ∈ (R.symbolic src).nexts) : SymCode.nextInputs (R.symbolic src) H = ins := by
  have nodup : ((R.symbolic src).nexts.map (·.1)).Nodup := (nexts_listed R src reads).nodup (table_nodup R src reads)
  show ((R.symbolic src).nexts.lookup H).getD [] = ins
  have keyed : ∀ (l : List (SPt × List (SPt × List (Act (R.setting src))))), (l.map (·.1)).Nodup → (H, ins) ∈ l →
      l.lookup H = some ins := by
    intro l
    induction l with
    | nil => intro _ mem; cases mem
    | cons x l ih =>
      intro nodup mem
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.1 mem with rfl | later
      · simp [List.lookup]
      · have apart : (H == x.1) = false := beq_eq_false_iff_ne.2 fun same =>
          nodup.1 (List.mem_map.2 ⟨_, later, same⟩)
        obtain ⟨y, z⟩ := x
        simp only [List.lookup, apart]
        exact ih nodup.2 later
  rw [keyed _ nodup h]
  rfl

/-- A route starts at the source or at the continuation of a call.
Only invariant slots contribute reads. The initial continuation, if
present, is retained when assigning shared slots. -/
theorem chain_onward (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (start : SPt × List (Act (R.setting src))) (pts : List (SPt × Into (R.setting src) SPt))
    (plain : tagClass start.1.tag ≠ 3) (empty : pts.filterMap readSlot = [])
    (shape : chainOf f ((R.stateParams src).localInvariant f) e =
      (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" start e.passed 0 pts)) :
    (∀ x ∈ fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) f,
      SymCode.into (R.symbolic src) x.1 = x.2) ∧
    Route (R.symbolic src) f ((headerOf e.passed).isSome = true) (RecordsInput (R.symbolic src) e.src e.dst)
      start.1 start.2 (SPt.of e.dst) := by
  obtain ⟨settled, table, _, nexts⟩ := part_nexts R src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have whole : ∀ x ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table,
      SymCode.into (R.symbolic src) x.1 = x.2 := by
    intro x hx
    refine into_entry (table_nodup R src reads) ?_
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨f, hf, table ▸ hx⟩
  have listed := buildFn_table (R.params src) (R.stateParams src) (R.source src) f settled entry
  let rs := fnReads (R.params src) (R.stateParams src) (R.source src) f
  let log := events rs (fnStages (R.params src) (R.stateParams src) (R.source src) f)
    (visits (R.stateParams src) f e)
  let last := edgeEnd (R.params src) (R.stateParams src) (R.source src) f e
  let choice := finalChoice (R.params src) (R.stateParams src) (R.source src) f e.dst last.1
  let End := fun xs => RecordsInput (R.symbolic src) e.src e.dst (chosenInputs log ++ xs)
  have recorded : End choice.toList := by
    refine ⟨_, edge_itinerary reads hf he, ?_⟩
    unfold edgeLog
    rw [chosenInputs_reads]
    change chosenInputs (log ++ choice.toList.map (fun (j, n) => EdgeEvent.choose j n)) =
      chosenInputs log ++ choice.toList
    cases choice <;> simp [chosenInputs]
  have chainIn : ∀ x ∈ fnPointsOnEdges (R.params src) (R.stateParams src) (R.source src) f,
      SymCode.into (R.symbolic src) x.1 = x.2 := by
    intro x hx
    refine whole x ?_
    rw [listed]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  refine ⟨chainIn, ?_⟩
  suffices rest : Route (R.symbolic src) f ((headerOf e.passed).isSome = true) End last.1 last.2 (SPt.of e.dst) by
    let walk := passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" start e.passed 0 pts
    have first : output rs start.1 = start.1 := output_untagged _ _ _ _ plain
    rw [← first]
    refine staged_route entry chainIn e _ _ e.passed start 0 pts (walk.1.filterMap readSlot)
      _ (by rw [empty]; rfl) ?_ ?_
    · intro a ha
      apply visit_mem he
      unfold visits
      rw [shape]
      exact ha
    · unfold End log last edgeEnd visits at rest
      rw [shape] at rest
      exact rest
  obtain ⟨good, _, dcaller, later⟩ := live_arrives _ _ _ f e he
  obtain ⟨i, mem⟩ := live_into accepts reads hf e he
  rw [table] at mem
  have alike : ∀ e' ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, e'.dst = e.dst →
      headerOf e.passed = headerOf e'.passed := by
    intro e' he' same
    have a : headerOf e.passed = entryLoop f.body e.dst.pos e.dst.phase := good.1
    have b : headerOf e'.passed = entryLoop f.body e'.dst.pos e'.dst.phase := (live_arrives _ _ _ f e' he').1.1
    rw [a, b, same]
  rcases machine_entry _ _ _ f settled entry dcaller mem with
    same | ⟨q, part, hq, found, e', he', dst, headed⟩ | ⟨r, is, eq, e', he', dst, headed⟩
  · exact absurd same (entry_later (g := f) rfl good.2 later)
  · -- The walk ends at a loop's header, from which another one goes on.
    have passes : headerOf e.passed = some q := (alike e' he' dst).trans headed.1
    have hp := List.mem_filterMap.2 ⟨q, hq, found⟩
    have partIn : ∀ x ∈ part.1, SymCode.into (R.symbolic src) x.1 = x.2 := by
      intro x hx
      refine whole x ?_
      rw [listed]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, hp, hx⟩)))
    obtain ⟨e0, he0, passes0, after, info, points, at', _, _⟩ := headerPart_whole found
    have goal : SPt.of e.dst = SPt.of e0.dst := congrArg SPt.of (header_dst he he0 passes passes0)
    have noChoice : finalChoice (R.params src) (R.stateParams src) (R.source src) f e.dst last.1 = none := by
      unfold finalChoice
      refine List.findSome?_eq_none_iff.mpr ?_
      rintro ⟨d, j, es⟩ hj
      obtain ⟨r, hr, named⟩ := List.mem_filterMap.mp hj
      obtain ⟨t, ht, made⟩ := List.mem_filterMap.mp hr
      have dt : d = t := (joined_inputs _ _ _ _ made).2 _ named
      obtain ⟨_, u, hu, dst', no⟩ := target_facts _ _ _ f ht
      have ne : d ≠ e.dst := by
        intro same
        have eq := alike u hu (dst'.trans (dt.symm.trans same))
        rw [passes, no] at eq
        cases eq
      simp [ne]
    change choice = none at noChoice
    rw [noChoice] at recorded
    have onward : Route (R.symbolic src) f ((headerOf e.passed).isSome = true)
        End (headerPt f q) [] (SPt.of e.dst) := by
      rw [points] at partIn
      refine chain_route (R.symbolic src) f _ _ ((R.stateParams src).localInvariant f) (headerPt f q) "header"
        (fun j same => ?_) (SPt.of e.dst) after (headerPt f q, []) 0 [] (fun x hx => ?_) ?_
      · have four := tagClass_headerInvariant j
        have same : s!"header invariant {j}" = "" := same
        rw [same, tagClass_empty] at four
        cases four
      · exact partIn x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
      · rw [goal]
        have into := partIn _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
        exact .last _ _ _ none (.step into) (fun _ _ _ _ => by simp [passes])
          (fun _ _ _ eq => by rw [into] at eq; cases eq) recorded
    have header := partIn _ (by rw [points]; exact List.mem_append_left _ List.mem_cons_self)
    refine .via _ _ _ _ (headerPt f q) _ none ?_ (fun _ _ _ _ => by simp [passes])
      (fun _ _ _ eq => by rw [header] at eq; cases eq) (show "header" ≠ "" by decide) (spread_all f _) (.inl rfl) onward
    have back : (chainOf f ((R.stateParams src).localInvariant f) e).2.2.1 ∈ part.2.1.2 →
        TransfersInto (R.symbolic src) last.1 last.2 (headerPt f q) := by
      intro taken
      refine .headerNext _ _ info header ?_
      have listed' : (headerPt f q, (EdgeLayout.nexts rs part.2.1).2) ∈ (R.symbolic src).nexts := by
        rw [symbolic_nexts]
        refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
        rw [nexts, buildFn_nexts _ _ _ f settled entry]
        exact List.mem_map.2 ⟨part, hp, Prod.ext at' rfl⟩
      rw [nextInputs_listed reads listed']
      exact back_mem entry he passes found taken
    cases own : entersOwn e q with
    | false => exact back (headerPart_next _ _ _ f settled found he passes own).2
    | true =>
      rcases headerPart_takes _ _ _ f settled found he passes with ⟨info', ht⟩ | taken
      · unfold last edgeEnd EdgeLayout.finish
        rw [own_end he own passes] at ht ⊢
        change TransfersInto _ (output rs (SPt.of e.src)) e.acts _
        unfold rs
        rw [output_untagged (R.params src) (R.stateParams src) (R.source src) f
          (p := SPt.of e.src) (by rw [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]; decide)]
        exact .headerEnter info' (partIn _ ht)
      · exact back taken
  · -- The walk ends at the edge's destination.
    have passes : headerOf e.passed = none := (alike e' he' dst).trans headed
    have into := whole _ mem
    have value : r.1.2 = i := by rw [eq]
    rcases edge_joined reads hf he passes (entry_later (g := f) rfl good.2 later) entry is with
      ⟨step, _, alone⟩ | ⟨j, fork, ins, k, join, at', _, index⟩
    · change choice = none at alone
      rw [alone] at recorded
      have step := into.trans (value.symm.trans step)
      exact .last _ _ _ none (.step step) (fun _ _ _ eq => by rw [step] at eq; cases eq)
        (fun _ _ _ eq => by rw [step] at eq; cases eq) recorded
    · change choice = some (j, k) at index
      rw [index] at recorded
      have join := into.trans (value.symm.trans join)
      exact .last _ _ _ (some (j, k)) (.join j fork ins k join at') (fun _ _ _ eq => by rw [join] at eq; cases eq)
        ⟨fork, ins, join, at'⟩ recorded

/-- The code has a way with the edge's acts along each edge without a call that
a function reaches. It enters a header where the edge passes one, and takes the
join's input that the machine records. -/
theorem edge_route (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (called : e.call = none) :
    Route (R.symbolic src) f ((headerOf e.passed).isSome = true) (RecordsInput (R.symbolic src) e.src e.dst)
      (SPt.of e.src) e.acts (SPt.of e.dst) := by
  have shape : chainOf f ((R.stateParams src).localInvariant f) e =
      (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts)
        e.passed 0 []) := by
    unfold chainOf
    rw [called]
  exact (chain_onward accepts reads hf he (SPt.of e.src, e.acts) [] (by
    change tagClass (SPt.of e.src).tag ≠ 3
    rw [SPt.of_plain (live_at _ _ _ f he).2.2, tagClass_empty]
    decide) rfl shape).2

/-- The acts of a call's edge after its return that the call's continuation
leaves to the edge's walk: the roots that leave scope, where the walk passes an
invariant statement or a header. -/
def walkLeaves (e : SymEdge σ) (acts : List (Act σ)) : List (Act σ) × List (Act σ) :=
  acts.partition fun
    | .leave _ => !e.passed.isEmpty
    | _ => false

/-- The code has a way along each edge with a call that a function reaches, from
the call's continuation: it takes there the acts after the call, but for the
leavings the walk takes (`walkLeaves`). -/
theorem call_route (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    {c : SymCall (R.setting src)} (called : e.call = some c) :
    SymCode.into (R.symbolic src) e.callPoint =
        .continuation (SPt.of e.src) e.acts c.info (walkLeaves e c.after).2 ∧
      Route (R.symbolic src) f ((headerOf e.passed).isSome = true) (RecordsInput (R.symbolic src) e.src e.dst)
        e.callPoint (walkLeaves e c.after).1 (SPt.of e.dst) := by
  have shape : chainOf f ((R.stateParams src).localInvariant f) e =
      (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}"
        (e.callPoint, (walkLeaves e c.after).1) e.passed 0
        [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (walkLeaves e c.after).2)]) := by
    unfold chainOf
    rw [called]
    rfl
  obtain ⟨chainIn, route⟩ := chain_onward accepts reads hf he
    (e.callPoint, (walkLeaves e c.after).1)
    [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (walkLeaves e c.after).2)]
    (by change tagClass e.callPoint.tag ≠ 3; rw [SymEdge.callPoint, tagClass_call]; decide) rfl shape
  refine ⟨chainIn (e.callPoint, .continuation (SPt.of e.src) e.acts c.info (walkLeaves e c.after).2) ?_, route⟩
  obtain ⟨new, list, _⟩ := passChain_facts f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}"
    e.passed (e.callPoint, (walkLeaves e c.after).1) 0
    [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info (walkLeaves e c.after).2)]
  unfold fnPointsOnEdges EdgeLayout.chainPoints fnChains
  refine List.mem_filterMap.mpr ⟨(e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info
    (walkLeaves e c.after).2), List.mem_flatMap.mpr
    ⟨chainOf f ((R.stateParams src).localInvariant f) e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩, rfl⟩
  rw [shape]
  dsimp only
  rw [list]
  exact List.mem_append_left _ List.mem_cons_self

end Source

end DescribeProof.Formed

end Kernel
