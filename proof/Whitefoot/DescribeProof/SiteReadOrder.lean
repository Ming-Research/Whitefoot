module

public import Whitefoot.DescribeProof.SiteOnward
public import Whitefoot.DescribeProof.ClauseReads.RootsSites

/-!
# The local judgments on a machine transition

Read the positions directly from the source edge, ignoring the header itself.
The code judges those very invariants in order, with the header's separate
batch between the two groups. The same index selects a prefix of the event
record even when two positions have the same assertion.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open EdgeLayout
variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

def sourceReads (inv : SPos → Option LocalInvariant) : List Passed → List SPos
  | [] => []
  | .header _ :: rest => sourceReads inv rest
  | .invariant p :: rest =>
    match inv p with
    | none => sourceReads inv rest
    | some _ => p :: sourceReads inv rest

private theorem source_split (inv : SPos → Option LocalInvariant) (xs : List Passed) :
    sourceReads inv xs = readPositions inv xs ++ sourceReads inv (headerTail xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | header => rfl
    | invariant p => cases h : inv p <;> simp only [sourceReads, readPositions, headerTail, h, ih, List.cons_append]

private theorem no_header {xs : List Passed} (h : headerOf xs = none) : headerTail xs = [] := by
  simpa only [List.append_nil, headerTail] using tail_append h []

private theorem source_tail (inv : SPos → Option LocalInvariant) {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) :
    sourceReads inv e.passed = readPositions inv e.passed ++ readPositions inv (headerTail e.passed) := by
  have clean : headerOf (headerTail e.passed) = none := by
    cases h : headerOf e.passed with
    | none => rw [no_header h]; rfl
    | some q =>
      rw [(live_arrives _ _ _ f e he).1.suffix q h]
      unfold bodyStart
      split
      · rfl
      · exact headerOf_invariants _ _
  rw [source_split inv e.passed, source_split inv (headerTail e.passed), no_header clean,
    sourceReads, List.append_nil]

/-- Each position consumes exactly one site, with the relation and certificate
of the invariant at that position and the input of its actual table row. -/
inductive Judged (c : SrcCode σ) (inv : SPos → Option LocalInvariant) :
    List SPos → List (ReadSite σ) → Prop
  | nil : Judged c inv [] []
  | cons {pos ps sites v p acts i} : inv pos = some i →
      SymCode.into c v = .invariant p acts i s!"invariant {pos}" →
      Judged c inv ps sites →
      Judged c inv (pos :: ps)
        ({ input := (p, acts), clauses := [.rel i.rel], steps := i.certificate.getD [] } :: sites)

theorem Judged.append {c : SrcCode σ} {inv : SPos → Option LocalInvariant} {ps qs xs ys}
    (a : Judged c inv ps xs) (b : Judged c inv qs ys) : Judged c inv (ps ++ qs) (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons found into _ ih => exact .cons found into ih

def slotSite (s : ReadSlot σ) : ReadSite σ :=
  { input := s.2.1, clauses := [.rel s.2.2.1.rel], steps := s.2.2.1.certificate.getD [] }

private theorem site_slots (pts : List (SPt × Into σ SPt)) :
    localReads pts = (pts.filterMap readSlot).map slotSite := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v, i⟩ := x
    unfold localReads at ih ⊢
    cases i <;> simp only [List.filterMap_cons, readSlot, ih, List.map_cons, slotSite]

private theorem slots_judged {c : SrcCode σ} {inv : SPos → Option LocalInvariant} {ps ss}
    (aligned : SlotsAt inv ps ss)
    (rows : ∀ s ∈ ss, SymCode.into c s.1 = .invariant s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2) :
    Judged c inv ps (ss.map slotSite) := by
  induction aligned with
  | nil => exact .nil
  | cons found _ ih =>
    exact .cons found (rows _ List.mem_cons_self) (ih fun s h => rows s (List.mem_cons_of_mem _ h))

private theorem header_judged {c : SrcCode σ} {e : SymEdge σ}
    (he : e ∈ liveEdges prm sp src f) {q} (headed : headerOf e.passed = some q)
    {settled part} (found : fnHeaderPart prm sp src f settled q = some part)
    (rows : ∀ x ∈ part.1, SymCode.into c x.1 = x.2) :
    Judged c (sp.localInvariant f) (readPositions (sp.localInvariant f) (headerTail e.passed))
      (localReads part.1) := by
  obtain ⟨u, hu, _, passes, rest, _, shape, _, _, _, suffix⟩ := headerPart_full found
  obtain ⟨ss, eq, _, aligned, _⟩ := pass_slots (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
    rest (headerPt f q, []) 0 [] false (by simp)
  simp only [List.filterMap_nil, List.nil_append] at eq
  have slots : part.1.filterMap readSlot = ss := by
    rw [shape, List.filterMap_append, List.filterMap_cons]
    simpa only [readSlot, List.filterMap_cons, List.filterMap_nil, List.append_nil] using eq
  rw [shared_tail he hu headed passes suffix, site_slots, slots]
  refine slots_judged aligned ?_
  intro s hs
  rw [← slots] at hs
  obtain ⟨⟨v, i⟩, mem, slot⟩ := List.mem_filterMap.mp hs
  cases i <;> simp only [readSlot, reduceCtorEq, Option.some.injEq] at slot
  subst s
  exact rows _ mem

def marker : EdgeEvent → Option SPos
  | .read p => some p
  | .choose _ _ => none

private theorem stages_judged {c : SrcCode σ} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (rows : ∀ x ∈ fnPointsOnEdges prm sp src f, SymCode.into c x.1 = x.2)
    (xs : List (EdgeLayout.Occurrence σ)) (all : ∀ a ∈ xs, a ∈ fnReads prm sp src f) :
    (events (fnReads prm sp src f) (fnStages prm sp src f) xs).filterMap marker = xs.map (·.key.1.1) ∧
    Judged c (sp.localInvariant f) (xs.map (·.key.1.1)) (readSites (fnStages prm sp src f) xs) := by
  induction xs with
  | nil => exact ⟨rfl, .nil⟩
  | cons a xs ih =>
    obtain ⟨log, tail⟩ := ih fun b hb => all b (List.mem_cons_of_mem _ hb)
    have ev : ∀ rs stages, events rs stages (a :: xs) = events rs stages [a] ++ events rs stages xs := by
      simp only [events, List.flatMap_cons, List.flatMap_nil, List.append_nil, implies_true]
    have sites : ∀ stages, readSites stages (a :: xs) = readSites stages [a] ++ readSites stages xs := by
      simp only [readSites, List.flatMap_cons, List.flatMap_nil, List.append_nil, implies_true]
    rw [ev, List.filterMap_append, log, sites, List.map_cons]
    obtain ⟨i, site, origin, rfl, ⟨row, one, event⟩ | ⟨_, _, _, _, _, _, _, row, _, one, event⟩⟩ :=
      read_path_full entry (all a List.mem_cons_self)
    · rw [event, one]
      exact ⟨rfl, .cons origin (rows _ row) tail⟩
    · rw [event, one]
      exact ⟨rfl, .cons origin (rows _ row) tail⟩

private theorem choice_markers (choice : Option (String × Nat)) :
    (choice.toList.map fun (j, i) => EdgeEvent.choose j i).filterMap marker = [] := by
  cases choice with
  | none => rfl
  | some pair => cases pair; rfl

private theorem markers (xs : List SPos) :
    (xs.map EdgeEvent.read).filterMap marker = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p) ih

/-- The header batch, when present, is the last pre-header site. -/
def beforeHeader (a : Arrive σ) : List (ReadSite σ) :=
  if a.passes.isSome then a.reads.dropLast else a.reads

variable {R : Reader} {program : SourceProgram}

/-- Both the entering edge and each back edge use this statement. No
assumption about an event decomposition or a loop's chosen input is needed. -/
theorem edge_judgments (accepts : R.Accepts program) (reads : R.Reads program)
    (hf : f ∈ (R.source program).fns) {e : SymEdge (R.setting program)}
    (he : e ∈ liveEdges (R.params program) (R.stateParams program) (R.source program) f) :
    let inv := (R.stateParams program).localInvariant f
    let c := R.symbolic program
    ∃ a, ((e.src, e.dst), [a]) ∈ c.arrivals ∧ c.joinOf.itinerary e.src e.dst = some a.events ∧
      a.events.filterMap marker = sourceReads inv e.passed ∧
      Judged c inv (sourceReads inv e.passed) (beforeHeader a ++ a.afterHeader) := by
  intro inv c
  let prm := R.params program
  let sp := R.stateParams program
  let src := R.source program
  obtain ⟨settled, sig, entry, table, arrivals⟩ := part_built R program reads f hf
  have built := buildFn_table prm sp src f settled entry
  have whole : ∀ x ∈ (buildFn prm sp src f settled).table, SymCode.into c x.1 = x.2 := by
    intro x hx
    unfold c
    apply into_entry (table_nodup R program reads)
    rw [symbolic_table]
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    rw [table]
    exact hx
  have rows : ∀ x ∈ fnPointsOnEdges prm sp src f, SymCode.into c x.1 = x.2 := by
    intro x hx
    apply whole
    rw [built]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  obtain ⟨eventsEq, before⟩ := stages_judged entry rows (visits sp f e) (fun _ h => visit_mem he h)
  rw [(visit_positions sp f e).1] at eventsEq before
  let choice := finalChoice prm sp src f e.dst (edgeEnd prm sp src f e).1
  let a := arriveOf prm sp src f settled e choice
  obtain ⟨as, listed, mem⟩ := arrive_listed (settled := settled) entry he
  obtain ⟨_, _, _, b, single, _⟩ := arrival_log entry listed
  rw [single] at mem
  have eq : a = b := List.mem_singleton.mp mem
  have log : a.events = edgeLog prm sp src f e := by
    unfold a arriveOf chainArrival
    dsimp only
    unfold Arrive.withHeader
    split <;> rfl
  refine ⟨a, ?_, by rw [log]; exact edge_itinerary reads hf he, ?_, ?_⟩
  · unfold c
    rw [symbolic_arrivals]
    refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
    rw [arrivals, eq, ← single]
    exact listed
  · rw [log, source_tail inv he]
    unfold edgeLog afterPositions
    rw [List.filterMap_append, List.filterMap_append, eventsEq, (chain_slots f inv e).2.2, markers]
    rw [choice_markers, List.append_nil]
  · rw [source_tail inv he]
    have first : beforeHeader a = edgeSites prm sp src f e := by
      unfold a arriveOf chainArrival
      dsimp only
      unfold Arrive.withHeader
      split
      · rfl
      · simp only [beforeHeader, Option.isSome_some, ↓reduceIte, List.dropLast_concat]
        rfl
    rw [first]
    refine before.append ?_
    obtain ⟨good, _, caller, later⟩ := live_arrives _ _ _ f e he
    obtain ⟨i, mem⟩ := live_into accepts reads hf e he
    rw [table] at mem
    rcases machine_entry _ _ _ f settled entry caller mem with
      same | ⟨q, part, hq, found, u, hu, dst, headed, _⟩ | ⟨_, _, _, u, hu, dst, headed⟩
    · exact absurd same (entry_later (g := f) rfl good.2 later)
    · have hit := (alike_header he hu dst).trans headed
      have after : a.afterHeader = localReads part.1 := ((arriveOf_header hit hq found).2 choice).1
      rw [after]
      refine header_judged he hit found ?_
      intro x hx
      apply whole
      rw [built]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨part, List.mem_filterMap.mpr ⟨q, hq, found⟩, hx⟩)))
    · have miss := (alike_header he hu dst).trans headed
      have hdr := (chain_facts f (sp.localInvariant f) e).2.2.1
      rw [miss, Option.map_eq_none_iff] at hdr
      have after : a.afterHeader = [] := by
        unfold a arriveOf chainArrival finish
        dsimp only
        rw [hdr] <;> rfl
      rw [after, no_header miss]
      exact .nil


private theorem split_marker (log : List EdgeEvent) (taken : Choices) {n : Nat} {pos : SPos}
    (atPos : (log.filterMap marker)[n]? = some pos) :
    ∃ xs ys, log = xs ++ .read pos :: ys ∧ (edgeReads taken xs).length = n := by
  induction log generalizing taken n with
  | nil => simp at atPos
  | cons event log ih =>
    cases event with
    | choose j i =>
      obtain ⟨xs, ys, eq, len⟩ := ih (setTook taken j (some i)) (n := n) atPos
      exact ⟨.choose j i :: xs, ys, congrArg (List.cons _) eq, len⟩
    | read p =>
      cases n with
      | zero =>
        have eq : some p = some pos := atPos
        cases eq
        exact ⟨[], log, rfl, rfl⟩
      | succ n =>
        obtain ⟨xs, ys, eq, len⟩ := ih taken (n := n) atPos
        exact ⟨.read p :: xs, ys, congrArg (List.cons _) eq, congrArg Nat.succ len⟩

/-- Select by source index, even for a repeated read. The machine's observed
endpoints supply the edge key. Only earlier choices contribute at the read,
while the witness at the destination records the whole transition. -/
theorem source_read_prefix (accepts : R.Accepts program) (reads : R.Reads program)
    (hf : f ∈ (R.source program).fns) {e : SymEdge (R.setting program)}
    (he : e ∈ liveEdges (R.params program) (R.stateParams program) (R.source program) f)
    (hist : Array Event → (R.setting program).History) (records : ArrivalState SourcePt)
    (a : StepArrival SourcePt) (m : Machine SourcePt) (w : Wit) {r : ArrivalRecord SourcePt}
    (prior : records.get (recordKey a.strand a.frame) = some r)
    (from_ : PointReading.statement r.last = e.src) (to_ : joinPoint r.last a.frame.point = e.dst)
    {n : Nat} {pos : SPos}
    (atPos : (sourceReads ((R.stateParams program).localInvariant f) e.passed)[n]? = some pos) :
    let c := R.symbolic program
    let initial := fun x => r.took.lookup x
    let after := arrivalStep c.joinOf c.preds c.opens records a m
    let view := arrivalRead (R.setting program) hist referentBinding (some after) a.strand a.frame m
    ∃ xs ys, c.joinOf.itinerary e.src e.dst = some (xs ++ .read pos :: ys) ∧
      (edgeReads r.took xs).length = n ∧
      ((edgeReads r.took (xs ++ .read pos :: ys))[n]?).map (fun t => (t.1, fun x => t.2.lookup x)) =
        some (pos, SiteSteps.edgeValuation initial xs) ∧
      (witnessValuation (R.source program) view a.frame.act a.frame.point w).took =
        SiteSteps.edgeValuation initial (xs ++ .read pos :: ys) := by
  intro c initial after view
  obtain ⟨arrival, _, path, positions, _⟩ := edge_judgments accepts reads hf he
  rw [← positions] at atPos
  obtain ⟨xs, ys, eq, len⟩ := split_marker _ r.took atPos
  rw [eq] at path
  refine ⟨xs, ys, path, len, ?_⟩
  rw [← len]
  exact SiteSteps.witness_choices (R.source program) (R.symbolic program) hist records a m w prior
    (xs := xs) (ys := ys) (pos := pos) (by rw [from_, to_]; exact path)

end Kernel.DescribeProof.Formed
