module

public import Whitefoot.DescribeProof.Forms.CountedLeaves
public import Whitefoot.DescribeProof.Forms.CountedRows
public import Whitefoot.DescribeProof.Forms.CounterTest
public import Whitefoot.DescribeProof.Headers.Binder
public import Whitefoot.DescribeProof.PointEdges

/-!
# A counted loop's header, where an execution stands (part L8, #2122)

The state at the header reads the loop's binder and its upper endpoint by their
names, each at the root the preheader gave it (`Here.header_named`). An accepted
program has an edge that leaves the loop (`Here.loop_leaves`), and it goes to
the phase that ends the loop's scope (`leaves_loop`). So both rows a header has,
the statement's own and the one of a loop that is a site, go on by an edge of
the point (`Here.loop_tests`). The second launches its iterations where the range
is not empty, which no ordinary execution does.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes StateProof StateProof.Growing StateProof.Extend
open DescribeProof.RootsLive (Behind)

/-! ## The names at the header -/

section Names

variable {σ : StateSetting}

/-- The state reads a counted loop's binder and its upper endpoint by name, and
has both roots. -/
def ReadsCounter (x : String) (q : SPos) (st : State σ) : Prop :=
  (st.names.lookup x = some (binderName x (q ++ [0])) ∧ st.names.lookup "#upper" = some (hiddenName "upper" q)) ∧
    (st.rootVer (binderName x (q ++ [0]))).isSome = true ∧ (st.rootVer (hiddenName "upper" q)).isSome = true

theorem ReadsCounter.quiet {x : String} {q : SPos} {st next : State σ} (h : ReadsCounter x q st)
    (quiet : StateProof.Extend.Quiet st next) : ReadsCounter x q next := by
  unfold ReadsCounter
  rw [quiet.names, quiet.rootVer, quiet.rootVer]
  exact h

/-- The walk after a header ends at a point behind it, with no act left. -/
theorem chain_last {c : SrcCode σ} (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    {H : SPt} :
    ∀ (passed : List Passed) (start : SPt) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label (start, []) passed j pts).1, SymCode.into c x.1 = x.2) → Behind c H start →
      ∃ p, (passChain f inv base label (start, []) passed j pts).2.1 = (p, []) ∧ Behind c H p
  | [], start, _, _, _, behind => ⟨start, by simp [passChain], behind⟩
  | .header _ :: _, start, _, _, _, behind => ⟨start, by simp [passChain], behind⟩
  | .invariant ipos :: rest, start, j, pts, whole, behind => by
    cases found : inv ipos with
    | none =>
      have step : passChain f inv base label (start, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label (start, []) rest (j + 1) pts := by
        simp only [passChain, found]
      rw [step] at whole ⊢
      exact chain_last f inv base label rest start (j + 1) pts whole behind
    | some i =>
      have step : passChain f inv base label (start, []) (.invariant ipos :: rest) j pts =
          passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, []) rest (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" },
              .invariant start [] i s!"invariant {ipos}")]) := by
        rw [passChain]
        simp only [found]
        rfl
      rw [step] at whole ⊢
      have there : (({ base with tag := s!"{label} invariant {j}" } : SPt),
          (.invariant start [] i s!"invariant {ipos}" : Into σ SPt)) ∈
          (passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, []) rest (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" },
              .invariant start [] i s!"invariant {ipos}")])).1 := by
        obtain ⟨new, list, _⟩ := Formed.passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, []) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" }, .invariant start [] i s!"invariant {ipos}")])
        rw [list]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
      exact chain_last f inv base label rest _ (j + 1) _ whole (.invariant _ start i _ (whole _ there) behind)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The header of a counted loop's part of the code is entered by the loop
statement's own edge, which binds the binder. -/
theorem header_enters (reads : R.Reads src) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {settled : List (SPt × HeaderInfo)} (counts : RootTypes.AllCount g settled) {q : SPos} {part : HeaderPart (R.setting src)}
    (found : Formed.fnHeaderPart (R.params src) (R.stateParams src) (R.source src) g settled q = some part) {s0 : Tree}
    (stands : stmtAt g.body q = some s0) (kind : s0.stmt.prod = "for_stmt") {x : String}
    (one : bindsIn s0.stmt 0 = [x]) :
    ∃ e, part.2.2.1.2.2 = (SPt.of e.src, e.acts) ∧ RootTypes.Binds x (binderName x (q ++ [0])) q e ∧
      RootTypes.Counts g q part.2.2.1.2.1 := by
  obtain ⟨e0, _, _, _, info, shape0, _, _, own⟩ := Formed.headerPart_whole found
  obtain ⟨e, he, enters, headed, _, o, opened, shape, _⟩ := headerPart_shape _ _ _ _ _ found
  have same := (List.cons.inj (shape0.symm.trans shape : (_ :: _ : List _) = _ :: _)).1
  simp only [Prod.mk.injEq, Into.header.injEq] at same
  obtain ⟨_, at_, made, is⟩ := same
  rw [own]
  dsimp only
  unfold entersOwn at enters
  rw [Bool.and_eq_true] at enters
  have here : e.src.pos = q := eq_of_beq enters.1
  have zero : e.src.phase = 0 := eq_of_beq enters.2
  subst here
  have binds := RootTypes.binder_bound reads hg stands kind one zero
    (Formed.edge_at _ _ _ g (Formed.live_edge he).1).1 (fun none_ => by rw [none_] at headed; cases headed)
  have last : (chainOf g ((R.stateParams src).localInvariant g) e).2.2.1 = (SPt.of e.src, e.acts) := by
    rw [chainOf_none g _ e binds.1, binds.2.1]
    rfl
  refine ⟨e, ?_, binds, ?_⟩
  · rw [← last]
    exact Prod.ext at_ made
  · rw [is]
    exact headerInfo_counts counts opened

/-- Behind a counted loop's header each state reads the binder and the upper
endpoint. -/
theorem behind_counter {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    {g : SourceFn} {H : SPt} {q : SPos} {e : SymEdge (R.setting src)} {i : HeaderInfo} {x : String} (word : RootTypes.Word x)
    (into : SymCode.into (R.symbolic src) H = .header (SPt.of e.src) e.acts i)
    (binds : RootTypes.Binds x (binderName x (q ++ [0])) q e) (counts : RootTypes.Counts g q i) {s0 : Tree}
    (stands : stmtAt g.body q = some s0) (one : bindsIn s0.stmt 0 = [x]) {p : SPt}
    (behind : Behind (R.symbolic src) H p) : ∀ S, R.stateAt src p = some S → ReadsCounter x q S := by
  induction behind with
  | header =>
    intro S state
    obtain ⟨est, stateE, rfl⟩ := RootsLive.header_made h.static into state
    obtain ⟨_, _, wfE, formedIn, _⟩ := RootsLive.header_formed h.static into stateE
    have formed : est.actsFormed e.acts = true := by
      have mem := RootsLive.into_listed h.reads into fun eq => by cases eq
      have formed := (acceptedCodeFormed R src h.accepts h.reads).2 H (RootsLive.listed_order h.accepts h.reads mem)
      unfold SymCode.formedAt at formed
      dsimp only at formed
      rw [into, Bool.and_eq_true] at formed
      have here := formed.2
      have state' : stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some est := stateE
      simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
      exact here.1.1.1
    obtain ⟨_, _, _, _, _, _, _, nameX, rootX, _, _, nameU, rootU⟩ := Headers.Binds.together word binds formed
    have kept := (RootsLive.header_keeps h.laws (R.derives src) wfE formedIn).1.roots
    refine ⟨⟨?_, ?_⟩, kept _ (by rw [rootX]; rfl), kept _ rootU⟩
    · rcases RootsLive.header_names h.laws (R.derives src) wfE formedIn nameX with name | ⟨b, hb, named, name⟩
      · exact name
      · obtain ⟨s0', x', stands', _, one', root, _, is⟩ := counts b hb
        rw [stands] at stands'
        cases stands'
        rw [one] at one'
        cases one'
        rw [root] at name
        exact name
    · rcases RootsLive.header_names h.laws (R.derives src) wfE formedIn nameU with name | ⟨b, hb, named, _⟩
      · exact name
      · obtain ⟨s0', x', stands', _, one', _, _, is⟩ := counts b hb
        rw [stands] at stands'
        cases stands'
        rw [one] at one'
        cases one'
        exact absurd (by rw [← is, named]; decide) word.1
  | invariant y p inv site at_ _ ih =>
    intro S state
    obtain ⟨st, stateP, rfl⟩ := RootsLive.invariant_made h.static at_ state
    have wf : st.WellFormed = true := Formed.accepted_wellFormed R src h.accepts h.reads h.laws p st stateP
    exact (ih st stateP).quiet (RootsLive.invariant_quiet h.laws (R.derives src) (st := st.applyAll []) inv site wf)

end Names

/-! ## The edge past the loop -/

section Leaves

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- What a function's code records of an arrival is of an edge it goes on by,
with the choice that edge is. -/
theorem arrivals_choice {sig : EntrySig σ} (entry : sp.entry f = some sig) {a}
    (ha : a ∈ (buildFn prm sp src f settled).arrivals) {r} (hr : r ∈ a.2) :
    ∃ e ∈ Formed.liveEdges prm sp src f, a.1 = (e.src, e.dst) ∧ r.choice = some e.k := by
  unfold buildFn at ha
  rw [entry] at ha
  obtain ⟨key, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hx, same⟩ := List.mem_filter.1 hx
  obtain ⟨⟨e, vs, last, hdr⟩, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨walk, hw, shape⟩ := List.mem_map.1 hc
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hw
  have edge : e = e' := (congrArg Prod.fst shape).symm.trans
    (Formed.chainOf_edge f (sp.localInvariant f) e')
  subst edge
  refine ⟨e, he', (eq_of_beq same).symm, ?_⟩
  show (Arrive.withHeader _ _ _ _).choice = _
  unfold Arrive.withHeader
  split <;> rfl

theorem mk_key {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} {e : SymEdge σ} (he : e ∈ mkEdge f pt established k q acts none owns) :
    e.k = k ∧ q.isSome = true := by
  unfold mkEdge at he
  obtain ⟨⟨⟨_, _⟩, _⟩, hx, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, ?_⟩
  cases q with
  | none => simp at hx
  | some _ => rfl

end Leaves

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

/-- **At a counted loop's header the state reads the binder and the upper
endpoint.** -/
theorem Here.header_named (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received) (two : f.point.phase = 2)
    (kind : s0.stmt.prod = "for_stmt") {x : String} (one : bindsIn s0.stmt 0 = [x]) :
    ReadsCounter x f.point.pos st0 := by
  have reads := premises.reads
  have laws := premises.laws
  obtain ⟨settled, sig, entry, counts, P, table, _⟩ := part_placed R src premises.accepts reads laws h.mem
  have ordered := (code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  have headed : ∀ e ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point →
      Formed.headerOf e.passed = some f.point.pos := by
    intro e he dst
    have good := (Formed.live_arrives _ _ _ fn e he).1.1
    have loop : Formed.entryLoop fn.body f.point.pos f.point.phase = some f.point.pos := by
      unfold Formed.entryLoop
      rw [ite_eq_left ⟨two, by unfold Formed.prodAt; rw [h.stands, Option.map_some, kind]⟩]
    rw [← loop, ← dst]
    exact good
  have untagged : Formed.tagClass (SPt.of f.point).tag = 0 := by
    rw [SPt.of_plain h.caller]
    exact Formed.tagClass_empty
  rcases Formed.machine_entry _ _ _ fn settled entry h.caller mem with
    first | ⟨q, part, hq, found, e, he, dst, passes, inPart⟩ | ⟨_, _, _, e, he, dst, passes⟩
  · rw [first, Formed.entry_phase] at two
    cases two
  · obtain rfl : f.point.pos = q := Option.some.inj ((headed e he dst).symm.trans passes)
    have inTable : ∀ y ∈ part.1, SymCode.into (R.symbolic src) y.1 = y.2 := by
      intro y hy
      refine P.into y ?_
      rw [Formed.buildFn_table _ _ _ fn settled entry]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, List.mem_filterMap.2 ⟨_, hq, found⟩, hy⟩)))
    obtain ⟨e1, last, binds, counted⟩ := header_enters reads h.mem counts found h.stands kind one
    obtain ⟨e0, _, _, rest, info, shape, _, _, own⟩ := Formed.headerPart_whole found
    rw [own] at last counted
    dsimp only at last counted
    rw [shape] at inPart inTable
    have into := inTable _ (List.mem_append_left _ List.mem_cons_self)
    dsimp only at into
    rw [last] at into
    obtain ⟨p, ends, behind⟩ := chain_last fn ((R.stateParams src).localInvariant fn) (Formed.headerPt fn f.point.pos)
      "header" rest (Formed.headerPt fn f.point.pos) 0 []
      (fun y hy => inTable y (List.mem_append_left _ (List.mem_cons_of_mem _ hy)))
      (RootsLive.Behind.header (c := R.symbolic src))
    have word : RootTypes.Word x := by
      refine in_word (k := 0) reads h.mem h.stands x ?_
      have bare := stmt_same (stmt_bare_at reads h.mem h.stands)
      have same : bindsIn s0 0 = bindsIn s0.stmt 0 := by
        unfold bindsIn
        rw [bare]
      rw [same, one]
      exact List.mem_cons_self
    have is : i = .step p [] := by
      rcases List.mem_append.1 inPart with mem | mem
      · exfalso
        rcases List.mem_cons.1 mem with same | mem
        · have four := (congrArg (fun y : SPt => Formed.tagClass y.tag) (Prod.mk.inj same).1).symm.trans untagged
          exact absurd (Formed.tagClass_header.symm.trans four) (by decide)
        · obtain ⟨new, list, keys, _⟩ := Formed.passChain_facts (σ := R.setting src) fn
            ((R.stateParams src).localInvariant fn) (Formed.headerPt fn f.point.pos) "header" rest
            (Formed.headerPt fn f.point.pos, []) 0 []
          rw [list, List.nil_append] at mem
          obtain ⟨n, _, eq⟩ := keys _ mem
          have four := (congrArg (fun y : SPt => Formed.tagClass y.tag) eq).symm.trans untagged
          exact absurd ((Formed.tagClass_headerInvariant n).symm.trans four) (by decide)
      · have eq := (Prod.mk.inj (List.mem_singleton.1 mem)).2
        rw [ends] at eq
        exact eq
    have into' : SymCode.into (R.symbolic src) (SPt.of f.point) = .step p [] := by
      rw [← is]
      exact P.into _ mem
    have made := state_made (acceptedCodeFormed R src premises.accepts reads).1 h.state
    rw [into'] at made
    simp only [transfer, transferRule] at made
    cases before : stateAt (R.symbolic src) (R.derives src) p with
    | none =>
      rw [before] at made
      cases made
    | some S =>
      rw [before] at made
      obtain rfl := Option.some.inj made
      have wf : WF S := wellFormed_iff.1
        (Formed.accepted_wellFormed R src premises.accepts reads laws p S before)
      exact (behind_counter premises word into binds counted h.stands one behind S before).quiet
        (readMeasures_more laws wf).quiet
  · rw [headed e he dst] at passes
    cases passes

/-- **A counted loop's header has an edge that leaves the loop**, as an accepted
program's flow is complete. -/
theorem Here.loop_leaves (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (two : f.point.phase = 2) (kind : s0.stmt.prod = "for_stmt") :
    ∃ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, e.k = 1 := by
  obtain ⟨g, hg, named, reached⟩ := Formed.point_reached reads h.caller h.state
  have entered : f.point ∈ (R.source src).fns.map entryOf ++ (R.symbolic src).arrivals.map (·.1.2) := by
    refine List.mem_append.2 ?_
    rcases reached with first | ⟨e, he, dst⟩
    · exact .inl (List.mem_map.2 ⟨g, hg, first.symm⟩)
    · obtain ⟨settled, sig, entry, _, arrivals⟩ := Formed.part_built R src reads g hg
      obtain ⟨a, ha, eq⟩ := Formed.buildFn_arrivals _ _ _ g settled entry e he
      refine .inr (List.mem_map.2 ⟨a, ?_, by rw [eq]; exact dst⟩)
      rw [Formed.symbolic_arrivals]
      exact List.mem_flatMap.2 ⟨g, hg, arrivals ▸ ha⟩
  have flow := List.filter_eq_nil_iff.1 accepts.complete.1 f.point (List.mem_eraseDups.2 entered)
  have here : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of f.point) = some st0 := h.state
  have needed : neededEdges (R.params src) (R.source src) fn s0 f.point = some ([0, 1], []) := by
    have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
    unfold neededEdges
    dsimp only
    rw [test, two, kind]
    rfl
  simp only [here, h.fn_, h.stands, needed, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
    Option.map_some] at flow
  have flow := Bool.eq_false_iff.2 flow
  have all := (Bool.or_eq_false_iff.1 flow).1
  rw [Bool.not_eq_false'] at all
  obtain ⟨r, hr, choice⟩ := List.any_eq_true.1 (List.all_eq_true.1 all 1 (by simp))
  obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
  split at hr
  · rename_i from_
    rw [Formed.symbolic_arrivals] at hx
    obtain ⟨g', hg', hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨settled, sig, entry, _, arrivals⟩ := Formed.part_built R src reads g' hg'
    obtain ⟨e, he, key, same⟩ := arrivals_choice entry (arrivals ▸ hx) hr
    have at_ : e.src = f.point := by
      rw [key] at from_
      exact eq_of_beq from_
    obtain ⟨own, name, _⟩ := Formed.edge_from (.inl he)
    have eq : g' = fn := Formed.same_of_nodup_map reads.functionKeys g' hg' fn h.mem
      (name.symm.trans ((congrArg SourcePt.fn at_).trans h.named))
    subst eq
    rw [at_] at own
    refine ⟨e, own, ?_⟩
    rw [same] at choice
    exact Option.some.inj (eq_of_beq choice)
  · cases hr

/-! ## The row of a loop that is a site -/

/-- A row that stops while it reads the references of a launch stops for no
operation's domain. -/
theorem refs_quiet {r : StrandReach} {home : String → ActId} {k : List (String × Held) → Row SourcePt}
    (ends : ∀ refs t acc why, execRow r (k refs) t acc ≠ .stuck why) :
    ∀ (names : List String) (read : List (String × Held)) (t : Store) (acc : List RowEvent) (why : String),
      execRow r (readRefs home names read k) t acc = .stuck why → stuckOwner why ≠ some .operations
  | [], read, t, acc, why, eq => absurd eq (ends read t acc why)
  | n :: names, read, t, acc, why, eq => by
    simp only [readRefs, execRow] at eq
    split at eq
    · exact refs_quiet ends names _ t _ why eq
    · rw [← RowResult.stuck.inj eq, read_owned]
      intro no
      cases no

/-- The header of a loop that is a site reads the binder and the upper endpoint,
and then launches the iterations or leaves the loop. -/
theorem header_ends {pt : SourcePt} {pi : PosInfo} (info : posInfo fn pt.pos = some pi) (act : ActId) :
    ∃ ends : Held → Held → Row SourcePt,
      loopHeaderRow fn pt act = .read (Place.binding act (loopBinder pi.stmt pt.pos)) (fun i =>
        .read (Place.binding act (hiddenName "upper" pt.pos)) fun u => ends i u) ∧
      ∀ i u, (∃ lower upper, i = .owned (.int 64 false lower) ∧ u = .owned (.int 64 false upper) ∧
        ((lower < upper ∧ ends i u = readRefs (fun _ => act) (usedRefs fn [pt.pos]) [] fun refs => .finish (.goto { pt with
            phase := loopLaunchPhase, caller := some (.launch (some (lower, upper)) refs none) })) ∨
          (¬lower < upper ∧ ends i u = .finish (.goto { pt with phase := leavePhase 1 })))) ∨
        ends i u = .outside "a counted loop binder that is no u64" := by
  unfold loopHeaderRow
  rw [info]
  refine ⟨_, rfl, fun i u => ?_⟩
  split
  · rename_i lower upper
    refine .inl ⟨lower, upper, rfl, rfl, ?_⟩
    by_cases lt : lower < upper
    · exact .inl ⟨lt, ite_eq_left lt⟩
    · exact .inr ⟨lt, ite_eq_right lt⟩
  · exact .inr rfl

/-- **The test of a counted loop's header goes on by an edge of its point.** -/
theorem Here.loop_tests (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env entryStart received)
    (expressions : ExpressionsTake R src env entryStart m prior) (writes : WritesTake R src env entryStart m prior)
    (jumps : PlainJump R src m f strand) (two : f.point.phase = 2) (kind : s0.stmt.prod = "for_stmt") :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point))
      (R.SiteReached src) (Code.rowAt (R.code src) f.point f.act) m.store [] := by
  obtain ⟨pi, is, read⟩ := h.loop_read kind
  have row := h.atRow (h.after_start (by omega)) premises.static expressions writes read
  obtain ⟨_, _, _, x, _, _, one⟩ := counted_shape (stmt_derived premises.reads h.mem h.stands) kind
  obtain ⟨⟨binder, upper⟩, atx, atu⟩ := h.header_named premises two kind one
  obtain ⟨vx, atx⟩ := Option.isSome_iff_exists.1 atx
  obtain ⟨vu, atu⟩ := Option.isSome_iff_exists.1 atu
  have point : f.point = ⟨fn.name, f.point.pos, 2, none⟩ := source_same h.named rfl two h.caller
  have kind' : pi.stmt.prod = "for_stmt" := by rw [is]; exact kind
  have one' : bindsIn pi.stmt 0 = [x] := by rw [is]; exact one
  have edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point =
      counterEdges R src fn fn.name f.point.pos pi.stmt x := by
    have edges := read.edges
    generalize symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point = all at edges ⊢
    rw [edges, point]
    exact counter_edges kind' one'
  rcases h.shape with source | ⟨zero, _⟩ | ⟨_, header⟩
  · have begun := h.begun premises.validity source read
    rw [point] at row begun
    have takes := for_header_takes row kind' h.stands is.symm one' binder upper atx atu (formal?_of_name binder)
      (formal?_of_name upper) begun
    rw [← point] at takes
    rw [source, read.row, read.edges, ← h.own]
    exact takes
  · rw [two] at zero
    cases zero
  · -- The header of a loop that is a site.
    have leaves : counterGo fn f.point.pos pi.stmt 1 = some ((f.point.pos, leavePhase 1), []) := by
      obtain ⟨e, he, key⟩ := h.loop_leaves premises.accepts premises.reads two kind
      rw [edges] at he
      rcases List.mem_append.1 he with he | he
      · have no := (mk_key he).1
        rw [key] at no
        cases no
      · obtain ⟨t, go⟩ := Option.isSome_iff_exists.1 (mk_key he).2
        rw [go]
        unfold counterGo at go
        rw [is] at go
        exact congrArg some (leaves_loop premises.reads h.mem h.stands kind go)
    obtain ⟨pj, info, same, _⟩ := position_info h.stands
    obtain ⟨ends, steps, each⟩ := header_ends info f.act
    have name : loopBinder pj.stmt f.point.pos = binderName x (f.point.pos ++ [0]) := by
      unfold loopBinder
      rw [same, one]
      rfl
    rw [name, ← h.own] at steps
    have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand)
      premises.validity
    rw [header, ← h.own, steps] at stood
    have goes : goOn ⟨fn.name, f.point.pos, 2, none⟩ (counterGo fn f.point.pos pi.stmt 1) =
        .finish (.goto { f.point with phase := leavePhase 1 }) := by
      rw [leaves]
      exact congrArg (fun q => Row.finish (Control.goto q)) (source_same h.named.symm rfl rfl h.caller.symm)
    have row' := row
    rw [point] at row'
    have does := counter_test (R := R) (src := src) (name := fn.name) (pos := f.point.pos) (ends := ends)
      (Post := fun t ev c => (∀ q, c = .goto q → q.caller = none) →
        Went R src m prior s f st0 inputs strand.reach (counterEdges R src fn fn.name f.point.pos pi.stmt x) t ev c)
      row' kind' h.stands is.symm binder upper atx atu (formal?_of_name binder) (formal?_of_name upper) h.along stood
      (by
        intro i u acc does
        rcases each i u with ⟨lower, upper, rfl, rfl, ⟨_, eq⟩ | ⟨lt, eq⟩⟩ | eq
        · rw [eq]
          refine ⟨fun t ev c ran plain => ?_, fun why ran owner => ?_⟩
          · obtain ⟨q, rfl, launch⟩ := own_execRow_finishes (Q := fun c => ∃ q, c = .goto q ∧ q.caller ≠ none)
              strand.reach (readRefs_finishes _ (fun refs => .finish _ ⟨_, rfl, fun no => by cases no⟩) _ _) ran
            exact absurd (plain q rfl) launch
          · exact absurd owner (refs_quiet (fun refs t acc why no => by simp [execRow] at no) _ _ _ _ why ran)
        · have does : Does strand.reach _ (R.SiteReached src) (goOn ⟨fn.name, f.point.pos, 2, none⟩
              (counterGo fn f.point.pos pi.stmt (if lower < upper then 0 else 1))) _ acc := does
          rw [ite_eq_right lt, goes] at does
          rw [eq]
          exact ⟨fun t ev c ran _ => does.1 t ev c ran, does.2⟩
        · rw [eq]
          exact does_outside fun owner => absurd owner (by decide +kernel))
    have whole : Code.rowAt (R.code src) f.point f.act = _ := (header.trans (by rw [← h.own])).trans steps
    rw [whole, edges]
    refine ⟨fun t ev c eq => does.1 t ev c eq fun q same => ?_, does.2⟩
    subst same
    refine jumps t ev q ?_
    rw [whole]
    exact eq

end Rows

end Kernel.FormsProof
