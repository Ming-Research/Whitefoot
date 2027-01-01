module

public import Whitefoot.Reachability
public import Whitefoot.OwnProofs.CapturePrefix
public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.OwnProofs.CountedRuns
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.OwnProofs.MemberRows
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.SafetyProof.HeaderFrames
public import Whitefoot.SafetyProof.Ordered
public import Whitefoot.SafetyProof.SequentialArrivals

/-! # The two reads at the projected counted header -/

@[expose] public section

namespace Kernel.MemberEntry

variable {C P T : Type} [Code C P] [DecidableEq T]

theorem projectedKindsAtCut (d : RowDone C P T) {runs : Nat → String → Option Bool}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs (Code.entryStart (P := P) d.R.code).args = true)
    {ms : Nat → Machine SourcePt} {i : Nat}
    (bounds : ∀ j ≤ i, DescribeProof.StoreCounts (ms j).store)
    (earlier : ∀ u, d.R.StrictlyBefore d.m u → HeaderStore ms i u.store)
    {b : Machine P} {old : InOrder.Kept}
    (view : b.store = (ms i).asSource.store) (carry : old.Carries b d.m)
    (retained : RetainedAt ms i old) :
    ReferenceKinds.Kinds d.toRowContext runs d.store := by
  have current := projectedCounts view carry (bounds i (Nat.le_refl _)) (retained.counts bounds)
  have counts : ∀ u, d.R.UpTo d.m u → ∀ p h, u.store.get? p = some h → h.counted := by
    rintro u (prior | ⟨_, rfl⟩)
    · exact (earlier u prior).counts bounds
    · exact current
  obtain ⟨_, live, lookup, _, _, _, stack⟩ := d.running
  have held := ReferenceKinds.held_before (R := d.R) named formed counts d.reached live
    lookup stack d.fn d.j d.b d.point d.body
  exact ReferenceKinds.final d.toRowContext (RowShape.endShaped d) named
    (runs := runs) (ReferenceKinds.events_formed formed d.body d.atWhole)
    (ReferenceKinds.kinds_of d.toRowContext current held)

#print axioms projectedKindsAtCut

/-- The checked steps of a call argument cannot introduce a key list.
A keyed selection therefore comes from the reference held at the end
of argument evaluation, including any rebinding in this row. -/
theorem keyedArgumentAtCut (d : RowWhole C P T)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    {callee : Nat} {pre post : List (Ev T)} {e : Ev T}
    {args : List (Arg T)} {ws : List (RPlace T)} {i : Nat} {p : RPlace T}
    {base : RunBase} {es : List Place}
    (split : d.node.evs = pre ++ e :: post)
    (call : (∃ dest tail, e = .call callee args ws dest tail) ∨
      (∃ q, e = .update q callee args ws))
    (arg : args[i]? = some (.ref p))
    (selected : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p =
      some (.elems base es)) (keyed : base.keyed = true) :
    ∃ x ty keys, d.b.decl? x = some (ty, .ref) ∧
      d.store.root? (.binding d.f.act x) = some (.range base es keys) := by
  have calls : WritableStates.Calls e := by
    rcases call with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact .inl ⟨_, _, _, _, _, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl⟩
  have passed : p ∈ e.refArgs := by
    rcases call with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? arg, rfl⟩
  obtain ⟨direct, inside, _⟩ := WritableStates.argument_facts d split calls passed
  have J := EventCut.EventJudged.of_node d.reached.1.1 d.reached.1.2.1 d.reached.1.2.2.1
    d.reached.1.2.2.2.1 d.reached.1.2.2.2.2.2.2.2.2.1 named d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) split
  unfold resolveFormation at selected
  rw [RowOperands.resolve_split] at selected
  cases start : RowOperands.startSel d.context d.store d.f.act [] p with
  | none =>
    rw [start, RowOperands.foldl_none] at selected
    cases selected
  | some x =>
    rw [start] at selected
    rcases List.eq_nil_or_concat (writtenSteps d.context p).2 with nil | ⟨ss, a, eq⟩
    · rw [nil] at selected
      obtain rfl := Option.some.inj selected
      cases through : holderOf d.context p with
      | none =>
        simp only [RowOperands.startSel, through] at start
        rcases (J.named p inside).root with ⟨w, root⟩ | ⟨w, root⟩ <;>
          rw [root] at start <;> cases start
      | some r =>
        simp only [RowOperands.startSel, through, List.lookup] at start
        obtain ⟨h, get, hs⟩ := Option.bind_eq_some_iff.mp start
        obtain ⟨ty, decl⟩ := RowOperands.isRef_decl (RowOperands.holder_some through).1
        cases h with
        | owned | ref => cases hs
        | range b ys keys =>
          cases hs
          exact ⟨r, ty, keys, decl, get⟩
    · rw [List.concat_eq_append] at eq
      rw [eq, List.foldl_append] at selected
      obtain ⟨y, _, step⟩ := Option.bind_eq_some_iff.mp selected
      have no : a ≠ .deref := by
        rintro rfl
        exact direct (by rw [eq]; simp)
      have run := ReferenceKinds.step_run no (RowOperands.formation_sel step)
      have last : a ∈ p.steps :=
        PlaceReads.written_sub (c := d.context) (by rw [eq]; simp)
      cases a <;> simp [Sel.run?, keyed, StepR.run?] at run
      exact absurd last (EventCut.no_keys (J.direct p inside) _)

#print axioms keyedArgumentAtCut

theorem keyedArgumentBound (d : RowDone C P T) {runs : Nat → String → Option Bool}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs (Code.entryStart (P := P) d.R.code).args = true)
    {ms : Nat → Machine SourcePt} {n : Nat}
    (bounds : ∀ j ≤ n, DescribeProof.StoreCounts (ms j).store)
    (earlier : ∀ u, d.R.StrictlyBefore d.m u → HeaderStore ms n u.store)
    {b : Machine P} {old : InOrder.Kept}
    (view : b.store = (ms n).asSource.store) (carry : old.Carries b d.m)
    (retained : RetainedAt ms n old)
    {callee : Nat} {pre post : List (Ev T)} {e : Ev T}
    {args : List (Arg T)} {ws : List (RPlace T)} {i : Nat} {p : RPlace T}
    {base : RunBase} {es : List Place}
    (split : d.node.evs = pre ++ e :: post)
    (call : (∃ dest tail, e = .call callee args ws dest tail) ∨
      (∃ q, e = .update q callee args ws))
    (arg : args[i]? = some (.ref p))
    (selected : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p =
      some (.elems base es)) (keyed : base.keyed = true) :
    es.length < 2 ^ 64 := by
  obtain ⟨x, ty, keys, decl, get⟩ :=
    keyedArgumentAtCut d.toRowWhole named split call arg selected keyed
  have kinds := projectedKindsAtCut d named formed bounds earlier view carry retained
  exact (kinds x ty decl (.range base es keys) (.elems base es) get rfl).2

#print axioms keyedArgumentBound

/-- A declared reference written by an ordinary row has a bounded
range at the end of that row. The projection uses the names of the
running frame before the control can remove it. Only stores through
that turn enter the reference tracking argument. -/
theorem writtenRangeAtCut (d : RowDone C P T) {runs : Nat → String → Option Bool}
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog runs (Code.entryStart (P := P) d.R.code).args = true)
    {ms : Nat → Machine SourcePt} {i : Nat}
    (bounds : ∀ j ≤ i, DescribeProof.StoreCounts (ms j).store)
    (earlier : ∀ u, d.R.StrictlyBefore d.m u → HeaderStore ms i u.store)
    {b : Machine P} {old left : InOrder.Kept}
    (view : b.store = (ms i).asSource.store) (carry : old.Carries b d.m)
    (retained : RetainedAt ms i old)
    {t : Store} (out : d.store = left.store (t.renamed (viewNames (ms i).running)))
    {act : ActId} {name x : String} {ty : T}
    (mapped : viewNames (ms i).running (.binding act name) = .binding d.f.act x)
    (decl : d.b.decl? x = some (ty, .ref))
    {base : RunBase} {es keys : List Place}
    (hit : t.root? (.binding act name) = some (.range base es keys)) :
    es.length < 2 ^ 64 := by
  have finalKinds := projectedKindsAtCut d named formed bounds earlier view carry retained
  let rename := viewNames (ms i).running
  have read : (t.renamed rename).get? (Place.binding d.f.act x) =
      some ((Held.range base es keys).renamed rename) := by
    have eq := Store.root?_renamed (viewNames_injective (ms i).running) t (.binding act name)
    rw [mapped, hit] at eq
    exact eq
  have got : d.store.root? (.binding d.f.act x) = some ((Held.range base es keys).renamed rename) := by
    rw [out]
    exact KeptSteps.get_store left read
  have small := (finalKinds x ty decl _ (.elems ⟨base.toPlace.renamed rename, base.start⟩
    (es.map (·.renamed rename))) got rfl).2
  simpa only [ReferenceKinds.Small, List.length_map] using small

#print axioms writtenRangeAtCut

/-- A boundary before one of the two events can only precede the
first read or follow that read. In particular, the continuation after
the second read need not have run or preserved the store. -/
private theorem beforeHeaderEvent (d : RowPart C P T)
    {i top : String} {p : Place} {next : Held → Row P}
    (shape : Code.rowAt d.R.code d.f.point d.f.act = .read p next)
    (events : d.node.evs = [.read (wholeOf i), .branch (wholeOf top)])
    {pre post : List (Ev T)} {e : Ev T} {row : Row P} {u : Store} {acc : List RowEvent}
    (split : d.node.evs = pre ++ e :: post)
    (cut : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc)
    (atEvent : (RowEvent.accesses acc).length =
      (nodeAccesses d.widths d.context d.input pre).length) :
    u = d.m.store := by
  have before := cut.beforeAccess d.f.point 0
  rw [Nat.add_zero, shape, atEvent] at before
  have endCut : execRow d.st.reach (Row.beforeAccess d.f.point 0 row) u acc =
      .ok u acc (.goto d.f.point) := by simp only [Row.beforeAccess, execRow]
  rw [endCut] at before
  rw [events] at split
  cases pre with
  | nil =>
    change RowResult.ok d.m.store [] (.goto d.f.point) = RowResult.ok u acc (.goto d.f.point) at before
    exact (RowResult.ok.inj before).1.symm
  | cons head tail =>
    obtain ⟨rfl, rest⟩ := List.cons.inj split
    cases tail with
    | nil =>
      change execRow d.st.reach (.read p fun _ => .finish (.goto d.f.point)) d.m.store [] =
        .ok u acc (.goto d.f.point) at before
      rw [execRow] at before
      split at before
      · rw [execRow] at before
        exact (RowResult.ok.inj before).1.symm
      · cases before
    | cons y ys =>
      have size := congrArg List.length rest
      simp at size

/-- Each event of the node starts in the header's initial store. -/
def HeaderStores (d : RowPart C P T) : Prop :=
  ∀ {pre post : List (Ev T)} {e : Ev T} {row : Row P} {u : Store} {acc : List RowEvent},
    d.node.evs = pre ++ e :: post →
    RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc →
    (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length →
    u = d.m.store

theorem projectedHeaderRow (d : RowPart C P T) {runs : String → Option Bool}
    (stable : HeaderStores d)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (held : ReferenceKinds.HeldSo d.b runs d.m.store d.f.act)
    (counts : ∀ loc h, d.m.store.get? loc = some h → h.counted)
    (word : ∀ h, fitsTy d.R.tc d.R.tc.word h = true ↔ h.isInt 64 false = true) :
    RowAnswers d.R.tc d.st.reach (Code.rowAt d.R.code d.f.point d.f.act)
      (nodeTape (keyWidths (d.R.val d.m d.f)).key d.context runs d.input d.node) d.m.store := by
  have refs : ReadsTyped.RowKinded d runs := by
    intro pre post e row u acc split cut atEvent
    rw [stable split cut atEvent]
    intro x kind v sel given ref get chosen
    obtain ⟨_, ty, decl⟩ := ReferenceKinds.kind_slot given ref
    have value : DescribeProof.Loop.ReturnValue d.b runs x v :=
      ⟨⟨ty, decl⟩, sel, chosen, held x ty decl v sel get chosen⟩
    have typed := value.admits word (counts (Place.binding d.f.act x) v get)
    rw [given] at typed
    exact typed
  exact ReadsTyped.row_answers d partBoundariesHold named refs _ _ _ .entry

#print axioms projectedHeaderRow

/-- Neither of the two whole bindings resolves through a key. The
physical and projected valuations may therefore use different widths. -/
theorem endpointTape {c : Ctx T} {node : Node T} {i top : String}
    (events : node.evs = [.read (wholeOf i), .branch (wholeOf top)])
    (runs : String → Option Bool) (input : AState T) (left right : KeyWidths) :
    nodeTape left c runs input node = nodeTape right c runs input node := by
  unfold nodeTape
  rw [events]
  rfl

#print axioms endpointTape

/-- Endpoint and preparation reads share the same projection prefix.
Reference formation uses only that prefix, including the retained names. -/
private theorem headerBoundary (d : RowPart C P T) {x : SourceTypes T}
    {m : Machine SourcePt} {b : Machine P} {k : InOrder.Kept}
    (stable : HeaderStores d)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog x.runs (Code.entryStart (P := P) d.R.code).args = true)
    (prior : ∀ u, d.R.StrictlyBefore d.m u → ∀ loc h, u.store.get? loc = some h → h.counted)
    (physicalCounts : ∀ loc h, m.store.get? loc = some h → h.counted)
    (kept : ∀ entry ∈ k.roots, entry.2.counted)
    (view : b.store = m.asSource.store) (carry : k.Carries b d.m)
    (word : ∀ h, fitsTy d.R.tc d.R.tc.word h = true ↔ h.isInt 64 false = true) :
    d.st.reach.redirect = [] ∧ d.f.act ∈ d.m.store.acts ∧
    (∀ loc h, d.m.store.get? loc = some h → h.counted) ∧
    ReferenceKinds.HeldSo d.b (x.runs d.fn) d.m.store d.f.act ∧
    RowAnswers d.R.tc d.st.reach (Code.rowAt d.R.code d.f.point d.f.act)
      (nodeTape (keyWidths (d.R.val d.m d.f)).key d.context (x.runs d.fn) d.input d.node) d.m.store := by
  obtain ⟨_, alive, found, _, _, _, stack⟩ := d.running
  have red : d.st.redirect = [] :=
    ((reached_strands d.reached.1 d.reached.2.2.1).2.2 d.st
      (List.mem_of_find?_eq_some found)).redirect
  have straight : d.st.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact red
  have current := projectedCounts view carry physicalCounts kept
  have counts : ∀ u, d.R.UpTo d.m u → ∀ loc h, u.store.get? loc = some h → h.counted := by
    rintro u (earlier | ⟨_, rfl⟩)
    · exact prior u earlier
    · exact current
  have held := ReferenceKinds.held_before (R := d.R) named formed counts d.reached alive
    found stack d.fn d.j d.b d.point d.body
  have live : d.f.act ∈ d.m.store.acts := by
    exact d.reached.2.2.1.frameLive (f := d.f) found (by rw [stack]; exact List.mem_cons_self)
  have answers := projectedHeaderRow d stable named held current word
  exact ⟨straight, live, current, held, answers⟩

/-- The original two-word tape for the earlier turn of a counted
launch. There is no hypothesis about preparation names, a successful
launch, or the bounds that the consumer will infer from the answers. -/
theorem headerTurn (d : RowPart C P T) {K : Type} {x : SourceTypes T} {started : Started SiteCode}
    {env : Env} {s : StrandId}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K}
    {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    {f : Frame SourcePt} {st : Strand SourcePt} {m : Machine SourcePt} {b : Machine P}
    {k : InOrder.Kept} {rest : Held → Held → Row P} (physical : Valuation)
    (typed : SourceTyped x started.code d.R.tc d.R.pr d.R.prog nodes fns site)
    (point : nodes f.point = some (d.fn,d.j))
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ started.code.hasMember w = true)
    (body : started.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : started.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (shape : Code.rowAt d.R.code d.f.point d.f.act =
      .read (Place.binding d.f.act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding d.f.act (hiddenName "upper" f.point.pos)) (rest v))
    (stable : HeaderStores d)
    (expand : ∀ (kw : KeyWidths), ∃ widths,
      expandBlocks (nodeTape sourceWidths d.context (x.runs d.fn) d.input d.node) widths =
        some (nodeTape kw d.context (x.runs d.fn) d.input d.node))
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog x.runs (Code.entryStart (P := P) d.R.code).args = true)
    (prior : ∀ u, d.R.StrictlyBefore d.m u → ∀ loc h, u.store.get? loc = some h → h.counted)
    (physicalCounts : ∀ loc h, m.store.get? loc = some h → h.counted)
    (kept : ∀ entry ∈ k.roots, entry.2.counted)
    (view : b.store = m.asSource.store) (carry : k.Carries b d.m)
    {ty : SourceTyping}
    (accepts : sourceRejections started.code.base.params started.code.base.source ty = [])
    (sitesFormed : SitesFormed started.code)
    (texts : ReaderTexts started.code.base.params started.code.base.source)
    (once : ty.SettlesAsRows started.code.base.params started.code.base.source)
    (run : OrderedFrame started env m s st f)
    (act : (m.statementFrame f).act = d.f.act) :
    RowAnswers d.R.tc st.reach (started.code.rowAt f.point f.act)
      (nodeTape (keyWidths physical).key d.context (x.runs d.fn) d.input d.node) m.store := by
  have absent := noHeaderLaunch role phase
  have mapped := (headerPlacesAtTop accepts sitesFormed texts once run).2
  rw [act] at mapped
  have checked := typed.rows _ f.act _ _ _ _ _ point d.nodeAtRow
  have header := headerPlan x d.R.tc f.act absent role body phase loop info
  have words (kw : KeyWidths) : nodeTape kw d.context (x.runs d.fn) d.input d.node =
      [some (.value d.R.tc.word), some (.value d.R.tc.word)] := by
    obtain ⟨_, expanded⟩ := expand kw
    exact (headerWords checked header expanded).2
  obtain ⟨straight, live, _, _, answers⟩ :=
    headerBoundary (x := x) d stable named formed prior physicalCounts kept view carry typed.sound.word
  obtain ⟨_, _, row⟩ := headerLocations f.act absent role body phase loop info
  rw [shape, words] at answers
  rw [row, words]
  exact headerEndpoints view carry mapped straight live answers

#print axioms headerTurn

/-- With the statement comparison for this turn, the same two reads
also justify the preparation suffix. No successful launch is required. -/
theorem headerWithCopies (d : RowPart C P T) {K : Type} {x : SourceTypes T}
    {R : Realized (Started SiteCode) SourcePt T} {s : StrandId}
    {fns : Prog T K} {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    {f : Frame SourcePt} {st : Strand SourcePt} {m : Machine SourcePt} {b : Machine P}
    {k : InOrder.Kept} {rest : Held → Held → Row P}
    (typed : SourceTyped x R.code.code R.tc R.pr R.prog R.nodeOf.node fns site)
    (point : R.nodeOf f.point = some (d.fn, d.j))
    (found : nodeAt? R.tc R.prog R.pr d.fn d.j = some (d.context, d.input, d.node))
    (checks : StatementAttempts R m st f d.context d.input d.node)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (body : R.code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : R.code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (shape : Code.rowAt d.R.code d.f.point d.f.act =
      .read (Place.binding d.f.act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding d.f.act (hiddenName "upper" f.point.pos)) (rest v))
    (events : d.node.evs = [.read (wholeOf (loopBinder pi.stmt f.point.pos)),
      .branch (wholeOf (hiddenName "upper" f.point.pos))])
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (formed : referencesFormed d.R.prog x.runs (Code.entryStart (P := P) d.R.code).args = true)
    (prior : ∀ u, d.R.StrictlyBefore d.m u → ∀ loc h, u.store.get? loc = some h → h.counted)
    (physicalCounts : ∀ loc h, m.store.get? loc = some h → h.counted)
    (kept : ∀ entry ∈ k.roots, entry.2.counted)
    (view : b.store = m.asSource.store) (carry : k.Carries b d.m)
    {ty : SourceTyping}
    (accepts : sourceRejections R.code.code.base.params R.code.code.base.source ty = [])
    (sitesFormed : SitesFormed R.code.code)
    (texts : ReaderTexts R.code.code.base.params R.code.code.base.source)
    (once : ty.SettlesAsRows R.code.code.base.params R.code.code.base.source)
    (run : OrderedFrame R.code R.env m s st f)
    (act : (m.statementFrame f).act = d.f.act) :
    let kw := (keyWidths (R.val m f)).key
    RowAnswers R.tc st.reach (Code.rowAt R.code f.point f.act)
      (nodeTape kw d.context (x.runs d.fn) d.input d.node) m.store ∧
    RowAnswers R.tc st.reach (Code.rowAt R.code f.point f.act)
      (nodeTape kw d.context (x.runs d.fn) d.input (d.node.preparing (usedRefs fn [f.point.pos]))) m.store := by
  have cells : R.tc = d.R.tc := by
    obtain ⟨_, _, _, _, eq⟩ := nodeAt?_some found
    exact (congrArg Ctx.tc eq).symm
  have word := typed.sound.word
  rw [cells] at word
  obtain ⟨straight, live, counts, held, answers⟩ :=
    headerBoundary (x := x) d (beforeHeaderEvent d shape events) named formed prior physicalCounts kept view carry word
  have read : (m.statementFrame f).readAct = (m.statementFrame f).act := by
    rcases role with bare | ⟨w, member, _⟩
    · simp [Frame.readAct, PointReading.act, Machine.statementFrame, Frame.asStatement,
        SourcePt.atSite, SourcePt.inside, SourcePt.callAct?, bare]
    · simp [Frame.readAct, PointReading.act, Machine.statementFrame, Frame.asStatement,
        SourcePt.atSite, SourcePt.inside, SourcePt.callAct?, member, MemberAt.atSite, MemberAt.whole]
  have widths := endpointTape (c := d.context) events (x.runs d.fn) d.input
  refine headerAtFrame (kw := (keyWidths (R.val m f)).key) (widths := []) (rest := rest)
    typed point found checks role body phase loop info accepts sitesFormed texts once run
    view carry counts ?_ ?_ events straight ?_ ?_
  · rw [read, act]
    exact held
  · have checked := typed.rows _ f.act _ _ _ _ _ point found
    have header := headerPlan x R.tc f.act (noHeaderLaunch role phase) role body phase loop info
    rw [widths (keyWidths (R.val m f)).key sourceWidths, (headerKinds checked header).1]
    rfl
  · rw [act]
    exact live
  · rw [shape, widths _ (keyWidths (R.val m f)).key] at answers
    rw [act, cells]
    exact answers

#print axioms headerWithCopies

private theorem refEvents {home : String → ActId} {s out : Store} {r : StrandReach}
    {names : List String} {vs : List (String × Held)} {next : List (String × Held) → SourcePt}
    {acc es : List RowEvent} {ctl : Control SourcePt}
    (before : ∀ a ∈ RowEvent.accesses acc, a.kind = .read ∧ a.claim = false)
    (ran : execRow r (readRefs home names vs fun xs => .finish (.goto (next xs))) s acc =
      .ok out es ctl) :
    ∀ a ∈ RowEvent.accesses es, a.kind = .read ∧ a.claim = false := by
  induction names generalizing vs acc with
  | nil =>
    rw [readRefs, execRow] at ran
    cases ran
    exact before
  | cons name names ih =>
    rw [readRefs, execRow] at ran
    split at ran
    · refine ih ?_ ran
      rw [RowEvent.accesses_append]
      intro a mem
      rcases List.mem_append.mp mem with old | last
      · exact before a old
      · simp [RowEvent.accesses] at last
        subst a
        exact ⟨rfl, rfl⟩
    · cases ran

/-- Both endpoints and all optional reference reads are ordinary reads,
including after the projection has changed the final control. -/
theorem headerEdgeReads {r : StrandReach} {s out : Store} {es : List RowEvent}
    {ctl : Control P} {k : Control SourcePt → Control P} {lo hi : Place}
    {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (ran : execRow r (InOrder.row k (headerReads lo hi home names next leave)) s [] =
      .ok out es ctl) :
    ∀ a ∈ RowEvent.accesses es, a.kind = .read ∧ a.claim = false := by
  rw [InOrder.exec] at ran
  cases h : execRow r (headerReads lo hi home names next leave) s [] with
  | stuck => rw [h, InOrder.result] at ran; cases ran
  | ok t events control =>
    rw [h, InOrder.result] at ran
    cases ran
    rw [headerReads, execRow] at h
    split at h
    · rw [execRow] at h
      split at h
      · split at h
        · split at h
          · refine refEvents ?_ h
            simp [RowEvent.accesses]
          · rw [execRow] at h
            cases h
            simp [RowEvent.accesses]
        · cases h
      · cases h
    · cases h

#print axioms headerEdgeReads

private theorem storeOfReads {r : StrandReach} {start row : Row P} {initial u : Store}
    {acc : List RowEvent} (path : RowPrefix r start initial row u acc)
    (reads : ∀ a ∈ RowEvent.accesses acc, a.kind = .read) : u = initial := by
  induction path with
  | entry => rfl
  | step pre move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads
    exact (move.read_store (reads _ (List.mem_append_right _ List.mem_cons_self))).trans
      (ih fun a mem => reads a (List.mem_append_left _ mem))

/-- A successful read-only projection preserves the store at every cut,
even for a node with events that have no corresponding access. -/
theorem headerStoresOnEdge (d : RowPart C P T) {out : Store} {es : List RowEvent} {ctl : Control P}
    (ran : execRow d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store [] = .ok out es ctl)
    (reads : ∀ a ∈ RowEvent.accesses es, a.kind = .read) : HeaderStores d := by
  intro pre post e row u acc _ cut _
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ (cut.runs.symm.trans ran)
  rw [eq, RowEvent.accesses_append] at reads
  exact storeOfReads cut (fun a mem => reads a (List.mem_append_left _ mem))

#print axioms headerStoresOnEdge

/-- A comparison machine can have its own trace and step numbers.
Only its stack's children affect which results remain to be joined. -/
theorem boundaryReads {Q : Type} {m : Machine SourcePt} {b : Machine Q}
    (point : SourcePt → Q) (frames : List (Frame SourcePt) → List (Frame Q))
    (steps : StrandId → Nat → Nat)
    (children : ∀ i fs, ((frames fs).any fun g => g.children.contains i) =
      fs.any fun f => f.children.contains i)
    (view : b.store = m.asSource.store) (objects : b.objects = m.objects)
    (ended : b.ended = m.ended) (host : b.endedByHost = m.endedByHost)
    (stacks : b.strands = m.strands.map (InOrder.strand point frames steps)) :
    SequentialArrivals.Reads (InOrder.strand point frames steps) m b := by
  refine ⟨?_, objects, ended, host, stacks, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro o
    rw [view]
    have same : storeHandles (m.store.renamed (viewNames m.running)) = storeHandles m.store := by
      unfold storeHandles Store.renamed
      rw [List.flatMap_map]
      refine congrArg (List.flatMap · m.store.roots) ?_
      funext x
      obtain ⟨r, v⟩ := x
      cases v <;> rfl
    exact congrArg (List.count o) same
  · intro x o
    change (InOrder.mode point x.mode).begun o = x.mode.begun o
    cases x.mode <;> rfl
  · intro i
    unfold Machine.joinsLater
    rw [stacks, List.any_map]
    refine congrArg (List.any m.strands) (funext fun x => ?_)
    have waits : (InOrder.mode point x.mode).joins i = x.mode.joins i := by cases x.mode <;> rfl
    change ((InOrder.mode point x.mode).joins i || (frames x.frames).any fun g => g.children.contains i) = _
    rw [waits, children] <;> rfl

theorem boundaryDistinct {Q : Type} {m : Machine SourcePt} {b : Machine Q}
    {strand : Strand SourcePt → Strand Q} (same : SequentialArrivals.Reads strand m b)
    (view : b.store = m.asSource.store) (original : m.Distinct) : b.Distinct := by
  constructor
  · rw [view]
    have keys : m.asSource.store.roots.map Prod.fst =
        (m.store.roots.map Prod.fst).map (viewNames m.running) := by
      change (m.store.roots.map fun x => (viewNames m.running x.1, x.2.renamed (viewNames m.running))).map
        Prod.fst = _
      rw [List.map_map, List.map_map] <;> rfl
    rw [keys]
    exact List.Pairwise.map _ (fun a b ne eq => ne (viewNames_injective _ a b eq)) original.roots
  · rw [view]
    exact original.acts
  · rw [same.objects]
    exact original.objects
  · rw [same.strands, List.map_map]
    have ids : (fun st : Strand Q => st.id) ∘ strand = fun st => st.id := funext same.id
    rw [ids]
    exact original.strands

/-- Keep each original activation for the pairing test in push. The
point and destinations use the names of the boundary being read. -/
def boundaryFrame (m : Machine SourcePt) (f : Frame SourcePt) : Frame SourcePt :=
  { m.statementFrame f with act := f.act }

theorem boundaryFrame_readAct (m : Machine SourcePt) (f : Frame SourcePt) :
    (boundaryFrame m f).readAct = f.readAct := by
  suffices ∀ p : SourcePt, PointReading.act (p.atSite (viewNames m.running)) f.act =
      PointReading.act p f.act from this f.point
  rintro ⟨fn, pos, phase, caller⟩
  cases caller with
  | none => rfl
  | some role =>
    cases role with
    | call _ | member _ => rfl
    | launch _ _ inside => cases inside <;> rfl

#print axioms boundaryFrame_readAct

section Boundary
open InOrder

/-- After pairing, a body statement executes at the combined activation.
A call still uses the saved member activation, and a returning point keeps
its saved frames. -/
def statementSpeaker (g : Frame (InOrder.Point SourcePt)) : Frame (InOrder.Point SourcePt) :=
  { g with point := match g.point with
    | .member p a fs => if p.inside.isSome then .own p else .member p a fs
    | pt => pt }

theorem statementSpeaker_call {g : Frame (InOrder.Point SourcePt)} {p : SourcePt}
    {act : ActId} {fs : List (Frame SourcePt)} {starter : ActId}
    (point : g.point = .member p act fs) (call : p.caller = some (.call starter)) :
    statementSpeaker g = g := by
  have outside : p.inside = none := by simp [SourcePt.inside, call]
  unfold statementSpeaker
  rw [point]
  change { g with point := if p.inside.isSome then .own p else .member p act fs } = g
  rw [outside]
  change { g with point := InOrder.Point.member p act fs } = g
  rw [← point]

theorem statementSpeaker_return {g : Frame (InOrder.Point SourcePt)} {p : SourcePt}
    {act : ActId} {fs : List (Frame SourcePt)} (point : g.point = .returning p act fs) :
    statementSpeaker g = g := by
  unfold statementSpeaker
  rw [point]
  change { g with point := InOrder.Point.returning p act fs } = g
  rw [← point]

#print axioms statementSpeaker_call
#print axioms statementSpeaker_return

def boundaryStack {Ty : Type} (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt)
    (fs : List (Frame SourcePt)) : List (Frame (InOrder.Point SourcePt)) :=
  (stack nodes (fs.map (boundaryFrame m))).map statementSpeaker

theorem boundaryTop {Ty : Type} (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt)
    (f : Frame SourcePt) (fs : List (Frame SourcePt))
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w))
    (active : nodes.memberEnd (m.statementFrame f).point = none)
    (pair : ∀ w, f.point.caller = some (.member w) →
      f.act ≠ w.base ∧ f.dests = [] ∧ f.children = [] ∧
      ∃ g rest, stack nodes (fs.map (boundaryFrame m)) = g :: rest ∧ g.act = w.base) :
    ∃ g rest, boundaryStack nodes m (f :: fs) = g :: rest ∧
      g.point = .own (m.statementFrame f).point ∧ g.act = (m.statementFrame f).act ∧
      g.origin = f.origin := by
  change ∃ g rest, (push nodes (boundaryFrame m f) (stack nodes (fs.map (boundaryFrame m)))).map
    statementSpeaker = g :: rest ∧ _
  rcases role with plain | ⟨w, member⟩
  · have same : (boundaryFrame m f).readAct = (boundaryFrame m f).act := by
      rw [boundaryFrame_readAct]
      change PointReading.act f.point f.act = f.act
      change f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = _
      simp [SourcePt.callAct?, SourcePt.inside, plain]
    rw [own_push _ _ _ same, List.map_cons]
    refine ⟨_, _, rfl, rfl, ?_, rfl⟩
    change f.act = (f.point.inside.map (·.base)).getD f.act
    simp [SourcePt.inside, plain]
  · obtain ⟨ne, ds, cs, g, rest, below, base⟩ := pair w member
    have read : (boundaryFrame m f).readAct = w.base := by
      rw [boundaryFrame_readAct]
      change f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act) = _
      simp [SourcePt.callAct?, SourcePt.inside, member]
    have empty : (boundaryFrame m f).dests = [] := by
      change f.dests.map (Place.renamed (viewNames m.running)) = []
      rw [ds] <;> rfl
    have diff : (boundaryFrame m f).act ≠ (boundaryFrame m f).readAct := by
      rw [read]
      exact ne
    rw [below, member_push _ _ _ _ diff (read.trans base.symm) empty cs, List.map_cons]
    refine ⟨_, _, rfl, ?_, ?_, rfl⟩
    · have inside : (boundaryFrame m f).point.inside = some w.atSite := by
        simp [boundaryFrame, Machine.statementFrame, SourcePt.atSite, SourcePt.inside, member]
      change nodes.memberEnd (boundaryFrame m f).point = none at active
      simp [statementSpeaker, represent, active, inside] <;> rfl
    · change (boundaryFrame m f).readAct = (f.point.inside.map (·.base)).getD f.act
      simp [read, SourcePt.inside, member]

#print axioms boundaryTop

theorem boundaryChildren {Ty : Type} (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt)
    (i : StrandId) (fs : List (Frame SourcePt)) :
    ((boundaryStack nodes m fs).any fun g => g.children.contains i) =
      fs.any fun f => f.children.contains i := by
  unfold boundaryStack
  rw [List.any_map]
  change ((stack nodes (fs.map (boundaryFrame m))).any fun g => g.children.contains i) = _
  rw [InOrder.stack_children, List.any_map] <;> rfl

theorem stackedReads {Ty : Type} (nodes : NodeMap SourcePt Ty) (m : Machine SourcePt)
    (steps : StrandId → Nat → Nat) :
    let frames := boundaryStack nodes m
    SequentialArrivals.Reads (strand InOrder.Point.own frames steps) m
      (machine InOrder.Point.own frames steps m.asSource) :=
  boundaryReads InOrder.Point.own (boundaryStack nodes m) steps
    (boundaryChildren nodes m) rfl rfl rfl rfl rfl

#print axioms stackedReads
#print axioms boundaryChildren
#print axioms boundaryReads
#print axioms boundaryDistinct


variable {D Ty : Type} {R : Realized (Started SiteCode) SourcePt Ty}
  {S : SeqRun D (InOrder.Point SourcePt) Ty} [Code D (InOrder.Point SourcePt)]
  {m : Machine SourcePt} {b q : Machine (InOrder.Point SourcePt)}
  {k : InOrder.Kept} {steps : StrandId → Nat → Nat}

private theorem stackCalm (R : Realized (Started SiteCode) SourcePt Ty)
    (m : Machine SourcePt) (fs : List (Frame SourcePt))
    {g : Frame (InOrder.Point SourcePt)} {rest : List (Frame (InOrder.Point SourcePt))}
    (top : boundaryStack R.nodeOf m fs = g :: rest) : moving R g.point = false := by
  cases fs with
  | nil => cases top
  | cons f fs =>
    change (push R.nodeOf (boundaryFrame m f) (stack R.nodeOf (fs.map (boundaryFrame m)))).map
      statementSpeaker = g :: rest at top
    cases tail : stack R.nodeOf (fs.map (boundaryFrame m)) with
    | nil => rw [tail] at top; cases top; rfl
    | cons y ys =>
      rw [tail, push] at top
      split at top
      · cases top
        unfold represent
        split
        · rfl
        · simp only [statementSpeaker]
          split <;> rfl
      · cases top
        rfl

/-- All strands at the boundary have left the inserted points, even if
the execution did not choose them. -/
theorem boundaryCalm (atQ : S.At q) (moves : S.moving = moving R)
    (stacks : b.strands = m.strands.map (strand InOrder.Point.own (boundaryStack R.nodeOf m) steps))
    (carry : k.Carries b q) : S.Calm q := by
  intro st mem g rest top
  have found : q.strand? st.id = some st := OwnStep.find?_of_nodup atQ.strandIds_nodup mem
  have same : SameStrand (b.strand? st.id) (some st) := by
    rw [← found]
    exact carry.strands st.id
  obtain ⟨x, hit, eq⟩ := Option.map_eq_some_iff.mp
    (show (b.strand? st.id).map Strand.unrecorded = some st.unrecorded from same)
  have frames : x.frames = g :: rest := (congrArg Strand.frames eq).trans top
  have listed : x ∈ b.strands := List.mem_of_find?_eq_some hit
  rw [stacks] at listed
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp listed
  rw [moves]
  exact stackCalm R m u.frames frames

theorem boundaryRunning {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: fs) (atQ : S.At q)
    (moves : S.moving = moving R) (idles : S.idle = idle R)
    (stacks : b.strands = m.strands.map (strand InOrder.Point.own (boundaryStack R.nodeOf m) steps))
    (ended : b.ended = m.ended) (carry : k.Carries b q)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w))
    (active : R.nodeOf.memberEnd (m.statementFrame f).point = none)
    (pair : ∀ w, f.point.caller = some (.member w) →
      f.act ≠ w.base ∧ f.dests = [] ∧ f.children = [] ∧
      ∃ g rest, stack R.nodeOf (fs.map (boundaryFrame m)) = g :: rest ∧ g.act = w.base) :
    ∃ z g, S.Running q s z g ∧ g.point = .own (m.statementFrame f).point ∧
      g.act = (m.statementFrame f).act ∧ g.origin = f.origin := by
  obtain ⟨_, live, found, pending, modeRun, _⟩ := run
  obtain ⟨g, rest, top, point, act, origin⟩ := boundaryTop R.nodeOf m f fs role active pair
  let read := strand InOrder.Point.own (boundaryStack R.nodeOf m) steps
  have hit : b.strand? s = some (read st) := by
    unfold Machine.strand?
    rw [stacks, List.find?_map]
    exact congrArg (Option.map read) found
  have same : SameStrand (q.strand? s) (some (read st)) := by
    rw [← hit]
    exact (carry.strands s).symm
  obtain ⟨z, lookup, eq⟩ := Option.map_eq_some_iff.mp
    (show (q.strand? s).map Strand.unrecorded = some (read st).unrecorded from same)
  refine ⟨z, g, ?_, point, act, origin⟩
  refine ⟨⟨atQ, ?_, boundaryCalm atQ moves stacks carry⟩, carry.ended.symm.trans (ended.trans live),
    lookup, ?_, ?_, rest, ?_⟩
  · rw [point, idles] <;> rfl
  · exact (congrArg Strand.pending eq).trans pending
  · exact (congrArg Strand.mode eq).trans (congrArg (mode InOrder.Point.own) modeRun)
  · exact (congrArg Strand.frames eq).trans ((congrArg (boundaryStack R.nodeOf m) frames).trans top)

#print axioms boundaryCalm
#print axioms boundaryRunning

/-- Specialize the boundary lookup to generated bodies. The same projected
frame supplies both the node index and the row used by savedHeaderTurn. -/
theorem boundaryHeader {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} {fn : SourceFn} {pi : PosInfo}
    {U : SeqRun (InOrder.Program (Started SiteCode)) (InOrder.Point SourcePt) Ty}
    (r : ReadBodies.ReadBodies Ty) (generated : R.nodeOf.node = R.code.code.nodeOf r)
    (ends : R.nodeOf.memberEnd = R.code.code.memberEndNode r)
    (mapEq : U.nodeOf = InOrder.nodes R.nodeOf) (codeEq : U.code.code = R.code)
    (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: fs) (atQ : U.At q)
    (moves : U.moving = moving R) (idles : U.idle = idle R)
    (stacks : b.strands = m.strands.map (strand InOrder.Point.own (boundaryStack R.nodeOf m) steps))
    (ended : b.ended = m.ended) (carry : k.Carries b q)
    (role : f.point.caller = none ∨
      ∃ w, f.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (body : R.code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : R.code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (pair : ∀ w, f.point.caller = some (.member w) →
      f.act ≠ w.base ∧ f.dests = [] ∧ f.children = [] ∧
      ∃ g rest, stack R.nodeOf (fs.map (boundaryFrame m)) = g :: rest ∧ g.act = w.base) :
    ∃ z g next leave, U.Running q s z g ∧ U.nodeOf g.point = R.nodeOf f.point ∧
      g.act = (m.statementFrame f).act ∧ g.origin = f.origin ∧
      Code.rowAt U.code g.point g.act = InOrder.row (InOrder.control (m.statementFrame f).point none)
        (headerReads (Place.binding g.act (loopBinder pi.stmt f.point.pos))
          (Place.binding g.act (hiddenName "upper" f.point.pos)) (fun _ => g.act)
          (usedRefs fn [f.point.pos]) next leave) := by
  obtain ⟨active, node⟩ := headerFrameNode r m role phase
  rw [← ends] at active
  have simple : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) := by
    rcases role with plain | ⟨w, mem, _⟩
    · exact .inl plain
    · exact .inr ⟨w, mem⟩
  obtain ⟨z, g, running, point, act, origin⟩ :=
    boundaryRunning run frames atQ moves idles stacks ended carry simple active pair
  obtain ⟨_, _, _, next, leave, row⟩ := statementHeader (m := m) role body phase loop info
  refine ⟨z, g, next, leave, running, ?_, act, origin, ?_⟩
  · rw [point, mapEq]
    change R.nodeOf.node (m.statementFrame f).point = R.nodeOf.node f.point
    rw [generated]
    exact node
  · rw [point, act]
    change InOrder.row (InOrder.control (m.statementFrame f).point none)
      (U.code.code.code.rowAt (m.statementFrame f).point (m.statementFrame f).act) = _
    rw [codeEq, row]

#print axioms boundaryHeader

end Boundary

section Projection

open Strands

variable {S : SeqRun C P T} {qs : Nat → Machine P} {sources : Nat → StepSource} {limit cut : Nat}

/-- The row obligations at one index, including all other ready strands.
The shared object facts are derived by the count induction. -/
structure ProjectedTurn (S : SeqRun C P T) (q : Machine P) : Prop where
  real : S.RealizesAt q
  answers : S.AnswersAt q
  keeps : S.RowsKeepHandlesAt q
  quiet : S.HostValuesHoldNoHandleAt q
  exits : S.ExitsWalkTheirTypeAt q
  starts : S.StartsWalkTheirTypeAt q
  types : S.RowsKeepHandleTypesAt q

private theorem traceReached (start : S.At (qs 0)) (edges : S.Goes = CapturePrefix.traceEdges qs sources limit)
    (upto : cut ≤ limit) (checks : S.Static)
    (constants : constantsHeld S.tc S.prog (Machine.start S.code).store = true)
    (waiting : ∃ waits, WaitsFormed waits S.prog) (plain : literalsWithoutHandles S.prog = true)
    (turns : ∀ i ≤ cut, ProjectedTurn S (qs i))
    (captures : ∀ i < cut, S.Carries (qs i) (sources i) (qs (i + 1))) : S.Reached (qs cut) := by
  have reach : S.At (qs cut) :=
    ⟨start.1, start.2.trans (CapturePrefix.tracePath edges (Nat.zero_le _) upto)⟩
  have rows : ∀ u, S.UpTo (qs cut) u → ProjectedTurn S u := by
    intro u here
    obtain ⟨i, le, rfl⟩ := (CapturePrefix.traceUpTo start edges upto).mp here
    exact turns i le
  have crossed : ∀ u t v, S.Crossed (qs cut) u t v → S.Carries u t v := by
    intro u t v edge
    obtain ⟨i, lt, rfl, rfl, rfl⟩ := (CapturePrefix.traceCrossed start edges upto).mp edge
    exact captures i lt
  exact CountedRuns.reachedOn reach (checks.realizes (fun u h => (rows u h).real) crossed)
    (fun u h => (rows u h).answers) constants (fun u h => (rows u h).keeps)
    (fun u h => (rows u h).quiet) (fun u h => (rows u h).exits) (fun u h => (rows u h).starts)
    waiting (fun u h => (rows u h).types) plain

/-- Before judging the row at the cut, count handles using only rows at
smaller indices and captures on edges already crossed. -/
theorem countedAtCut (start : S.At (qs 0)) (edges : S.Goes = CapturePrefix.traceEdges qs sources limit)
    (upto : cut ≤ limit) (checks : S.Static)
    (constants : constantsHeld S.tc S.prog (Machine.start S.code).store = true)
    (waiting : ∃ waits, WaitsFormed waits S.prog) (plain : literalsWithoutHandles S.prog = true)
    (turns : ∀ i < cut, ProjectedTurn S (qs i))
    (captures : ∀ i < cut, S.Carries (qs i) (sources i) (qs (i + 1)))
    (live : (qs cut).ended = none) : HandlesCountedIn (qs cut) := by
  have reach : S.At (qs cut) :=
    ⟨start.1, start.2.trans (CapturePrefix.tracePath edges (Nat.zero_le _) upto)⟩
  have rows : ∀ u, S.StrictlyBefore (qs cut) u → ProjectedTurn S u := by
    intro u before
    obtain ⟨i, lt, rfl⟩ := (CapturePrefix.traceBefore start edges upto).mp before
    exact turns i lt
  have arrived : S.Arrived (qs cut) := by
    apply SeqRun.Arrived.of_past checks reach constants (fun u h => (rows u h).real)
    intro u t v edge
    obtain ⟨i, lt, rfl, rfl, rfl⟩ := (CapturePrefix.traceCrossed start edges upto).mp edge
    exact captures i lt
  have past : CountSteps.EvidenceBefore S (qs cut) := by
    intro u v t atU step rest
    obtain ⟨i, lt, rfl⟩ := (CapturePrefix.traceBefore start edges upto (u := u)).mp ⟨atU, v, t, step, rest⟩
    have here := traceReached start edges (Nat.le_trans (Nat.le_of_lt lt) upto) checks constants waiting plain
      (fun j le => turns j (Nat.lt_of_le_of_lt le lt)) (fun j h => captures j (Nat.lt_trans h lt))
    have row := turns i lt
    exact ⟨here, allAgree_of_agreeing returnAgrees S _ here, row.keeps, row.exits, row.quiet, row.starts⟩
  obtain ⟨_, trail⟩ := HandleTypes.Trail.of_reaches reach
  exact (CountSteps.trailed plain trail arrived past
    (fun u v t atU step rest => (rows u ⟨atU, v, t, step, rest⟩).types) live).counted

/-- Transfer the count at the cut through the comparison store, including
retained references and changes in strand order. -/
theorem physicalCountAtCut {m : Machine SourcePt} {b : Machine P} {k : InOrder.Kept}
    {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {turn : Nat}
    (run : RunTo code env ms turn) (here : ms turn = m)
    (point : SourcePt → P) (frames : List (Frame SourcePt) → List (Frame P))
    (steps : StrandId → Nat → Nat)
    (children : ∀ i fs, ((frames fs).any fun g => g.children.contains i) =
      fs.any fun f => f.children.contains i)
    (start : S.At (qs 0)) (edges : S.Goes = CapturePrefix.traceEdges qs sources limit)
    (upto : cut ≤ limit) (checks : S.Static)
    (constants : constantsHeld S.tc S.prog (Machine.start S.code).store = true)
    (waiting : ∃ waits, WaitsFormed waits S.prog) (plain : literalsWithoutHandles S.prog = true)
    (turns : ∀ i < cut, ProjectedTurn S (qs i))
    (captures : ∀ i < cut, S.Carries (qs i) (sources i) (qs (i + 1)))
    (objects : b.objects = m.objects) (ended : b.ended = m.ended) (host : b.endedByHost = m.endedByHost)
    (stacks : b.strands = m.strands.map (InOrder.strand point frames steps))
    (kept : k.Stands b.store)
    (carry : k.Carries b (qs cut)) (view : b.store = m.asSource.store)
    (live : m.ended = none) : HandlesCountedIn m := by
  have path : Reaches code env (Machine.start code) m := by
    rw [← here]
    exact ReadyArrivalsProof.execution_reaches (PrefixInduction.actual run) _ _
      (ReadyArrivalsProof.fromStart_last _ _)
  have safe := Reachability.reached path
  have original : m.Distinct := ⟨safe.1.1, safe.1.2, safe.objectKeys, safe.ids⟩
  have atCut : S.At (qs cut) :=
    ⟨start.1, start.2.trans (CapturePrefix.tracePath edges (Nat.zero_le _) upto)⟩
  have unique : (qs cut).Distinct :=
    ⟨atCut.safe.1.1, atCut.activationIds_nodup, atCut.safe.objectKeys, atCut.strandIds_nodup⟩
  have same := boundaryReads point frames steps children view objects ended host stacks
  have once := boundaryDistinct same view original
  have active := same.ended.trans live
  have running : (qs cut).ended = none := carry.ended.symm.trans active
  exact same.counted (kept.counted carry once unique active
    (countedAtCut start edges upto checks constants waiting plain turns captures running))

#print axioms physicalCountAtCut
#print axioms countedAtCut

end Projection

/-- Recover the node and its original tape at an earlier header edge.
The physical header has reached its destination. The subsequent
launch need not have executed. -/
theorem savedHeaderTurn {S : SeqRun C P T} {K : Type} {x : SourceTypes T} {started : Started SiteCode}
    {env : Env} {s : StrandId}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K}
    {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    {f : Frame SourcePt} {st : Strand SourcePt} {m : Machine SourcePt} {b : Machine P}
    {k : InOrder.Kept} {control : Control SourcePt → Control P}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    {names : List String} (physical : Valuation)
    {q : Machine P} {z : Strand P} {g : Frame P} {out : Store}
    {after : List RowEvent} {dest : SourcePt}
    (running : S.Running q s z g)
    (actual : execRow st.reach (Code.rowAt started f.point f.act) m.store [] =
      .ok out after (.goto dest))
    (typed : SourceTyped x started.code S.tc S.pr S.prog nodes fns site)
    (same : S.nodeOf g.point = nodes f.point)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ started.code.hasMember w = true)
    (body : started.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : started.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (projected : Code.rowAt S.code g.point g.act = InOrder.row control
      (headerReads (Place.binding g.act (loopBinder pi.stmt f.point.pos))
        (Place.binding g.act (hiddenName "upper" f.point.pos)) (fun _ => g.act) names next leave))
    (part : names ⊆ usedRefs fn [f.point.pos])
    (expand : ∀ (kw : KeyWidths) (c : Ctx T) (runs : String → Option Bool)
      (a : AState T) (node : Node T), ∃ widths,
        expandBlocks (nodeTape sourceWidths c runs a node) widths = some (nodeTape kw c runs a node))
    (named : programPlacesNamed S.tc S.pr S.prog = true)
    (formed : referencesFormed S.prog x.runs (Code.entryStart (P := P) S.code).args = true)
    {ms : Nat → Machine SourcePt} {turn : Nat} (here : m = ms turn)
    {qs : Nat → Machine P} {limit cut : Nat}
    {sources : Nat → StepSource}
    (first : qs 0 = Machine.start S.code) (atCut : q = qs cut) (upto : cut ≤ limit)
    (edges : S.Goes = CapturePrefix.traceEdges qs sources limit)
    (checks : S.Static)
    (constants : constantsHeld S.tc S.prog (Machine.start S.code).store = true)
    (waiting : ∃ waits, WaitsFormed waits S.prog) (plain : literalsWithoutHandles S.prog = true)
    (turns : ∀ i ≤ cut, ProjectedTurn S (qs i))
    (captures : ∀ i < cut, S.Carries (qs i) (sources i) (qs (i + 1)))
    (history : ∀ i < limit, i < cut → HeaderStore ms turn (qs i).store)
    (physicalBounds : ∀ i ≤ turn, ∀ loc h, (ms i).store.get? loc = some h → h.counted)
    (retained : RetainedAt ms turn k)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    {ty : SourceTyping}
    (accepts : sourceRejections started.code.base.params started.code.base.source ty = [])
    (sitesFormed : SitesFormed started.code)
    (texts : ReaderTexts started.code.base.params started.code.base.source)
    (once : ty.SettlesAsRows started.code.base.params started.code.base.source)
    (run : OrderedFrame started env m s st f)
    (act : (m.statementFrame f).act = g.act) :
    ∃ n j c a node, nodes f.point = some (n, j) ∧
      nodeAt? S.tc S.prog S.pr n j = some (c, a, node) ∧
      RowAnswers S.tc st.reach (started.code.rowAt f.point f.act)
      (nodeTape (keyWidths physical).key c (x.runs n) a node) m.store := by
  have start : S.At (qs 0) := by
    rw [first]
    exact running.1.1.start
  have reached : S.Reached q := by
    rw [atCut]
    exact traceReached start edges upto checks constants waiting plain turns captures
  have prior : ∀ u, S.StrictlyBefore q u → ∀ loc h, u.store.get? loc = some h → h.counted := by
    intro u earlier
    rw [atCut] at earlier
    obtain ⟨i, lt, rfl⟩ := (CapturePrefix.traceBefore start edges upto).mp earlier
    exact (history i (Nat.lt_of_lt_of_le lt upto) lt).counts physicalBounds
  have physicalCounts : ∀ loc h, m.store.get? loc = some h → h.counted := by
    rw [here]
    exact physicalBounds turn (Nat.le_refl _)
  have kept := retained.counts physicalBounds
  have mapped := (headerPlacesAtTop accepts sitesFormed texts once run).2
  rw [act] at mapped
  obtain ⟨_, _, physicalRow⟩ := headerLocations f.act (noHeaderLaunch role phase) role body phase loop info
  change execRow st.reach (started.code.rowAt f.point f.act) m.store [] = _ at actual
  rw [physicalRow] at actual
  have found := running.2.2.1
  obtain ⟨_, stack⟩ := running.2.2.2.2.2
  have red : z.redirect = [] :=
    ((reached_strands reached.1 reached.2.2.1).2.2 z (List.mem_of_find?_eq_some found)).redirect
  have straight : z.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact red
  have live : g.act ∈ q.store.acts :=
    reached.2.2.1.frameLive (f := g) found (by rw [stack]; exact List.mem_cons_self)
  obtain ⟨es, target, done⟩ := projectHeaderReads (done := next) (exit := leave)
    view carry mapped straight live part actual
  have ran : execRow z.reach (Code.rowAt S.code g.point g.act) q.store [] =
      .ok q.store es (control (.goto target)) := by
    rw [projected, InOrder.exec, done]
    rfl
  have edge := ran
  rw [projected] at edge
  have reads := headerEdgeReads edge
  have pair : ∃ rest : Held → Held → Row P, Code.rowAt S.code g.point g.act =
      .read (Place.binding g.act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding g.act (hiddenName "upper" f.point.pos)) (rest v) := by
    rw [projected]
    simp only [headerReads, InOrder.row]
    exact ⟨_, rfl⟩
  obtain ⟨rest, shape⟩ := pair
  have attempts : RowPart.FrameAttempts S q z g := by
    intro n j c a node point found
    apply attempts_of_realized S reached running point found ran
    intro index access sa atAccess _ claim
    exact absurd claim (by rw [(reads access (List.mem_of_getElem? atAccess)).2]; decide)
  obtain ⟨n, j, fnBody, node, input, point, lookup, atNode, state⟩ := RowPart.node_of reached running
  let d := RowPart.ofFramePrefix reached attempts running point lookup atNode state .entry
  have physicalPoint := same.symm.trans point
  have stable : HeaderStores d := headerStoresOnEdge d ran (fun a mem => (reads a mem).1)
  exact ⟨n, j, d.context, input, node, physicalPoint, d.nodeAtRow,
    headerTurn d physical typed physicalPoint role body phase loop info shape stable
      (fun kw => expand kw _ _ _ _) named formed prior physicalCounts kept view carry
      accepts sitesFormed texts once run act⟩

#print axioms savedHeaderTurn

/-- Answer at the node supplied by the physical turn. The stack lookup,
row shape and node lookup on the projected side all use the same cut. -/
theorem savedHeaderAtCut {K : Type} {x : SourceTypes T}
    {R : Realized (Started SiteCode) SourcePt T}
    {S : SeqRun (InOrder.Program (Started SiteCode)) (InOrder.Point SourcePt) T}
    {ms : Nat → Machine SourcePt} {turn : Nat}
    {f : Frame SourcePt} {fs : List (Frame SourcePt)} {st : Strand SourcePt}
    {out : Store} {after : List RowEvent} {dest : SourcePt}
    (prefixRun : RunTo R.code R.env ms turn) (ordered : NoneTaken (ms turn))
    (actual : Launch.Running R.code R.env (ms turn) st f fs out after (.goto dest))
    {n j : Nat} {c : Ctx T} {a : AState T} {node : Node T}
    (point : R.nodeOf f.point = some (n,j))
    (lookup : nodeAt? S.tc S.prog S.pr n j = some (c,a,node))
    {fns : Prog T K} {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    (typed : SourceTyped x R.code.code S.tc S.pr S.prog R.nodeOf.node fns site)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ R.code.code.hasMember w = true)
    (body : R.code.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : R.code.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (r : ReadBodies.ReadBodies T) (generated : R.nodeOf.node = R.code.code.nodeOf r)
    (ends : R.nodeOf.memberEnd = R.code.code.memberEndNode r)
    (mapEq : S.nodeOf = InOrder.nodes R.nodeOf) (codeEq : S.code.code = R.code)
    (moves : S.moving = InOrder.moving R) (idles : S.idle = InOrder.idle R)
    (expand : ∀ (kw : KeyWidths) (ctx : Ctx T) (runs : String → Option Bool)
      (state : AState T) (nd : Node T), ∃ widths,
        expandBlocks (nodeTape sourceWidths ctx runs state nd) widths = some (nodeTape kw ctx runs state nd))
    (named : programPlacesNamed S.tc S.pr S.prog = true)
    (formed : referencesFormed S.prog x.runs (Code.entryStart (P := InOrder.Point SourcePt) S.code).args = true)
    {qs : Nat → Machine (InOrder.Point SourcePt)} {limit cut : Nat} {sources : Nat → StepSource}
    (first : qs 0 = Machine.start S.code) (upto : cut ≤ limit)
    (edges : S.Goes = CapturePrefix.traceEdges qs sources limit) (sound : S.Sound)
    (checks : S.Static) (constants : constantsHeld S.tc S.prog (Machine.start S.code).store = true)
    (waiting : ∃ waits, WaitsFormed waits S.prog) (plain : literalsWithoutHandles S.prog = true)
    (turns : ∀ i ≤ cut, ProjectedTurn S (qs i))
    (captures : ∀ i < cut, S.Carries (qs i) (sources i) (qs (i + 1)))
    (history : ∀ i < limit, i < cut → HeaderStore ms turn (qs i).store)
    (localRows : RowsStayLocalIn R.code R.env (ms turn))
    (initial : DescribeProof.StoreCounts (Machine.start R.code).store)
    (sourcesAt : OrdinaryRanges R.code R.env ms turn)
    {k : InOrder.Kept} {b : Machine (InOrder.Point SourcePt)} {steps : StrandId → Nat → Nat}
    (retained : RetainedAt ms turn k)
    (view : b.store = (ms turn).asSource.store) (carry : k.Carries b (qs cut))
    (ended : b.ended = (ms turn).ended)
    (stacks : b.strands = (ms turn).strands.map
      (InOrder.strand InOrder.Point.own (boundaryStack R.nodeOf (ms turn)) steps))
    (pair : ∀ w, f.point.caller = some (.member w) →
      f.act ≠ w.base ∧ f.dests = [] ∧ f.children = [] ∧
      ∃ g rest, InOrder.stack R.nodeOf (fs.map (boundaryFrame (ms turn))) = g :: rest ∧ g.act = w.base)
    {ty : SourceTyping} (accepts : sourceRejections R.code.code.base.params R.code.code.base.source ty = [])
    (sitesFormed : SitesFormed R.code.code)
    (texts : ReaderTexts R.code.code.base.params R.code.code.base.source)
    (once : ty.SettlesAsRows R.code.code.base.params R.code.code.base.source) :
    RowAnswers S.tc st.reach (Code.rowAt R.code f.point f.act)
      (nodeTape (keyWidths (R.val (ms turn) f)).key c (x.runs n) a node) (ms turn).store := by
  have physicalBounds := physicalRangeBoundsOfInputs prefixRun localRows initial (ty := ty)
    ⟨accepts, sitesFormed, texts, once⟩ sourcesAt
  have run : OrderedFrame R.code R.env (ms turn) st.id st f :=
    ⟨⟨ReadyArrivalsProof.execution_reaches (PrefixInduction.actual prefixRun) _ _
      (ReadyArrivalsProof.fromStart_last _ _), actual.live, actual.lookup, actual.empty,
      actual.mode, fs, actual.frames⟩, ordered⟩
  have atQ : S.At (qs cut) := by
    refine ⟨sound, ?_⟩
    rw [← first]
    exact CapturePrefix.tracePath edges (Nat.zero_le _) upto
  obtain ⟨z, g, next, leave, running, same, act, _, row⟩ :=
    boundaryHeader r generated ends mapEq codeEq run.1 actual.frames atQ moves idles
      stacks ended carry role body phase loop info pair
  obtain ⟨n', j', c', a', node', index, found, answers⟩ :=
    savedHeaderTurn (R.val (ms turn) f) running actual.row typed same role body phase loop info
      row (List.Subset.refl _) expand named formed (ms := ms) (turn := turn) rfl first rfl upto edges
      checks constants waiting plain turns captures history physicalBounds retained view carry
      accepts sitesFormed texts once run act.symm
  rw [point] at index
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj index)
  rw [lookup] at found
  obtain ⟨rfl, eq⟩ := Prod.mk.inj (Option.some.inj found)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact answers

#print axioms savedHeaderAtCut

end Kernel.MemberEntry

namespace Kernel.SafetyAssembly.Input

/-- Supply the initial store bound for savedHeaderAtCut from the same
reading that supplies the entry node and the actual arguments. -/
theorem Initial.processBounds {R : Reader} {i : Input R} {d : Reading R}
    (init : i.Initial d) {b : Body R.BodyTy} {inputs : R.BodyTy}
    (first : (R.bodies i.src)[0]? = some b)
    (shape : b.params = [] ∨ ∃ x, b.params = [(x, inputs, BindMode.own)]) :
    DescribeProof.StoreCounts (Machine.start i.code).store ∧
      ∀ arg ∈ i.start.args, arg.2.counted := by
  letI := R.bodyTypes i.src
  have counts := MemberEntry.processCounts (init.received.realized init.program init.stack) first shape
  exact ⟨counts, MemberEntry.entryArgumentCounts counts⟩

#print axioms Initial.processBounds

end Kernel.SafetyAssembly.Input
