module

public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.OwnProofs.Strands
public import Whitefoot.SafetyProof.HeaderFrames

/-! # The two reads at the projected counted header -/

@[expose] public section

namespace Kernel.MemberEntry

variable {C P T : Type} [Code C P] [DecidableEq T]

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

theorem projectedHeaderRow (d : RowPart C P T) {runs : String → Option Bool}
    {i top : String} {p : Place} {next : Held → Row P}
    (shape : Code.rowAt d.R.code d.f.point d.f.act = .read p next)
    (events : d.node.evs = [.read (wholeOf i), .branch (wholeOf top)])
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (held : ReferenceKinds.HeldSo d.b runs d.m.store d.f.act)
    (counts : ∀ loc h, d.m.store.get? loc = some h → h.counted)
    (word : ∀ h, fitsTy d.R.tc d.R.tc.word h = true ↔ h.isInt 64 false = true) :
    RowAnswers d.R.tc d.st.reach (Code.rowAt d.R.code d.f.point d.f.act)
      (nodeTape (keyWidths (d.R.val d.m d.f)).key d.context runs d.input d.node) d.m.store := by
  have refs : ReadsTyped.RowKinded d runs := by
    intro pre post e row u acc split cut atEvent
    rw [beforeHeaderEvent d shape events split cut atEvent]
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
    {i top : String} {p : Place} {next : Held → Row P}
    (shape : Code.rowAt d.R.code d.f.point d.f.act = .read p next)
    (events : d.node.evs = [.read (wholeOf i), .branch (wholeOf top)])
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
  have answers := projectedHeaderRow d shape events named held current word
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
    (events : d.node.evs = [.read (wholeOf (loopBinder pi.stmt f.point.pos)),
      .branch (wholeOf (hiddenName "upper" f.point.pos))])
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
  have words := (headerKinds checked header).1
  obtain ⟨straight, live, _, _, answers⟩ :=
    headerBoundary (x := x) d shape events named formed prior physicalCounts kept view carry typed.sound.word
  obtain ⟨_, _, row⟩ := headerLocations f.act absent role body phase loop info
  have widths := endpointTape (c := d.context) events (x.runs d.fn) d.input
  rw [shape, widths _ sourceWidths, words] at answers
  rw [row, widths _ sourceWidths, words]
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
    headerBoundary (x := x) d shape events named formed prior physicalCounts kept view carry word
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

/-- The projected edge starts with the two reads. Only these indices
can occur in the node, so the continuation need not be inspected for
claims in order to apply attempts_of_realized. -/
private theorem headerAttemptsOnEdge {S : SeqRun C P T}
    {q : Machine P} {s : StrandId} {z : Strand P} {g : Frame P}
    {out : Store} {es : List RowEvent} {ctl : Control P}
    {p u : Place} {rest : Held → Held → Row P} {i top : String}
    (reached : S.Reached q) (running : S.Running q s z g)
    (ran : execRow z.reach (Code.rowAt S.code g.point g.act) q.store [] = .ok out es ctl)
    (shape : Code.rowAt S.code g.point g.act = .read p fun v => .read u (rest v))
    (events : ∀ n j c a node, S.nodeOf g.point = some (n, j) →
      nodeAt? S.tc S.prog S.pr n j = some (c, a, node) →
      node.evs = [.read (wholeOf i), .branch (wholeOf top)]) :
    RowPart.FrameAttempts S q z g := by
  intro n j c a node point found
  apply attempts_of_realized S reached running point found ran
  intro index access sa atAccess atNode claim
  obtain ⟨limit, _⟩ := List.getElem?_eq_some_iff.mp atNode
  rw [headerAccessCount c a (S.val q g) (events n j c a node point found)] at limit
  rw [shape, execRow] at ran
  split at ran
  · rw [execRow] at ran
    split at ran
    · obtain ⟨tail, rfl⟩ := own_execRow_extends _ _ _ _ _ _ _ ran
      have two : index = 0 ∨ index = 1 := by omega
      rcases two with rfl | rfl <;>
        simp [RowEvent.accesses] at atAccess <;> subst access <;> cases claim
    · cases ran
  · cases ran

/-- Recover the node and its original tape at an earlier header edge.
Only the projected header has taken a step. The subsequent launch may
still be pending on the physical strand. -/
theorem savedHeaderTurn {S : SeqRun C P T} {K : Type} {x : SourceTypes T} {started : Started SiteCode}
    {env : Env} {s : StrandId}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K}
    {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    {f : Frame SourcePt} {st : Strand SourcePt} {m : Machine SourcePt} {b : Machine P}
    {k : InOrder.Kept} {rest : Held → Held → Row P} (physical : Valuation)
    {q : Machine P} {z : Strand P} {g : Frame P} {out : Store}
    {es : List RowEvent} {ctl : Control P}
    (reached : S.Reached q) (running : S.Running q s z g)
    (ran : execRow z.reach (Code.rowAt S.code g.point g.act) q.store [] = .ok out es ctl)
    (typed : SourceTyped x started.code S.tc S.pr S.prog nodes fns site)
    (same : S.nodeOf g.point = nodes f.point)
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ started.code.hasMember w = true)
    (body : started.code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : started.code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (shape : Code.rowAt S.code g.point g.act =
      .read (Place.binding g.act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding g.act (hiddenName "upper" f.point.pos)) (rest v))
    (events : ∀ n j c a node, nodes f.point = some (n, j) →
      nodeAt? S.tc S.prog S.pr n j = some (c, a, node) →
      node.evs = [.read (wholeOf (loopBinder pi.stmt f.point.pos)),
      .branch (wholeOf (hiddenName "upper" f.point.pos))])
    (named : programPlacesNamed S.tc S.pr S.prog = true)
    (formed : referencesFormed S.prog x.runs (Code.entryStart (P := P) S.code).args = true)
    (prior : ∀ u, S.StrictlyBefore q u → ∀ loc h, u.store.get? loc = some h → h.counted)
    (physicalCounts : ∀ loc h, m.store.get? loc = some h → h.counted)
    (kept : ∀ entry ∈ k.roots, entry.2.counted)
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
  have attempts := headerAttemptsOnEdge (i := loopBinder pi.stmt f.point.pos)
    (top := hiddenName "upper" f.point.pos) reached running ran shape
    (fun n j c a node pt => events n j c a node (same.symm.trans pt))
  obtain ⟨n, j, fnBody, node, input, point, lookup, atNode, state⟩ := RowPart.node_of reached running
  let d := RowPart.ofFramePrefix reached attempts running point lookup atNode state .entry
  have physicalPoint := same.symm.trans point
  have pair := events n j d.context input node physicalPoint d.nodeAtRow
  exact ⟨n, j, d.context, input, node, physicalPoint, d.nodeAtRow,
    headerTurn d physical typed physicalPoint role body phase loop info shape pair named formed
      prior physicalCounts kept view carry accepts sitesFormed texts once run act⟩

#print axioms savedHeaderTurn

end Kernel.MemberEntry
