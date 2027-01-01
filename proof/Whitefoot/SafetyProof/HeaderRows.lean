module

public import Whitefoot.OwnProofs.ReadsTyped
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
  have before := cut.storeBefore (point := d.f.point)
  rw [shape, atEvent] at before
  rw [events] at split
  cases pre with
  | nil => exact (Option.some.inj (show some d.m.store = some u from before)).symm
  | cons head tail =>
    obtain ⟨rfl, rest⟩ := List.cons.inj split
    cases tail with
    | nil =>
      change Row.storeBefore d.st.reach d.f.point (.read p next) d.m.store 1 = some u at before
      rw [Row.storeBefore, ite_eq_right (by decide)] at before
      simp only [Row.beforeAccess, execRow] at before
      split at before <;> simp_all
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


/-- The original two-word tape for the earlier turn of a counted
launch. There is no hypothesis about preparation names, a successful
launch, or the bounds that the consumer will infer from the answers. -/
theorem headerTurn (d : RowPart C P T) {K : Type} {x : SourceTypes T} {code : SiteCode}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K}
    {site : SourcePt → Option (String × Nat)} {fn : SourceFn} {pi : PosInfo}
    {f : Frame SourcePt} {st : Strand SourcePt} {m : Machine SourcePt} {b : Machine P}
    {k : InOrder.Kept} {rest : Held → Held → Row P} {widths : List Nat}
    (typed : SourceTyped x code d.R.tc d.R.pr d.R.prog nodes fns site)
    (point : nodes f.point = some (d.fn,d.j))
    (role : f.point.caller = none ∨ ∃ w, f.point.caller = some (.member w) ∧ code.hasMember w = true)
    (absent : code.siteAt f.point = none)
    (body : code.base.source.fn? f.point.fn = some fn) (phase : f.point.phase = 2)
    (loop : code.isLoop f.point.fn f.point.pos = true) (info : posInfo fn f.point.pos = some pi)
    (shape : Code.rowAt d.R.code d.f.point d.f.act =
      .read (Place.binding d.f.act (loopBinder pi.stmt f.point.pos)) fun v =>
        .read (Place.binding d.f.act (hiddenName "upper" f.point.pos)) (rest v))
    (events : d.node.evs = [.read (wholeOf (loopBinder pi.stmt f.point.pos)),
      .branch (wholeOf (hiddenName "upper" f.point.pos))])
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (held : ReferenceKinds.HeldSo d.b (x.runs d.fn) d.m.store d.f.act)
    (counts : ∀ loc h, d.m.store.get? loc = some h → h.counted)
    (expanded : expandBlocks (nodeTape sourceWidths d.context (x.runs d.fn) d.input d.node) widths =
      some (nodeTape (keyWidths (d.R.val d.m d.f)).key d.context (x.runs d.fn) d.input d.node))
    (view : b.store = m.asSource.store) (carry : k.Carries b d.m)
    (mapped : ∀ y, (holderRead st.reach (homeIn f.point.inside f.act) y).place.renamed
      (viewNames m.running) = Place.binding d.f.act y)
    (straight : d.st.reach.redirect = []) (live : d.f.act ∈ d.m.store.acts) :
    RowAnswers d.R.tc st.reach (code.rowAt f.point f.act)
      (nodeTape (keyWidths (d.R.val d.m d.f)).key d.context (x.runs d.fn) d.input d.node) m.store := by
  have checked := typed.rows _ f.act _ _ _ _ _ point d.nodeAtRow
  have header := headerPlan x d.R.tc f.act absent role body phase loop info
  have words := (headerWords checked header expanded).2
  have answers := projectedHeaderRow d shape events named held counts typed.sound.word
  obtain ⟨_, _, row⟩ := headerLocations f.act absent role body phase loop info
  rw [shape, words] at answers
  rw [row, words]
  exact headerEndpoints view carry mapped straight live answers

#print axioms headerTurn

end Kernel.MemberEntry
