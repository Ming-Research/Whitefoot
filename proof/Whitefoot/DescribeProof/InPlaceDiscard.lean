module

public import Whitefoot.DescribeProof.InPlaceFollowing

/-!
# An operation whose result is discarded (#2192)

The expression has no destination. Only the scope ends of the following
edge can remain after the operation.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (early0)

theorem operation_unmarked {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {name : String} {e : Tree} {dc : DeclaredCall σ}
    (decl : declaredCall? prm sp source name e = some dc) (inside : dc.endsRow = false) :
    spawnOf prm source e = none ∧ instanceOf? prm source name (some "spawn") e = none ∧
      ∃ op, dc.way = .inPlace op := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, _, _, _, _, _, kids, plain, resolved, _, rfl⟩
  · cases inside
  · cases inside
  have spawn := (Bool.or_eq_false_iff.mp plain).2
  exact ⟨by simp [spawnOf, spawnCall?, kids, spawn], by simp [instanceOf?, kids, resolved], _, rfl⟩

theorem discard_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {fn : SourceFn} {pt : SourcePt} {s0 child : Tree} {dc : DeclaredCall σ}
    (caller : pt.caller = none) (named : source.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    (kind : s0.stmt.prod = "expr_stmt")
    {rest : List Tree} (kids : s0.stmt.kids = child :: rest)
    (decl : declaredCall? prm sp source fn.name (.node "expr" [child]) = some dc)
    (inside : dc.endsRow = false) (act : ActId) :
    let fuel := s0.stmt.tokens.length * 4 + 8
    (∃ pi, ReadAt prm sp source fn pt s0 pi (actReads prm sp source fn pt) fuel id) ∧
    statementRead prm source fn pt = some (s0.stmt, scopeAt fn pt.pos, fuel) ∧
    sourceRowOf prm source posInfo pt act =
      withExpr prm source act (scopeAt fn pt.pos) fuel (.node "expr" [child]) fun _ =>
        assignmentEdge prm fn pt act [] := by
  dsimp only
  have listed : listStage? prm source pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  refine ⟨statement_row caller named stands listed moved, ?_, ?_⟩
  · simp [statementRead, info, stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  obtain ⟨spawn, noStart, _⟩ := operation_unmarked decl inside
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  simp only [stmtRow, early0, stmt, kind, kids, call, spawn, object, library, noStart,
    next, scope, fuels, ↓reduceIte] <;> rfl

theorem discard_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt child : Tree} {rest : List Tree}
    {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    (phase : pt.phase = 0) (kind : stmt.prod = "expr_stmt") (kids : stmt.kids = child :: rest)
    (decl : declaredCall? prm sp src fn.name (.node "expr" [child]) = some dc)
    (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ []) :
    ∃ before info, stmtEdges prm sp src fn pt stmt rd fuel =
      mkEdge fn pt [] 0 (followingWith fn.body pt.pos) before
        (some { info, after := [], applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  obtain ⟨_, _, op, way⟩ := operation_unmarked decl inside
  have test : testKind? stmt = none := by simp [testKind?, valueForm?, kind]
  cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    exact absurd (by simp only [stmtEdges, early0, test, Option.getD_none, kind, kids, decl, built, ↓reduceIte]) nonempty
  | some pair =>
    obtain ⟨before, info⟩ := pair
    exact ⟨before, info, by simp only [stmtEdges, early0, test, Option.getD_none, kind, kids, decl, way, built, ↓reduceIte]⟩

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

theorem discard_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0) (kind : s0.stmt.prod = "expr_stmt")
    {child : Tree} {rest : List Tree} (kids : s0.stmt.kids = child :: rest)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name (.node "expr" [child]) = some dc)
    (inside : dc.endsRow = false)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (kept : OthersKeep R src env made earlier) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨⟨_, read⟩, statement, shape⟩ := discard_row (sp := R.stateParams src) here.caller here.fn_
    here.stands phase moved kind kids decl inside g.readAct
  have edges := read.edges
  rw [(read.whole phase).1] at edges
  have nonempty := (here.listed h.accepts h.reads).1
  rw [edges] at nonempty
  obtain ⟨before, info, actual⟩ := discard_edges phase kind kids decl inside nonempty
  obtain ⟨ed, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have madeEdge := mem
  rw [actual] at madeEdge
  obtain ⟨_, call, _⟩ := resumed_edge madeEdge
  rw [← edges] at mem
  have startRow : Code.rowAt (R.code src) g.point g.act =
      sourceRowOf (R.params src) (R.source src) posInfo g.point g.readAct := by
    rw [here.own]
    exact (here.row row.row ordinary).resolve_right (by simp [phase])
  rw [← startRow] at shape
  have next : FollowsAt ed.dst ctl := by
    refine own_execRow_finishes strand.reach ?_ row.row
    rw [shape]
    exact RowFinishes.of_withExpr fun _ => following_finishes here.named phase madeEdge g.readAct []
  have passed : propagated? s0.stmt = none := by
    obtain ⟨ks, eq⟩ := RootTypes.node_of kind (by decide)
    obtain ⟨_, _, children⟩ := call_kids (grown_at h.reads here.mem here.stands _ _ eq)
    rw [eq, children]
    rfl
  refine following_returns h covered formed free known parts so reads ready arrives row here phase
    (by simp [kind]) (by simp [kind]) passed moved mem call madeEdge next ?_
  intro live domain a args at_ empty own r targs called b S vs T origin _ _ _ _ follow
  have item : (rowExprs s0.stmt).head? = some (.node "expr" [child]) := by simp [rowExprs, kind, kids]
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ statement item shape called
  have ran := row.row
  rw [exec] at ran
  have along := after_call origin (show b.place = _ from at_.place)
  have point := here.atPoint h.static read
  have went := (point.goesBy (a := b) (st0 := S) (k := 0) (target := followingWith fn.body g.point.pos) (owns := [])
    (first := []) (fun _ h => by cases h) Formed.within_nil (congrFun at_.place) along (.same stood.valid [])).1
  rw [phase] at went
  obtain ⟨d, roots, aside, last, out, dst, _, ends, going⟩ := resumed_walk madeEdge call (went _ _ _ ran)
  have nil : ActsTaken (R.setting src) S [] b last vs out := going.along.taken
  cases nil
  have all : Formed.AllLeave (σ := R.setting src) (roots.map Act.leave) := by
    intro act member
    obtain ⟨x, _, eq⟩ := List.mem_map.1 member
    exact ⟨x, eq.symm⟩
  obtain ⟨taken, late, split, whole⟩ := walkLeaves_split (e := ed) (first := [])
    (fun _ member => by cases member) all
  rw [← ends] at split
  have source : ed.src = g.point ∧ ed.dst.caller = none := by
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp madeEdge
    rw [← eq]
    exact ⟨rfl, rfl⟩
  exact operation_walk h free known so.execution ready arrives row here kept live source.1 dst
    (by rw [dst, source.2, here.caller]) call at_ split whole empty going
    Opening.closed_nil ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩ follow

end Kernel.DescribeProof.InPlaceCalls
