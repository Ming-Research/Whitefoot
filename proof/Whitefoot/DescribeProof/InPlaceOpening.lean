import Whitefoot.DescribeProof.InPlaceBinding
import Whitefoot.DescribeProof.InPlaceMatch

/-!
# Operation calls on the original statement row

Use the actual phase and absence of a part move before using the source
statement unchanged. Propagation and return have their own exit routes.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

/-- A give with no enclosing initializer would have no edge. -/
theorem give_destination {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {fn : SourceFn} {stmt : Tree}
    {initial : State (R.setting src)} {inputs : SValuation → Prop}
    (accepts : R.Accepts src) (reads : R.Reads src)
    (here : Here R src m prior s f strand fn stmt initial inputs)
    (phase : f.point.phase = 0) (moved : partMove? (scopeAt fn f.point.pos) stmt.stmt = none)
    (kind : stmt.stmt.prod = "give_stmt") :
    ∃ q x, enclosingInit fn.body f.point.pos = some (q, x) := by
  cases init : enclosingInit fn.body f.point.pos with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have listed : listStage? (R.params src) (R.source src) f.point.fn stmt.stmt f.point.phase = none := by
      simp [listStage?, kind]
    obtain ⟨_, same, read⟩ :=
      statement_row_exact (sp := R.stateParams src) here.caller here.fn_ here.stands listed moved
    have test : testKind? stmt.stmt = none := by simp [testKind?, valueForm?, kind]
    apply False.elim
    apply (here.listed accepts reads).1
    rw [read.edges, same]
    simp only [stmtEdges, phase, early0, test, kind, init, Option.getD_none, ↓reduceIte]

/-- Dispatch a successful first row that neither returns nor propagates.
The guard on the let form comes from opening_let_form, which rules out
a tuple delivery on the actual operation row. -/
theorem ordinary_opening {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {stmt e : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn stmt st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : ExpressionsTake R src env start made earlier) (writes : WritesTake R src env start made earlier)
    (phase : g.point.phase = 0) (moved : partMove? (scopeAt fn g.point.pos) stmt.stmt = none)
    (called : RowCall stmt.stmt e) (item : (rowExprs stmt.stmt).head? = some e)
    (form : stmt.stmt.prod = "let_stmt" → formOf stmt.stmt = none)
    (notReturn : stmt.stmt.prod ≠ "return_stmt") (passed : propagated? stmt.stmt = none)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R src made s g dc.callee ts u own r)
    (typed : (R.setting src).typed r dc.decl.resultTy = true)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  cases called with
  | tuple kind tuple _ =>
    rw [form kind] at tuple
    cases tuple
  | @value v _ kind value expr =>
    have tag := value
    unfold valueForm? at tag
    rw [ite_eq_left (by rw [kind]; rfl)] at tag
    have kinds : (v.prod == "value_if" || v.prod == "value_match") = true := List.find?_some tag
    rcases Bool.or_eq_true_iff.1 kinds with test | matched
    · refine test_returns h covered formed free known parts so reads ready arrives row here phase
        (.inr ⟨_, value, eq_of_beq test⟩) ?_ decl inside moved ordinary
      rw [value]
      exact expr
    · exact match_returns h covered formed free known parts so reads ready arrives row here plain others writes
        phase moved (.inr ⟨kind, form kind, _, value, eq_of_beq matched, expr⟩) item passed decl inside op typed ordinary
  | @bound rhs _ kind direct right expr =>
    have prod := RootTypes.found_prod right
    obtain ⟨k, x, o, shape, _⟩ := RootTypes.let_right (RootTypes.stmt_derived h.reads here.mem here.stands).self
      kind (List.mem_of_find?_eq_some right) (by rw [prod]; decide)
    rw [shape] at right
    exact binding_returns h covered formed free known parts so reads ready arrives row here phase
      (.ordinary (.leaf k) rhs x [.leaf o, rhs] kind (form kind) direct (by rw [shape] <;> rfl) right expr)
      passed item decl inside moved ordinary writes others
  | passed _ _ right expr =>
    unfold propagated? at passed
    rw [right, Option.bind_some, expr] at passed
    cases passed
  | tested kind expr =>
    rcases kind with test | matched | chained | invalid
    · exact test_returns h covered formed free known parts so reads ready arrives row here phase
        (.inl test) (by simpa [valueForm?, test] using expr) decl inside moved ordinary
    · exact match_returns h covered formed free known parts so reads ready arrives row here plain others writes
        phase moved (.inl ⟨matched, expr⟩) item passed decl inside op typed ordinary
    · exact test_returns_at h covered formed free known parts so reads ready arrives row here phase
        (.inl (.inr chained)) passed item (by simpa [valueForm?, chained] using expr) decl inside moved ordinary
    · simp [rowExprs, invalid] at item
  | assigned kind expr =>
    obtain ⟨ks, tree⟩ := RootTypes.node_of kind (by decide)
    obtain ⟨_, p, _, _, _, rfl⟩ := set_kids (grown_at h.reads here.mem here.stands _ _ tree)
    have target : stmt.stmt.kids.find? (·.prod == "place") = some (.node "place" p) := by
      rw [tree]
      simp [Tree.kids, Tree.prod]
    exact assignment_returns h covered formed free known parts so reads ready arrives row here phase kind
      target expr decl inside moved ordinary others expressions writes
  | given kind expr =>
    obtain ⟨q, x, init⟩ := give_destination h.accepts h.reads here phase moved kind
    exact binding_returns h covered formed free known parts so reads ready arrives row here phase
      (.give q x kind init expr) passed item decl inside moved ordinary writes others
  | alone kind kids =>
    exact discard_returns h covered formed free known parts so reads ready arrives row here phase
      kind kids decl inside moved ordinary others
  | returned kind _ => exact (notReturn kind).elim

end Kernel.DescribeProof.InPlaceCalls
