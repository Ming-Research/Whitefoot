import Whitefoot.DescribeProof.ReturnEntry
import Whitefoot.DescribeProof.Returns.Selection

/-!
# The declaration and comparison at a direct supplied call

Find the declaration from the actual calling row and its own continuation.
The returning frame identifies the successor at which to read the comparison.
This argument needs no source node for the frame running the definition.
-/

namespace Kernel.DescribeProof.Returns

open EntryRows StateProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Read the comparison for the actual signature back at the caller's
store, with the roots of the parameters bound by this call. -/
theorem supplied_comparison (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (entries : EveryDescribed EntryComparedApart)
    (inst : SuppliedAt R src b.g.point b.entry) :
    ∃ sig, Signed R src b.entry b.info sig ∧
      comparedApart (R.setting src) sig b.store b.params = true := by
  obtain ⟨declared, owed, gives, well, folds, someValue⟩ :=
    continuation_arguments h covered free so passes b.row b.at_ b.given
  have reach := newest_reached (soFar_before so b.row.before).execution
  have plain := Others.ready_plain (h.runsAt free reach) b.row.ready
  obtain ⟨fn, hf, named, s0, atStmt, e, fired, placed⟩ :=
    EntryCalls.row_fired h.accepts h.reads plain b.at_.state
      (source_begins (ph := 0) plain (by exact fun no => no) b.row.row)
  obtain ⟨names, _, _⟩ := EntryCalls.owed_enters h.reads plain hf named atStmt fired placed owed
  have passed : EntryRows.PassedTo R src b.made b.earlier b.s b.g b.strand b.store b.events b.control b.entry
      b.passed b.st b.before b.info b.inputs b.a1 b.args :=
    ⟨b.row.ready, b.row.running, b.row.row, .inl ⟨b.dests, b.resume, rfl⟩, names, b.at_.state, b.at_.traced,
      owed, declared, b.given, well, folds, someValue⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, outside⟩ := inst
  rcases names with ⟨fd, mem, eq, _⟩ | ⟨offset, t, there, kind, callee⟩
  · refine absurd ?_ outside
    show ((R.source src).fn? b.entry.fn).isSome = true
    rw [eq, (Formed.entry_point fd).1]
    exact Option.isSome_iff_exists.2 ⟨fd, Formed.found_fn h.reads mem⟩
  obtain ⟨sig, _, _, _, _, _, signed⟩ := supplied_signed h.declarations declared there kind callee
  refine ⟨sig, signed, ?_⟩
  obtain ⟨under, n, later, below, callers, ret, after, frames, waits⟩ := b.ends.returns
  obtain ⟨next, f, sub, ready, point, act, fresh, bound, _⟩ :=
    returned_entry h free covered so b.row ret after frames waits
  have firstSo := soFar_before so (sub.trans ret.before)
  have ex := firstSo.execution
  have apart := entries R w permits src env start received h free next (b.made :: b.earlier) firstSo
  obtain ⟨arrives, first⟩ := fresh_arrival h free ex ready fresh
  obtain ⟨v, hv, cov⟩ := someValue
  have args := return_args f.act bound.distinct (passed.arguments hv cov)
  obtain ⟨arrived, kept⟩ := passed_arrived (h.lands free ex) ex bound passed gives ready arrives first signed
    hv cov args (at_entry (info := b.info) (passed := b.passed) f.act).2
  have checked := compared_at_entry signed.entered args arrived
    (apart (by simp) b.s f ready arrives first sig (by rw [point]; exact signed.signature.entersWith))
  have same : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      b.a1.store.get? ⟨.constant x, []⟩ = b.made.store.get? ⟨.constant x, []⟩ :=
    fun x ty k hk => ((acts_keepConstants passed.taken.1 hv).2.2 x ty k hk).symm
  have transfer := comparison_at_call sig gives hv cov args fun x ty k hk =>
    (same x ty k hk).trans (ConstantsKept.execRow_consts b.strand.reach
      (Code.rowAt (R.code src) b.g.point b.g.act) b.row.row x).symm
  unfold BodyReturn.params
  rw [← act, ← transfer]
  unfold comparedApart at checked ⊢
  rw [comparison_same (s := b.a1.store) (t := next.store) (params := parameters f.act b.info b.passed) sig kept]
  · exact checked
  · intro x ty k hk
    obtain ⟨_, there, _⟩ := constant_there (env := env) (received := received) h.reads hk
    exact (same x ty k hk).trans ((there b.made reach).trans (there next (newest_reached ex)).symm)

/-- Transport a supplied entry comparison through the declaration.
Only the close case can add guarantees. It has no reference operands. -/
theorem declared_comparison {t : CallTarget} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    {info : CallInfo (R.setting src)} {before : List (Act (R.setting src))}
    (agrees : DeclarationAgrees R src t sig ty written d)
    (declared : (R.stateParams src).declared t.name = some d)
    (given : CallEdges.Given (R.stateParams src) before info) (name : t.name = info.callee)
    (entered : EntryFrame.Entered sig info)
    (clauses : ParameterClausesAgree sig d)
    (close : t.closes = true → ∀ p ∈ sig.params, p.2.2 = false)
    (s : Store) (params : List (RootEntry (R.setting src).toRelSetting))
    (checked : comparedApart (R.setting src) sig s params = true) :
    comparedApart (R.setting src) info.sig s params = true := by
  unfold comparedApart at checked ⊢
  by_cases isClose : t.closes = true
  · rw [comparison_values agrees.formed entered.same (close isClose)]
    rfl
  obtain ⟨other, found, contract, ctx, _⟩ := given.contract
  rw [← name] at found
  obtain rfl := Option.some.inj (declared.symm.trans found)
  have same : info.contract = sig.contract := by
    rw [contract, agrees.contract, ite_eq_right isClose]
    simp [Contract.promising]
  rw [comparison_signature agrees.formed entered.same (name.symm.trans agrees.name.symm) same]
  · exact checked
  · rintro ⟨x, ty, ref⟩ mem flag k kind
    change ref = true at flag
    subst ref
    change (invariantPositions _ info.ctx).filterMap (carriedAt _ x k) = _
    rw [ctx]
    exact clauses x ty mem k kind

/-- #2169 reads both contexts from the same declaration. Membership
of invariant positions alone does not identify the ordered clauses. -/
def SuppliedContexts (R : Reader) (src : SourceProgram) : Prop :=
  ∀ caller offset t entry sig ty written d,
    (R.params src).target caller offset = some t → t.kind = .supplied entry →
    R.declaration src t.name = some (sig, ty, written) →
    (R.stateParams src).declared t.name = some d → sig.ctx = d.ctx

/-- #2169 reads the parameter modes of the selected close instance. -/
def CloseModes (R : Reader) (src : SourceProgram) : Prop :=
  ∀ caller offset t entry, (R.params src).target caller offset = some t →
    t.kind = .supplied entry → t.closes = true → ∀ p ∈ t.params, p.2 = .owned

/-- The first conjunct of a supplied return, independently of its edits. -/
theorem supplied_apart (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (b : BodyReturn R src m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (entries : EveryDescribed EntryComparedApart)
    (contexts : SuppliedContexts R src) (modes : CloseModes R src)
    (inst : SuppliedAt R src b.g.point b.entry) :
    (∃ sig, R.SignatureOf src b.entry b.info.callee sig) ∧
      comparedApart (R.setting src) b.info.sig b.store b.params = true := by
  obtain ⟨sig, signed, compared⟩ := supplied_comparison h covered free so b passes entries inst
  refine ⟨⟨sig, signed.signature⟩, ?_⟩
  obtain ⟨offset, t, other, ty, written, d, target, kind, _, decl, found, agrees, _, outside⟩ := inst
  rcases signed.signature with ⟨fd, mem, eq, _⟩ | ⟨ty', written', _, marked, actual⟩
  · refine absurd ?_ outside
    show ((R.source src).fn? b.entry.fn).isSome = true
    rw [eq, (Formed.entry_point fd).1]
    exact Option.isSome_iff_exists.2 ⟨fd, Formed.found_fn h.reads mem⟩
  have name := Option.some.inj ((agrees.entered _ kind).2.1.symm.trans marked)
  rw [← name] at actual
  have eq := (Prod.mk.inj (Option.some.inj (decl.symm.trans actual))).1
  subst other
  have given := (continuation_arguments h covered free so passes b.row b.at_ b.given).1
  refine declared_comparison agrees found given name signed.entered ?_ ?_ b.store b.params compared
  · intro x tp mem k which
    rw [contexts _ _ _ _ _ _ _ _ target kind decl found]
  · intro close p mem
    have ref : p.2.2 ∈ sig.params.map (·.2.2) := List.mem_map.2 ⟨p, mem, rfl⟩
    rw [agrees.modes] at ref
    obtain ⟨q, hq, flag⟩ := List.mem_map.1 ref
    rw [← flag, modes _ _ _ _ target kind close q hq]
    rfl

end Kernel.DescribeProof.Returns
