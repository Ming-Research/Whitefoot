module

public import Whitefoot.DescribeProof.Expressions.GuardSite
public import Whitefoot.DescribeProof.Expressions.NoCalls
public import Whitefoot.DescribeProof.Expressions.Taken
public import Whitefoot.SourceGuards

/-!
# A guard at the point where its strand waits (#2182)

The test uses the bindings of the block, including the reference to the
object. Recover that scope, its fuel and its typed expression from the
reading. A direct borrow cannot be the Bool the test asks for. A guard
cannot exchange places either. The same expression proof as for a row
therefore applies with no write premise.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source}
  {fn : SourceFn} {pt : SourcePt} {stmt g : Tree}

/-- The tokens of the guard follow the header's `when`. Its occurrence
is not one of the expressions typed before the guard at the outer position. -/
def GuardPositions (source : Source) : Prop :=
  ∀ f ∈ source.fns, ∀ p s, stmtAt f.body p = some s → s.stmt.prod = "atomic_stmt" →
    ∀ e, atomicGuard? s.stmt = some e → (p, e) ∉ typedExprs f

private theorem statement_mem {pos : SPos} (found : stmtAt fn.body pos = some stmt) :
    (pos, stmt) ∈ statementsOf fn :=
  List.mem_filterMap.mpr ⟨pos, mem_bodyPositions found, by rw [found]; rfl⟩

/-- A check of the source positions using the byte offsets of the tokens. -/
def guardPositionsB (src : Source) : Bool :=
  src.fns.all fun f => (statementsOf f).all fun (p, s) =>
    if s.stmt.prod == "atomic_stmt" then
      (atomicGuard? s.stmt).all fun e => !(typedExprs f).any fun x =>
        p == x.1 && e.tokens.map (·.start) == x.2.tokens.map (·.start)
    else true

theorem guardPositions_of_check (checked : guardPositionsB source = true) : GuardPositions source := by
  intro f hf p s found kind e test outer
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked f hf) _ (statement_mem found)
  have same : (typedExprs f).any (fun x => p == x.1 && e.tokens.map (·.start) == x.2.tokens.map (·.start)) = true :=
    List.any_eq_true.mpr ⟨(p, e), outer, by simp⟩
  simp only [kind, beq_self_eq_true, ↓reduceIte, test, Option.all_some] at ok
  rw [same] at ok
  cases ok

/-- The two relevant type equations are that of a condition and that
of a direct borrow. The truth type has variants and no referent. -/
theorem guard_not_borrowed (types : TypesRead source prm sp) (laws : StateLaws σ) (hf : fn ∈ source.fns)
    {pos : SPos} (found : stmtAt fn.body pos = some stmt) (kind : stmt.stmt.prod = "atomic_stmt")
    (test : atomicGuard? stmt.stmt = some g) (inside : (pos ++ [0, 0], g) ∈ typedExprs fn) :
    borrowedOutright g = none := by
  have condition : conditionOf pos stmt.stmt = some (pos ++ [0, 0], g) := by
    have noIf : testKind? stmt.stmt = none := by
      simp [testKind?, valueForm?, kind] <;> rfl
    rw [conditionOf, noIf, test] <;> rfl
  have eq : (some σ.truth, sp.exprTy fn (pos ++ [0, 0]) g) ∈ passedEquations prm sp source fn := by
    unfold passedEquations
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(pos, stmt), statement_mem found, ?_⟩))
    simp only [condition, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton]
  have truth : sp.exprTy fn (pos ++ [0, 0]) g = some σ.truth := types.passed fn hf _ eq _ rfl
  cases borrow : borrowedOutright g with
  | none => rfl
  | some p =>
    obtain ⟨ty, refers, _⟩ := types.borrows fn hf _ inside p σ.truth borrow truth
    have noVariants := (laws.referent_plain _ _ refers).2
    rw [laws.truth_variants] at noVariants
    cases noVariants

private theorem at_guard (positions : GuardPositions source) (site : HeaderSite prm source pt)
    (fn_ : source.fn? pt.fn = some fn) {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {w : Tree → Tree}
    (reads : (tree, rd, fuel, q, w) ∈ rowReads prm sp source fn pt)
    (test : atomicGuard? tree = some g) (typed : (q, w g) ∈ typedExprs fn)
    (plain : callsFunction prm source pt.fn g = false) :
    w = id ∧ ∃ s, stmtAt fn.body pt.pos = some s ∧ s.stmt.prod = "atomic_stmt" ∧ atomicGuard? s.stmt = some g ∧
      (pt.pos ++ [0, 0], g) ∈ typedExprs fn ∧
      ∀ act vs, (atomicHeaderAt prm source pt act).test vs =
        rowTest (withExpr prm source act rd.names fuel g guardResult) := by
  obtain ⟨fn', pi, k, ro, found, info, kind, choice⟩ := site
  rw [fn_] at found
  cases found
  obtain ⟨s, here, same⟩ := Option.map_eq_some_iff.mp info
  have atomic : s.stmt.prod = "atomic_stmt" := by subst pi; exact kind
  have selected : atomicChoice prm source pt (atomicTargets s.stmt).length = .ok (k, ro) := by
    subst pi
    exact choice
  have noMoves : heldMoves prm source fn pt.pos (SPt.of pt).phase = [] := by
    have ended : endedOwners (scopeAt fn pt.pos) s.stmt = [] := by simp [endedOwners, rowExprs, atomic] <;> rfl
    have stage : listStage? prm source fn.name s.stmt (SPt.of pt).phase = none := by
      rw [listStage?, atomic] <;> rfl
    simp only [heldMoves, here, stage, partMove?, ended, Option.toList_none]
  unfold rowReads at reads
  rw [here] at reads
  dsimp only at reads
  rcases List.mem_cons.mp reads with ordinary | other
  · cases ordinary
    exact (positions fn (List.mem_of_find?_eq_some fn_) _ _ here atomic g test typed).elim
  · simp only [noMoves, List.map_nil, List.append] at other
    split at other
    · cases List.mem_singleton.mp other
      refine ⟨rfl, s, here, atomic, test, typed, ?_⟩
      intro act vs
      simp only [atomicHeaderAt, atomicHeaderBy, fn_, posInfo, here, Option.map_some, selected, atomicHeader, test, callsGuard, plain, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] <;> rfl
    · cases other

/-- Two walks of a test can report different lists of events. Neither
the value judgment nor the stop judgment uses those lists. -/
private theorem test_end {W : (Held → Row Bool) → Row Bool} {objects : List ObjId} {a : ArrivalAt σ}
    {st : State σ} {acts : List (Act σ)} {held : SValuation → Prop}
    {says : ArrivalAt σ → SValuation → Held → Prop} {fin fin' : WalkEnd Held}
    (walk : TestWalks objects a.store W fin) (other : TestWalks objects a.store W fin')
    (taken : WalkTaken st acts a held (fun _ a1 => a1 = a) says [] fin) :
    WalkTaken st acts a held (fun _ a1 => a1 = a) says [] fin' := by
  have same := TestWalks.unique walk other
  cases fin <;> cases fin'
  · obtain ⟨rfl, rfl⟩ := same
    exact taken
  · exact False.elim same
  · exact False.elim same
  · rename_i why why'
    have eq : why = why' := same
    rw [← eq]
    exact taken

theorem guards_taken (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm) (selections : SelectionForm)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (others : OthersAndAtomic)
    (positions : ∀ (R : Reader) src, R.Reads src → GuardPositions (R.source src)) :
    EveryDescribed GuardsTake := by
  intro R w permits src env start received h free m prior so live s f strand callers o header seen next found idle mode
    frames alone fn fn_ tree rd fuel q written reads g test inside name acts x gives st a held row
  refine ⟨row.1.typed h.accepts h.reads h.laws fn_ reads inside gives, ?_⟩
  intro roots active fin walk
  have runs := h.runsAt free (newest_reached so.execution)
  have site := waiting_site runs.toLandsAt found mode frames
  obtain ⟨rfl, stmt, here, kind, guard, listed, same⟩ := at_guard (positions R src h.reads) site fn_ reads test inside
    (FormsProof.no_function gives _)
  have mem := List.mem_of_find?_eq_some fn_
  have plain := guard_not_borrowed h.reads.types h.laws mem here kind guard listed
  have silent := SourceGuards.guard_of_accepted h.accepts.contexts mem here kind
  have noSwap := (SourceGuards.guardWritesOf_nil silent guard).2
  obtain ⟨_, check, good, checked⟩ := guard_checked runs (h.tries free) live found idle mode frames alone
  rw [same] at checked
  let K := guardWalking (R := R) (src := src) (s := s) (prior := prior) (E := True) check good
  have given := at_reading (s := s) (f := f) covered formed typed ways selects refs known led keys others h free so
    K fn_ reads (.inr ⟨live, strand, callers, o, header, seen, next, found, idle, mode, frames⟩)
    (fun edge => edge) (fun stands => ⟨[], GuardAt.valid stands⟩) (fun no => (no trivial).elim)
  have stands : GuardAt R src m s f (header.held o) check
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel g guardResult) st a :=
    ⟨⟨[], checked⟩, ⟨fun r _ => roots r, fun i _ _ => active i⟩, row.2.1⟩
  have edge : EdgeOf R src m prior s f (acts ++ []) st a held := by
    rw [List.append_nil]
    exact ⟨row.1, row.2.2⟩
  obtain ⟨actual, ran, taken⟩ := expression_taken (k := guardResult) (fuel := fuel) (later := []) (acc := []) given
    (fun n => (operands_taken places forms entries selections given n).2) inside .plain gives edge (given.namesPlaced row) stands
    (fun borrow => (borrow plain).elim) (fun ck kids exchange => (noSwap ck kids exchange).elim)
  exact test_end (fin := actual) ran walk taken

end Kernel.DescribeProof
