module

import all Init.Data.String.Defs
public import Whitefoot.BodyPositions
public import Whitefoot.DescribeProof.MeasureCells
public import Whitefoot.ReadProgram.Aggregates
public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.ReadProgram.ParallelLaws
public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.Headers.Body
public import Whitefoot.DescribeProof.SiteResume
public import Whitefoot.DescribeProof.PointEdges
public import Whitefoot.SiteRuns
public import Whitefoot.SiteSeparation
public import Whitefoot.SoloTable
public import Whitefoot.SafetyProof.LaunchPositions
public import Whitefoot.SafetyProof.SourceBirth
public import Whitefoot.SiteStates

@[expose] public section


namespace Kernel.SiteSteps
open StateProof

/-- The site setting uses the chapter's exact row facts and measure cells.
Their value measures cannot introduce a second source. -/
theorem SiteRules.ofLaws {src : Source} (laws : StateLaws (siteStateSetting src)) :
    SiteRules src := by
  have cells : SourceCells (siteStateSetting src) := chapterCells (siteInput src)
  exact ⟨laws, cells, cells.sources⟩

/-- Read the window records from the program used to build this code.
The inventory's declaration conditions are checked on that same source. -/
theorem SiteRules.ofParallel {given : ReadProgram.Given} {src : SourceProgram}
    {r : ReadProgram.Parallel} {code : SiteCode}
    (read : ReadProgram.readParallel given src = .ok r) (same : code = r.code)
    (plain : (siteInput code.base.source).StructsPlain)
    (names : ReadProgram.Laws.DistinctNames (siteInput code.base.source)) :
    SiteRules code.base.source := by
  have source : code.base.source = (ReadProgram.builtOf given src).source := by
    rw [same]
    exact (ReadProgram.parallelSource read).2.2.1
  rw [source] at plain names ⊢
  exact SiteRules.ofLaws (siteStateLaws (ReadProgram.siteLawful _ plain names.variantNames
    names.fieldNames (ReadProgram.sourceRecords given src)))

#print axioms SiteRules.ofLaws
#print axioms SiteRules.ofParallel

open DescribeProof.Formed

/-- For the source function, state lookups at invariant inputs and
machine arrivals suffice to order all intermediate symbolic points.
Use the site's own transfers even at dependencies of a join. -/
theorem siteOrdered {prm : RowParams} {source : Source} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads source prm bound) (listed : fn ∈ source.fns) :
    let c := siteSym prm source fn
    let atPoint := siteAt c (siteDerivationFor source c)
    (∀ q p acts inv label, (q, Into.invariant p acts inv label) ∈ c.table →
      ∃ s, atPoint p = some s) →
    (∀ m, (m = entryOf fn ∨ ∃ a ∈ c.arrivals, a.1.2 = m) → ∃ s, atPoint (SPt.of m) = some s) →
    SymCode.Ordered c := by
  intro c atPoint invariants machine
  let sp := siteStateParams source prm
  obtain ⟨sig, entry, _⟩ := reads.entry fn listed
  have found : sp.entry fn = some sig := entry
  obtain ⟨settled, table, arrivals, _⟩ := settledFn_built prm sp source (stepBound fn) fn
  change c.table = (buildFn prm sp source fn settled).table at table
  change c.arrivals = (buildFn prm sp source fn settled).arrivals at arrivals
  have keys : (c.table.map (·.1)).Nodup := by
    rw [table]
    exact (fn_nodup prm sp source fn settled found).1
  have topoFacts := topo_spec c.table keys
  have atDeps : ∀ p, (∃ s, atPoint p = some s) →
      p ∈ c.order ∧ ∀ i, (p, i) ∈ c.table → ∀ d ∈ i.deps,
        d ∈ c.order ∧ ∃ s, atPoint d = some s := by
    rintro p ⟨s, look⟩
    obtain ⟨mem, _, deps⟩ := SoloTable.stated_at c (siteDerivationFor source c) topoFacts.1 look
    obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
    refine ⟨mem, ?_⟩
    intro i hit d uses
    rw [← into_entry (c := c) keys hit] at uses
    obtain ⟨earlier, state⟩ := deps pre post eq d uses
    exact ⟨by rw [eq]; exact List.mem_append_left _ earlier, state⟩
  apply ordered_of (c := c) rfl keys
  have maximal : Maximal c.order (buildFn prm sp source fn settled).table := by
    rw [← table]
    exact topoFacts.2.2.2
  change ∀ x ∈ c.table, ∀ d ∈ x.2.deps, d ∈ c.order
  rw [table]
  apply fn_fed prm sp source fn settled found c.order maximal
  · intro q p acts inv label hit
    rw [← table] at hit
    have facts := atDeps p (invariants q p acts inv label hit)
    rw [← table]
    exact ⟨facts.1, fun i mem d dep => (facts.2 i mem d dep).1⟩
  · intro m reached
    rw [← arrivals] at reached
    have facts := atDeps _ (machine m reached)
    rw [← table]
    refine ⟨facts.1, ?_⟩
    intro i mem d dep
    obtain ⟨inside, lookup⟩ := facts.2 i mem d dep
    exact ⟨inside, fun j hit u used => ((atDeps d lookup).2 j hit u used).1⟩

/-- Exit points are ordered locally, including a return through a call.
The program comparison only concerns the preceding rows. -/
theorem orderWithExits {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {σ : StateSetting} (c : SrcCode σ) (core : List (SPt × Into σ SPt)) (exits : List (SymEdge σ))
    (table : c.table = core ++ (exits.filterMap SymEdge.exitPoints).flatMap (·.1))
    (keys : (c.table.map (·.1)).Nodup) (order : c.order = topo c.table)
    (sources : ∀ e ∈ exits, SPt.of e.src ∈ core.map (·.1))
    (deps : ∀ x ∈ core, ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
      ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) :
    SymCode.Ordered c := by
  have maximal : Maximal c.order c.table := by
    rw [order]
    exact (topo_spec c.table keys).2.2.2
  have sub : ∀ x ∈ core, x ∈ c.table := by
    intro x mem
    rw [table]
    exact List.mem_append_left _ mem
  let full := R.symbolic src
  have old := DescribeProof.Formed.ordered R src accepts read
  have unique := table_nodup R src read
  let kept := fun p : SPt => p ∈ core.map (·.1) → p ∈ c.order
  have walk : ∀ rest pre : List SPt, full.order = pre ++ rest →
      (∀ p ∈ pre, kept p) → ∀ p ∈ rest, kept p := by
    intro rest
    induction rest with
    | nil => simp
    | cons q tail ih =>
      intro pre cut prior
      have now : kept q := by
        intro mem
        obtain ⟨⟨r, i⟩, row, eq⟩ := List.mem_map.mp mem
        change r = q at eq
        subst r
        apply maximal (q, i) (sub _ row)
        intro d dep
        obtain ⟨localKey, j, hit, used⟩ := deps (q, i) row d dep
        refine prior d ?_ localKey
        apply old.2.1 pre q tail cut d
        change d ∈ (SymCode.into full q).deps
        rw [into_entry (c := full) unique hit]
        exact used
      intro p mem
      rcases List.mem_cons.mp mem with same | later
      · rw [same]
        exact now
      refine ih (pre ++ [q]) (by simp [cut]) ?_ p later
      intro r seen
      rcases List.mem_append.mp seen with earlier | last
      · exact prior r earlier
      · rw [List.mem_singleton.mp last]
        exact now
  have earlier : ∀ x ∈ core, ∀ d ∈ x.2.deps, d ∈ c.order := by
    intro x row d dep
    obtain ⟨localKey, i, hit, used⟩ := deps x row d dep
    exact walk full.order [] rfl (by simp) d (table_fed R src accepts read (x.1, i) hit d used) localKey
  apply ordered_of order keys
  intro x mem
  rw [table] at mem
  rcases List.mem_append.mp mem with row | ends
  · exact earlier x row
  obtain ⟨r, hr, atEnd⟩ := List.mem_flatMap.mp ends
  obtain ⟨e, he, found⟩ := List.mem_filterMap.mp hr
  obtain ⟨y, row, eq⟩ := List.mem_map.mp (sources e he)
  have source : SPt.of e.src ∈ c.order := eq ▸ maximal y (sub y row) (earlier y row)
  have whole : ∀ z ∈ r.1, z ∈ c.table := by
    intro z hz
    rw [table]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩)
  unfold SymEdge.exitPoints at found
  cases ex : e.exit with
  | none => simp [ex] at found
  | some v =>
    simp only [ex, Option.map_some, Option.some.injEq] at found
    subst found
    cases called : e.call with
    | none =>
      simp only [called, List.mem_singleton] at atEnd
      subst atEnd
      simpa [Into.deps] using source
    | some call =>
      simp only [called] at atEnd whole
      have cp : e.callPoint ∈ c.order :=
        maximal (_, .continuation (SPt.of e.src) e.acts call.info []) (whole _ List.mem_cons_self)
          (by simpa [Into.deps] using source)
      rcases List.mem_cons.mp atEnd with rfl | last
      · simpa [Into.deps] using source
      · rw [List.mem_singleton] at last
        subst last
        simpa [Into.deps] using cp

#print axioms orderWithExits

/-- Only dependency positions are compared with the accepted program.
No equality of states or derivations is needed. -/
theorem acceptedOrder {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let c := siteSym (R.params src) (R.source src) fn
    (∀ x ∈ c.table, ∀ d ∈ x.2.deps, d ∈ c.table.map (·.1) ∧
      ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c := by
  intro c matchesDep
  obtain ⟨sig, entry, _⟩ := sites.entry fn listed
  let sp := siteStateParams (R.source src) (R.params src)
  have found : sp.entry fn = some sig := entry
  obtain ⟨settled, table, _⟩ := settledFn_built (R.params src) sp (R.source src) (stepBound fn) fn
  change c.table = (buildFn (R.params src) sp (R.source src) fn settled).table at table
  have keys : (c.table.map (·.1)).Nodup := by
    rw [table]
    exact (fn_nodup (R.params src) sp (R.source src) fn settled found).1
  exact orderWithExits accepts read c c.table [] (by simp) keys rfl (by simp) matchesDep

private theorem walkDependencies {σ τ : StateSetting} (f : SourceFn)
    (left right : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (rest : List Passed),
      (∀ q, Passed.invariant q ∈ rest → (left q).isSome = (right q).isSome) →
      ∀ (start : SPt) (as₁ : List (Act σ)) (as₂ : List (Act τ)) (j : Nat)
        (rows₁ : List (SPt × Into σ SPt)) (rows₂ : List (SPt × Into τ SPt)),
      rows₁.map (fun x => (x.1, x.2.deps)) = rows₂.map (fun x => (x.1, x.2.deps)) →
      let a := passChain f left base label (start, as₁) rest j rows₁
      let b := passChain f right base label (start, as₂) rest j rows₂
      a.1.map (fun x => (x.1, x.2.deps)) = b.1.map (fun x => (x.1, x.2.deps)) ∧
        a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 := by
    intro rest
    induction rest with
    | nil => exact fun _ _ _ _ _ _ _ eq => ⟨eq, rfl, rfl⟩
    | cons step tail ih =>
      intro agrees start as₁ as₂ j rows₁ rows₂ eq
      have next := ih (fun q mem => agrees q (List.mem_cons_of_mem _ mem))
      cases step with
      | header _ => exact ⟨eq, rfl, rfl⟩
      | invariant q =>
        have hit := agrees q List.mem_cons_self
        cases a : left q <;> cases b : right q <;> simp only [a, b, Option.isSome] at hit
        · simp only [passChain, a, b]
          exact next start as₁ as₂ (j+1) rows₁ rows₂ eq
        · contradiction
        · contradiction
        · simp only [passChain, a, b]
          apply next
          rw [List.map_append, List.map_append]
          exact congrArg (fun rows => rows ++ [({ base with tag := s!"{label} invariant {j}" }, [start])]) eq

/-- Different actions and measured clauses still give the same predecessor list. -/
theorem passDependencies {σ τ : StateSetting} (f : SourceFn) (left right : SPos → Option LocalInvariant)
    (base : SPt) (label : String) (ps : List Passed)
    (same : ∀ p, Passed.invariant p ∈ ps → (left p).isSome = (right p).isSome)
    (p : SPt) (xs : List (Act σ)) (ys : List (Act τ)) :
    let a := passChain f left base label (p, xs) ps 0 []
    let b := passChain f right base label (p, ys) ps 0 []
    a.1.map (fun x => (x.1, x.2.deps)) = b.1.map (fun x => (x.1, x.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 := by
  exact walkDependencies f left right base label ps same p xs ys 0 [] [] rfl

/-- The continuation point precedes the same passed invariant points
even when the two readings use different call information. -/
theorem chainDependencies {σ τ : StateSetting} (f : SourceFn) (left right : SPos → Option LocalInvariant)
    (a : SymEdge σ) (b : SymEdge τ) (source : a.src = b.src) (ordinal : a.k = b.k)
    (passed : a.passed = b.passed) (call : a.call.isSome = b.call.isSome)
    (same : ∀ p, Passed.invariant p ∈ a.passed → (left p).isSome = (right p).isSome) :
    let x := chainOf f left a
    let y := chainOf f right b
    x.2.1.map (fun t => (t.1, t.2.deps)) = y.2.1.map (fun t => (t.1, t.2.deps)) ∧
      x.2.2.1.1 = y.2.2.1.1 ∧ x.2.2.2 = y.2.2.2 := by
  cases ha : a.call <;> cases hb : b.call <;> simp only [ha, hb, Option.isSome] at call
  · simp only [chainOf, ha, hb, ← source, ← ordinal, ← passed]
    exact passDependencies f left right (SPt.of a.src) s!"edge {a.k}" a.passed same
      (SPt.of a.src) a.acts b.acts
  · contradiction
  · contradiction
  · simp only [chainOf, ha, hb, SymEdge.callPoint, ← source, ← ordinal, ← passed]
    apply walkDependencies f left right (SPt.of a.src) s!"edge {a.k}" a.passed same
    rfl

#print axioms chainDependencies

private theorem localPresence {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns)
    {p : SPos} (position : ∃ t, (p, t) ∈ statementsOf fn) :
    ((siteStateParams (R.source src) (R.params src)).localInvariant fn p).isSome =
      ((R.stateParams src).localInvariant fn p).isSome := by
  obtain ⟨t, found⟩ := position
  have a := sites.locals fn listed (p, t) found
  have b := read.locals fn listed (p, t) found
  change ((siteSourceParams (R.source src) (R.params src)).localInvariant fn p).isSome = _
  by_cases inv : t.stmt.prod = "invariant_stmt"
  · simp only [inv, ite_true] at a b
    obtain ⟨_, _, ha⟩ := a
    obtain ⟨_, _, hb⟩ := b
    rw [ha, hb]
    rfl
  · simp only [inv, ite_false] at a b
    rw [a, b]

/-- Entry reads agree on the presence of each local invariant by the
source statement, independently of the types used to measure it. -/
theorem entryDependencies {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns)
    (positions : ∀ p, Passed.invariant p ∈ (entryWith fn).2 → ∃ t, (p, t) ∈ statementsOf fn) :
    let a := entryChain (σ := siteStateSetting (R.source src))
      ((siteStateParams (R.source src) (R.params src)).localInvariant fn) fn
    let b := entryChain (σ := R.setting src) ((R.stateParams src).localInvariant fn) fn
    a.1.map (fun x => (x.1, x.2.deps)) = b.1.map (fun x => (x.1, x.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 := by
  unfold entryChain
  apply passDependencies
  intro p mem
  exact localPresence read sites listed (positions p mem)

private theorem leadingBound (ss : List Tree) (start j : Nat)
    (mem : j ∈ leadingInvariants ss start) : j < start + ss.length := by
  induction ss generalizing start with
  | nil => simp [leadingInvariants] at mem
  | cons t ts ih =>
    rw [leadingInvariants] at mem
    split at mem
    · rw [List.length_cons]
      rcases List.mem_cons.mp mem with eq | later
      · omega
      · have lt := ih (start + 1) later
        omega
    · cases mem

/-- A function entry cannot climb out of its outermost block. A join
before the first runnable statement passes no local invariants. -/
theorem entryPosition (fn : SourceFn) (p : SPos) (mem : Passed.invariant p ∈ (entryWith fn).2) :
    ∃ t, (p, t) ∈ statementsOf fn := by
  have leading : ∃ j ∈ leadingInvariants fn.body 0, [j] = p := by
    unfold entryWith resumeAtWith at mem
    rw [resumeCore] at mem
    simp only [blockAt, List.getLast?_nil, List.drop_zero, ite_true] at mem
    cases joined : joinsAt fn.body [] fn.body (firstRunnable fn.body 0) with
    | cons _ _ =>
      simp only [joined] at mem
      cases key : firstRunnable fn.body 0 <;> simp [key, isLoopBody] at mem
    | nil =>
      simp only [joined] at mem
      cases key : firstRunnable fn.body 0 with
      | none => simp [key] at mem
      | some j => simpa [key, isLoopBody] using mem
  obtain ⟨j, seen, rfl⟩ := leading
  have lt : j < fn.body.length := by simpa using leadingBound fn.body 0 j seen
  have found : stmtAt fn.body [j] = some fn.body[j] := by
    rw [stmtAt, List.getElem?_eq_getElem lt]
  exact ⟨_, List.mem_filterMap.mpr ⟨[j], mem_bodyPositions found, by rw [found]; rfl⟩⟩

private theorem entryInside {σ : StateSetting} (sp : SourceStateParams σ)
    (fn : SourceFn) (sig : EntrySig σ) (rows : List (SPt × Into σ SPt)) :
    let first : SPt := { fn := fn.name, pos := [], tag := "entry" }
    let a := entryChain (σ := σ) (sp.localInvariant fn) fn
    (∀ x ∈ ((first, Into.entry sig) :: a.1) ++
      [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)], x ∈ rows) →
    ∀ x ∈ a.1 ++ [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)],
      x ∈ rows ∧ ∀ d ∈ x.2.deps, d ∈ rows.map (·.1) := by
  intro first a part
  have initial : first ∈ rows.map (·.1) := List.mem_map.mpr
    ⟨(first, .entry sig), part _ (List.mem_append_left _ List.mem_cons_self), rfl⟩
  obtain ⟨new, eq, _, _, _, fed⟩ :=
    passChain_facts (σ := σ) fn (sp.localInvariant fn) first "entry" (entryWith fn).2 (first, []) 0 []
  have same : a.1 = new := eq
  have maximal : Maximal (rows.map (·.1)) rows :=
    fun x mem _ => List.mem_map.mpr ⟨x, mem, rfl⟩
  obtain ⟨deps, last⟩ := fed _ _ maximal (fun x mem =>
    part x (List.mem_append_left _ (List.mem_cons_of_mem _ (same ▸ mem)))) initial
  intro x mem
  refine ⟨part x (List.mem_cons_of_mem _ mem), ?_⟩
  rcases List.mem_append.mp mem with inside | finalRow
  · exact deps x (same ▸ inside)
  · rw [List.mem_singleton.mp finalRow]
    intro d dep
    have key : d = a.2.1.1 := List.mem_singleton.mp dep
    rw [key]
    exact last

private theorem entryPart {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (fn : SourceFn) (settled : List (SPt × HeaderInfo))
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) :
    let rows := (buildFn prm sp src fn settled).table
    let a := entryChain (σ := σ) (sp.localInvariant fn) fn
    ∀ x ∈ a.1 ++ [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)],
      x ∈ rows ∧ ∀ d ∈ x.2.deps, d ∈ rows.map (·.1) := by
  intro rows a
  let first : SPt := { fn := fn.name, pos := [], tag := "entry" }
  have part : ∀ x ∈ ((first, Into.entry sig) :: a.1) ++
      [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)], x ∈ rows := by
    intro x mem
    unfold rows
    rw [buildFn_table prm sp src fn settled entry]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)))
  exact entryInside sp fn sig rows part

/-- Discharge the dependency test for every passed entry invariant and
the step into the first machine point in the actual two tables. -/
theorem entryTable {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let c := siteSym (R.params src) (R.source src) fn
    let a := entryChain (σ := siteStateSetting (R.source src))
      ((siteStateParams (R.source src) (R.params src)).localInvariant fn) fn
    ∀ x ∈ a.1 ++ [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)],
      x ∈ c.table ∧ ∀ d ∈ x.2.deps, d ∈ c.table.map (·.1) ∧
        ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps := by
  intro c a x mem
  let sp := siteStateParams (R.source src) (R.params src)
  let b := entryChain (σ := R.setting src) ((R.stateParams src).localInvariant fn) fn
  obtain ⟨sig, atEntry, _⟩ := sites.entry fn listed
  have found : sp.entry fn = some sig := atEntry
  obtain ⟨settled, table, _⟩ := settledFn_built (R.params src) sp (R.source src) (stepBound fn) fn
  change c.table = (buildFn (R.params src) sp (R.source src) fn settled).table at table
  obtain ⟨inTable, deps⟩ := entryPart (R.params src) sp (R.source src) fn settled found x mem
  rw [← table] at inTable deps
  refine ⟨inTable, fun d dep => ⟨deps d dep, ?_⟩⟩
  have equal :
      (a.1 ++ [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)]).map (fun t => (t.1, t.2.deps)) =
      (b.1 ++ [(SPt.of (entryOf fn), Into.step b.2.1.1 b.2.1.2)]).map (fun t => (t.1, t.2.deps)) := by
    have same := entryDependencies read sites listed (entryPosition fn)
    have prefixEq : a.1.map (fun t => (t.1, t.2.deps)) = b.1.map (fun t => (t.1, t.2.deps)) := same.1
    rw [List.map_append, List.map_append, prefixEq]
    have last : a.2.1.1 = b.2.1.1 := same.2.1
    rw [last]
    rfl
  have mapped := List.mem_map_of_mem
    (f := fun t : SPt × Into (siteStateSetting (R.source src)) SPt => (t.1, t.2.deps)) mem
  rw [equal] at mapped
  obtain ⟨⟨q, i⟩, row, eq⟩ := List.mem_map.mp mapped
  have pair : q = x.1 ∧ i.deps = x.2.deps := Prod.mk.inj eq
  obtain ⟨other, _, entry, built, _⟩ := part_built R src read fn listed
  refine ⟨i, ?_, pair.2.symm ▸ dep⟩
  rw [symbolic_table]
  refine List.mem_flatMap.mpr ⟨fn, listed, ?_⟩
  rw [built, ← pair.1]
  exact (entryPart (R.params src) (R.stateParams src) (R.source src) fn other entry (q, i) row).1

/-- Only the live edge, loop and join rows remain to compare. -/
theorem bodyOrder {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      (∀ e ∈ liveEdges prm sp source fn, SPt.of e.dst ∈ core.map (·.1)) ∧
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c := by
  intro prm source sp c compareRows
  obtain ⟨sig, entry, _⟩ := sites.entry fn listed
  have found : sp.entry fn = some sig := entry
  obtain ⟨settled, built, _⟩ := settledFn_built prm sp source (stepBound fn) fn
  change c.table = (buildFn prm sp source fn settled).table at built
  have keys : (c.table.map (·.1)).Nodup := by
    rw [built]
    exact (fn_nodup prm sp source fn settled found).1
  let a := entryChain (σ := siteStateSetting source) (sp.localInvariant fn) fn
  let first : SPt := { fn := fn.name, pos := [], tag := "entry" }
  let starts := ((first, Into.entry sig) :: a.1) ++
    [(SPt.of (entryOf fn), Into.step a.2.1.1 a.2.1.2)]
  let body := fnPointsOnEdges prm sp source fn ++
    ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
    (fnJoined prm sp source fn).map (·.1)
  let core := starts ++ body
  have table : c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) := by
    rw [built, buildFn_table prm sp source fn settled found]
    unfold core starts body a first
    simp only [List.append_assoc]
  obtain ⟨destinations, deps⟩ := compareRows settled core built table
  have included : ∀ x ∈ starts, x ∈ core := fun _ mem => List.mem_append_left _ mem
  have initial : SPt.of (entryOf fn) ∈ core.map (·.1) :=
    List.mem_map.mpr ⟨(_, Into.step a.2.1.1 a.2.1.2),
      included _ (List.mem_append_right _ List.mem_cons_self), rfl⟩
  apply orderWithExits accepts read c core (exitEdges prm sp source fn) table keys rfl
  · intro e he
    have reached : e.src ∈ reachable (entryOf fn) (fnEdges prm sp source fn).2 :=
      List.contains_iff_mem.mp (List.mem_filter.mp he).2
    rcases reachable_from _ _ _ e.src reached with atEntry | ⟨y, hy, mem⟩
    · rw [List.mem_singleton.mp atEntry]
      exact initial
    · obtain ⟨edge, used, same⟩ := List.mem_map.mp mem
      have live : edge ∈ liveEdges prm sp source fn :=
        List.mem_filter.mpr ⟨used, List.contains_iff_mem.mpr (by
          have eq : edge.src = y := congrArg Prod.fst same
          exact eq.symm ▸ hy)⟩
      have dst : edge.dst = e.src := congrArg Prod.snd same
      rw [← dst]
      exact destinations edge live
  · intro x mem
    rcases List.mem_append.mp mem with head | later
    · rcases List.mem_cons.mp head with rfl | rest
      · simp [Into.deps]
      · intro d dep
        exact ⟨(entryInside sp fn sig core included x rest).2 d dep,
          ((entryTable read sites listed x rest).2 d dep).2⟩
    · exact deps x later

private theorem distinctDestination {σ : StateSetting} (xs : List (EdgeChain σ))
    (x : EdgeChain σ) (mem : x ∈ xs) :
    ∃ y ∈ EdgeLayout.distinctChains xs, y ∈ xs ∧ y.1.dst = x.1.dst := by
  let key := fun c : EdgeChain σ => (c.1.dst, c.2.2.1.1)
  cases found : xs.find? (fun c => key c == key x) with
  | none => exact absurd (List.find?_eq_none.mp found x mem) (by simp)
  | some y =>
    have hit := List.find?_some found
    have same : key y = key x := eq_of_beq hit
    refine ⟨y, ?_, List.mem_of_find?_eq_some found, congrArg Prod.fst same⟩
    exact List.mem_filterMap.mpr ⟨key x,
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, mem, rfl⟩), found⟩

private theorem joinPresent {σ : StateSetting} (prm : RowParams) (src : Source) (fn : SourceFn)
    (chains : List (EdgeChain σ)) (q : SourcePt) (x : EdgeChain σ)
    (mem : x ∈ chains) (dst : x.1.dst = q) (plain : x.2.2.2 = none) :
    ∃ r, joinedOf prm src fn chains q = some r := by
  have hit : x ∈ chains.filter (fun (e, _, _, hdr) => e.dst == q && hdr.isNone) := by
    refine List.mem_filter.mpr ⟨mem, ?_⟩
    change (x.1.dst == q && x.2.2.2.isNone) = true
    simp [dst, plain]
  unfold joinedOf
  dsimp only
  generalize chains.filter (fun (e, _, _, hdr) => e.dst == q && hdr.isNone) = ins at hit ⊢
  cases ins with
  | nil => cases hit
  | cons a tail =>
    cases tail with
    | nil => exact ⟨_, rfl⟩
    | cons b rest =>
      have fork : ∃ p, forkOf prm src fn ((a :: b :: rest).map fun (e, _, _, _) => e.src) = some p := by
        unfold forkOf
        dsimp only
        split <;> split <;> exact ⟨_, rfl⟩
      obtain ⟨p, eq⟩ := fork
      simp only [eq]
      exact ⟨_, rfl⟩

/-- A live destination without a header survives predecessor deduplication. -/
theorem liveJoin {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) (later : e.dst ≠ entryOf fn)
    (plain : ∀ other ∈ liveEdges prm sp src fn, other.dst = e.dst → DescribeProof.Formed.headerOf other.passed = none) :
    SPt.of e.dst ∈ (fnJoined prm sp src fn).map (·.1.1) := by
  let walk := chainOf (σ := σ) fn (sp.localInvariant fn)
  have clear : ∀ a ∈ liveEdges prm sp src fn, a.dst = e.dst → (walk a).2.2.2 = none := by
    intro a mem same
    have h := (chain_facts fn (sp.localInvariant fn) a).2.2.1
    rw [plain a mem same] at h
    exact Option.map_eq_none_iff.mp h
  have target : e.dst ∈ joinTargets (entryOf fn) (fnChains prm sp src fn) := by
    refine List.mem_eraseDups.mpr (List.mem_filterMap.mpr
      ⟨walk e, List.mem_map.mpr ⟨e, live, rfl⟩, ?_⟩)
    change (if (walk e).2.2.2.isNone && (walk e).1.dst != entryOf fn then some (walk e).1.dst else none) =
      some e.dst
    have edge : (walk e).1 = e := chainOf_edge _ _ _
    simp [edge, clear e live rfl, later]
  let finish := EdgeLayout.finish (fnReads prm sp src fn)
  have seen : finish (walk e) ∈ (fnChains prm sp src fn).map finish :=
    List.mem_map.mpr ⟨walk e, List.mem_map.mpr ⟨e, live, rfl⟩, rfl⟩
  obtain ⟨y, distinct, inList, same⟩ := distinctDestination _ _ seen
  obtain ⟨a, mem, rfl⟩ := List.mem_map.mp inList
  obtain ⟨other, used, rfl⟩ := List.mem_map.mp mem
  change (chainOf fn (sp.localInvariant fn) other).1.dst =
    (chainOf fn (sp.localInvariant fn) e).1.dst at same
  rw [chainOf_edge, chainOf_edge] at same
  obtain ⟨r, found⟩ := joinPresent prm src fn (fnDistinct prm sp src fn) e.dst _ distinct
    (by change (chainOf fn (sp.localInvariant fn) other).1.dst = _; rw [chainOf_edge, same])
    (clear other used same)
  exact List.mem_map.mpr ⟨r, List.mem_filterMap.mpr ⟨e.dst, target, found⟩,
    joined_key prm src fn _ found⟩

/-- Only loop arrivals need a header record. The destination determines
the header for all edges reaching it. -/
theorem liveDestination {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    (settled : List (SPt × HeaderInfo)) {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn)
    (opened : ∀ q, entryLoop fn.body e.dst.pos e.dst.phase = some q →
      ∃ part, fnHeaderPart prm sp src fn settled q = some part) :
    e.dst = entryOf fn ∨ SPt.of e.dst ∈
      (((fnLoops prm sp src fn).filterMap (fnHeaderPart prm sp src fn settled)).flatMap (·.1) ++
        (fnJoined prm sp src fn).map (·.1)).map (·.1) := by
  by_cases same : e.dst = entryOf fn
  · exact .inl same
  right
  rw [List.map_append]
  cases loop : entryLoop fn.body e.dst.pos e.dst.phase with
  | none =>
    apply List.mem_append_right
    rw [List.map_map]
    apply liveJoin prm sp src fn live same
    intro other used eq
    have head : DescribeProof.Formed.headerOf other.passed =
        entryLoop fn.body other.dst.pos other.dst.phase := (live_arrives prm sp src fn other used).1.headed
    rw [head, eq, loop]
  | some q =>
    have head : DescribeProof.Formed.headerOf e.passed = some q :=
      (live_arrives prm sp src fn e live).1.headed.trans loop
    have listed : q ∈ fnLoops prm sp src fn := by
      refine List.mem_eraseDups.mpr (List.mem_filterMap.mpr
        ⟨chainOf fn (sp.localInvariant fn) e, List.mem_map.mpr ⟨e, live, rfl⟩, ?_⟩)
      exact (chain_facts fn (sp.localInvariant fn) e).2.2.1.trans head
    obtain ⟨part, found⟩ := opened q loop
    obtain ⟨other, used, passed, rest, info, shape⟩ := headerPart_facts prm sp src fn settled found
    have dst := header_dst used live passed head
    apply List.mem_append_left
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨part, List.mem_filterMap.mpr ⟨q, listed, found⟩, ?_⟩
    change SPt.of e.dst ∈ part.1.map (·.1)
    rw [shape, List.map_append, dst]
    exact List.mem_append_right _ List.mem_cons_self

/-- Induct over reachable points using only edges whose sources
are in the final reachable set. -/
private theorem liveKeeps (edges : List (SourcePt × SourcePt)) (P : SourcePt → Prop) :
    ∀ n seen, (∀ x ∈ seen, P x) →
      (∀ edge ∈ edges, edge.1 ∈ reachableGo edges n seen → P edge.1 → P edge.2) →
      ∀ x ∈ reachableGo edges n seen, P x
  | 0, _, start, _ => start
  | n + 1, seen, start, step => by
    simp only [reachableGo] at step ⊢
    split
    · exact start
    · rename_i moving
      simp only [moving] at step
      refine liveKeeps edges P n _ ?_ step
      intro x mem
      rcases List.mem_append.mp mem with old | new
      · exact start x old
      obtain ⟨y, prior, edge⟩ := reachable_more new
      exact step (y, x) edge (reachable_seen edges n _ y (List.mem_append_left _ prior)) (start y prior)

/-- Even a back edge witnesses a reachable initial entrance. -/
theorem liveOwn {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) {q : SPos}
    (loop : entryLoop fn.body e.dst.pos e.dst.phase = some q) :
    ∃ first ∈ liveEdges prm sp src fn, entersOwn first q = true ∧
      DescribeProof.Formed.headerOf first.passed = some q := by
  have kind : prodAt fn.body q = some "loop_stmt" ∨ prodAt fn.body q = some "for_stmt" := by
    rcases entryLoop_cases loop with h | h | ⟨_, _, h, _⟩
    · exact .inr h.1
    · exact .inl h.1
    · exact .inl h
  apply Classical.byContradiction
  intro absent
  let outside := fun pt : SourcePt => ¬ Inside q pt.pos pt.phase
  have keep : ∀ a ∈ liveEdges prm sp src fn, outside a.src → outside a.dst := by
    intro a used before after
    have other : DescribeProof.Formed.headerOf a.passed ≠ some q ∨ entersOwn a q = false := by
      by_cases passes : DescribeProof.Formed.headerOf a.passed = some q
      · exact .inr (Bool.eq_false_iff.mpr fun own => absent ⟨a, used, own, passes⟩)
      · exact .inl passes
    have plain := (edge_at prm sp src fn (live_edge used).1).2.2.1
    have shape := walk_shape (e := a) (x := SPt.of a.src) plain (.inl rfl)
    have within := (inside_source (x := SPt.of a.src) kind used after other (.inl rfl)).inside shape.2.2.2.1
    rw [shape.2.1, shape.2.2.1] at within
    exact before within
  have all : ∀ x ∈ reachable (entryOf fn) (fnEdges prm sp src fn).2, outside x := by
    refine liveKeeps _ outside _ _ ?_ ?_
    · intro x mem
      rw [List.mem_singleton.mp mem]
      exact entry_not_inside (f := fn) (loop_odd kind)
    · intro pair mem seen
      obtain ⟨a, listed, rfl⟩ := List.mem_map.mp mem
      exact keep a (List.mem_filter.mpr ⟨listed, List.contains_iff_mem.mpr seen⟩)
  have before := all e.src (List.contains_iff_mem.mp (List.mem_filter.mp live).2)
  exact keep e live before (header_inside live ((live_arrives prm sp src fn e live).1.headed.trans loop))

/-- The phase-zero counted edge is emitted only for a singleton binder. -/
private theorem counterName {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pt : SourcePt} {e : SymEdge σ}
    (he : e ∈ symEdgesOf prm sp src fn pt) (zero : pt.phase = 0) {s0 : Tree}
    (stands : stmtAt fn.body pt.pos = some s0) (prod : s0.stmt.prod = "for_stmt") :
    ∃ x, bindsIn s0.stmt 0 = [x] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at zero stands
  subst ph
  unfold symEdgesOf at he
  dsimp only at he
  rw [stands] at he
  have moved : statementMove? prm src fn.name (scopeAt fn pos) s0.stmt = none :=
    statementMove_none (by simp [partMove?, endedOwners, rowExprs, prod]) prm src fn.name
  have test : testKind? s0.stmt = none := by
    simp [testKind?, valueForm?, prod]
  have listed : listStage? prm src fn.name s0.stmt 0 = none := by
    simp [listStage?, stagedList?, prod]
  simp only [listed, moved] at he
  simp only [stmtEdges, early0, test, prod, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b x found one
    exact ⟨x, one⟩
  · cases he

/-- Each reachable loop has a header record for every settlement. -/
theorem liveHeader {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn) {q : SPos}
    (loop : entryLoop fn.body e.dst.pos e.dst.phase = some q) (settled : List (SPt × HeaderInfo)) :
    ∃ part, fnHeaderPart prm sp src fn settled q = some part := by
  obtain ⟨first, mem, own, head⟩ := liveOwn prm sp src fn live loop
  have opens : ∀ dst, ∃ o, Kernel.headerOf prm sp src fn q dst (liveEdges prm sp src fn) = some o := by
    intro dst
    have kind : prodAt fn.body q = some "loop_stmt" ∨ prodAt fn.body q = some "for_stmt" := by
      rcases entryLoop_cases loop with h | h | ⟨_, _, h, _⟩
      · exact .inr h.1
      · exact .inl h.1
      · exact .inl h
    unfold prodAt at kind
    rcases kind with ordinary | counted
    · obtain ⟨s0, at', prod⟩ := Option.map_eq_some_iff.mp ordinary
      simp [Kernel.headerOf, at', prod]
    · obtain ⟨s0, at', prod⟩ := Option.map_eq_some_iff.mp counted
      have here := (edge_at prm sp src fn (live_edge mem).1).1
      simp only [entersOwn, Bool.and_eq_true, beq_iff_eq] at own
      obtain ⟨x, binds⟩ := counterName here own.2 (by rw [own.1]; exact at') prod
      simp [Kernel.headerOf, at', prod, binds]
  let test : EdgeChain σ → Bool := fun (a, _, _, hdr) => entersOwn a q && (hdr.map (·.1)) == some q
  have hit : test (chainOf fn (sp.localInvariant fn) first) = true := by
    change (entersOwn (chainOf fn (sp.localInvariant fn) first).1 q &&
      ((chainOf fn (sp.localInvariant fn) first).2.2.2.map (·.1)) == some q) = true
    rw [chainOf_edge, (chain_facts fn (sp.localInvariant fn) first).2.2.1, own, head]
    simp
  cases found : (fnChains prm sp src fn).find? test with
  | none =>
    have absent := List.find?_eq_none.mp found _ (List.mem_map.mpr ⟨first, mem, rfl⟩)
    simp [hit] at absent
  | some c =>
    have ok := List.find?_some found
    obtain ⟨a, vs, entering, hdr⟩ := c
    cases hdr with
    | none => simp [test] at ok
    | some pair =>
      obtain ⟨pos, rest⟩ := pair
      obtain ⟨o, opened⟩ := opens a.dst
      unfold fnHeaderPart headerPartOf
      dsimp only
      unfold test at found
      rw [found]
      simp [opened]

#print axioms liveHeader

#print axioms liveOwn

#print axioms liveDestination

private theorem destinationKey {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (fn : SourceFn)
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) (settled : List (SPt × HeaderInfo))
    (core : List (SPt × Into σ SPt))
    (table : (buildFn prm sp src fn settled).table =
      core ++ ((exitEdges prm sp src fn).filterMap SymEdge.exitPoints).flatMap (·.1))
    {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn)
    (opened : ∀ q, entryLoop fn.body e.dst.pos e.dst.phase = some q →
      ∃ part, fnHeaderPart prm sp src fn settled q = some part) :
    SPt.of e.dst ∈ core.map (·.1) := by
  have shape := List.append_cancel_right
    (table.symm.trans (buildFn_table prm sp src fn settled entry))
  rw [shape]
  rcases liveDestination prm sp src fn settled live opened with first | inside
  · rw [first]
    simp only [List.map_append]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))
  · rw [List.map_append] at inside
    rw [List.map_append, List.map_append]
    rcases List.mem_append.mp inside with head | joined
    · exact List.mem_append_left _ (List.mem_append_right _ head)
    · exact List.mem_append_right _ joined

/-- Reachable machine points occur before the exit rows, even for a back edge. -/
theorem reachableKey {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) (settled : List (SPt × HeaderInfo))
    (core : List (SPt × Into σ SPt))
    (table : (buildFn prm sp src fn settled).table =
      core ++ ((exitEdges prm sp src fn).filterMap SymEdge.exitPoints).flatMap (·.1))
    {pt : SourcePt} (seen : pt ∈ reachable (entryOf fn) (fnEdges prm sp src fn).2) :
    SPt.of pt ∈ core.map (·.1) := by
  rcases reachable_from _ _ _ pt seen with initial | ⟨y, prior, pair⟩
  · rw [List.mem_singleton.mp initial]
    have shape := List.append_cancel_right
      (table.symm.trans (buildFn_table prm sp src fn settled entry))
    rw [shape]
    simp only [List.map_append]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self)))
  · obtain ⟨e, used, eq⟩ := List.mem_map.mp pair
    have origin : e.src = y := congrArg Prod.fst eq
    have dest : e.dst = pt := congrArg Prod.snd eq
    have live : e ∈ liveEdges prm sp src fn :=
      List.mem_filter.mpr ⟨used, List.contains_iff_mem.mpr (origin.symm ▸ prior)⟩
    rw [← dest]
    exact destinationKey prm sp src fn entry settled core table live
      (fun _ loop => liveHeader prm sp src fn live loop settled)

/-- Call continuation dependencies are local even before comparing the two readings. -/
theorem continuationKeys {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn)
    {sig : EntrySig σ} (entry : sp.entry fn = some sig) (settled : List (SPt × HeaderInfo))
    (core : List (SPt × Into σ SPt))
    (table : (buildFn prm sp src fn settled).table =
      core ++ ((exitEdges prm sp src fn).filterMap SymEdge.exitPoints).flatMap (·.1))
    {x : SPt × Into σ SPt} (mem : x ∈ fnPointsOnEdges prm sp src fn)
    {p before info after} (call : x.2 = .continuation p before info after) :
    ∀ d ∈ x.2.deps, d ∈ core.map (·.1) := by
  rcases edge_row entry mem with ⟨e, live, _, pre, callee, post, shape⟩ |
      ⟨_, _, _, _, shape⟩ | ⟨_, _, _, shape⟩
  · rw [shape]
    intro d dep
    have key : d = SPt.of e.src := List.mem_singleton.mp dep
    rw [key]
    exact reachableKey prm sp src fn entry settled core table (pt := e.src)
      (List.contains_iff_mem.mp (List.mem_filter.mp live).2)
  · rw [shape] at call
    cases call
  · rw [shape] at call
    cases call

#print axioms reachableKey
#print axioms continuationKeys

private theorem callRow {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (fn : SourceFn) {e : SymEdge σ} (live : e ∈ liveEdges prm sp src fn)
    (yes : e.call.isSome = true) :
    ∃ i, (e.callPoint, i) ∈ fnPointsOnEdges prm sp src fn ∧ SPt.of e.src ∈ i.deps := by
  cases called : e.call with
  | none => simp [called] at yes
  | some c =>
    let inv := sp.localInvariant fn
    obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf fn inv e =
        (e, passChain fn inv (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
          [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
      ⟨_, _, by unfold chainOf; rw [called]⟩
    let i := Into.continuation (SPt.of e.src) e.acts c.info after
    obtain ⟨new, rows, _⟩ := passChain_facts fn inv (SPt.of e.src) s!"edge {e.k}" e.passed
      (e.callPoint, leaves) 0 [(e.callPoint, i)]
    refine ⟨i, List.mem_filterMap.mpr ⟨(e.callPoint, i), ?_, rfl⟩, List.mem_cons_self⟩
    refine List.mem_flatMap.mpr ⟨chainOf fn inv e, List.mem_map.mpr ⟨e, live, rfl⟩, ?_⟩
    rw [shape]
    change (e.callPoint, i) ∈ (passChain fn inv (SPt.of e.src) s!"edge {e.k}"
      (e.callPoint, leaves) e.passed 0 [(e.callPoint, i)]).1
    rw [rows]
    exact List.mem_append_left _ List.mem_cons_self

/-- A matching live call suffices even if the invariant reads after the call differ. -/
theorem continuationTable {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        (∀ e ∈ liveEdges prm sp source fn, e.call.isSome = true → e.callPoint = x.1 →
          ∃ b ∈ liveEdges prm (R.stateParams src) source fn,
            b.src = e.src ∧ b.k = e.k ∧ b.call.isSome = true) →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps := by
  intro prm source sp settled core table x mem p before info after call matched d dep
  obtain ⟨sig, entry, _⟩ := sites.entry fn listed
  have found : sp.entry fn = some sig := entry
  refine ⟨continuationKeys prm sp source fn found settled core table mem call d dep, ?_⟩
  obtain ⟨e, live, raw⟩ := continuation_origin found mem call
  have origin : e.call.isSome = true ∧ e.callPoint = x.1 ∧ d = SPt.of e.src := by
    unfold chainOf at raw
    cases called : e.call with
    | none =>
      rw [called] at raw
      rcases chain_kinds fn (sp.localInvariant fn) _ _ _ _ _ _ x raw with empty | ⟨_, _, _, _, inv⟩
      · cases empty
      · rw [call] at inv
        cases inv
    | some c =>
      rw [called] at raw
      rcases chain_kinds fn (sp.localInvariant fn) _ _ _ _ _ _ x raw with first | ⟨_, _, _, _, inv⟩
      · rw [List.mem_singleton.mp first] at dep ⊢
        exact ⟨rfl, rfl, List.mem_singleton.mp dep⟩
      · rw [call] at inv
        cases inv
  obtain ⟨b, used, same, ordinal, yes⟩ := matched e live origin.1 origin.2.1
  obtain ⟨i, row, uses⟩ := callRow prm (R.stateParams src) source fn used yes
  have point : b.callPoint = x.1 := by
    rw [← origin.2.1]
    simp only [SymEdge.callPoint, same, ordinal]
  obtain ⟨other, _, first, built, _⟩ := part_built R src read fn listed
  refine ⟨i, ?_, by rw [origin.2.2, ← same]; exact uses⟩
  rw [symbolic_table]
  refine List.mem_flatMap.mpr ⟨fn, listed, ?_⟩
  rw [built, buildFn_table _ _ _ _ other first, ← point]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ row)))

#print axioms continuationTable

private theorem plainEdge {σ τ : StateSetting} {fn : SourceFn} {pt : SourcePt} {k : Nat}
    {next : Option Arrival} {xs : List (Act σ)} (ys : List (Act τ)) {a : SymEdge σ}
    (mem : a ∈ mkEdge fn pt [] k next xs none []) :
    ∃ b ∈ mkEdge fn pt [] k next ys none [], b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed := by
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, listed, rfl⟩ := List.mem_map.mp mem
  exact ⟨_, List.mem_map.mpr ⟨((pos, phase), passed), listed, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem plainBranch {σ τ : StateSetting} {fn : SourceFn} {pt : SourcePt}
    {go stop : Option Arrival} {xs zs : List (Act σ)} (ys ws : List (Act τ)) {a : SymEdge σ}
    (mem : a ∈ mkEdge fn pt [] 0 go xs none [] ++ mkEdge fn pt [] 1 stop zs none []) :
    ∃ b ∈ mkEdge fn pt [] 0 go ys none [] ++ mkEdge fn pt [] 1 stop ws none [], b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed := by
  rcases List.mem_append.mp mem with inside | outside
  · obtain ⟨b, used, same⟩ := plainEdge ys inside
    exact ⟨b, List.mem_append_left _ used, same⟩
  · obtain ⟨b, used, same⟩ := plainEdge ws outside
    exact ⟨b, List.mem_append_right _ used, same⟩

/-- Both guard alternatives and the counted update keep their actual destinations and passes. -/
theorem counterRows {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn) {bound : List (String × Owned)}
    (reads : StateReading src prm right bound) (pt : SourcePt) {s : Tree}
    (atRow : stmtAt fn.body pt.pos = some s) (kind : s.stmt.prod = "for_stmt")
    (phase : pt.phase = 2 ∨ pt.phase = 3)
    {a : SymEdge σ} (mem : a ∈ symEdgesOf prm left src fn pt) :
    ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at atRow phase
  have moved : statementMove? prm src fn.name (scopeAt fn pos) s.stmt = none :=
    statementMove_none (by simp [partMove?, endedOwners, rowExprs, kind]) prm src fn.name
  have test : testKind? s.stmt = none := by simp [testKind?, valueForm?, kind]
  have listed : listStage? prm src fn.name s.stmt ph = none := by simp [listStage?, stagedList?, kind]
  simp only [symEdgesOf, atRow, listed, moved] at mem ⊢
  rcases phase with rfl | rfl
  · have early : (leavePhase 0 ≤ 2) = False := eq_false (by decide)
    simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at mem ⊢
    split at mem
    · exact plainBranch _ _ mem
    · cases mem
  · have early : (leavePhase 0 ≤ 3) = False := eq_false (by decide)
    simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at mem ⊢
    split at mem
    · rename_i x ty binds lit
      rw [binds, reads.step]
      exact plainEdge _ mem
    · cases mem

#print axioms counterRows

/-- Loop entry, empty-body return, jumps and invariant rows use only source control. -/
theorem controlRows {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn) (pt : SourcePt) {s : Tree}
    (atRow : stmtAt fn.body pt.pos = some s)
    (control : (s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
      ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
      (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0))
    {a : SymEdge σ} (mem : a ∈ symEdgesOf prm left src fn pt) :
    ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at atRow control
  have quiet : statementMove? prm src fn.name (scopeAt fn pos) s.stmt = none ∧ testKind? s.stmt = none ∧
      listStage? prm src fn.name s.stmt ph = none := by
    rcases control with ⟨kind, _⟩ | ⟨kind | kind, _⟩ | ⟨kind, _⟩ <;>
      simp [statementMove?, partMove?, endedOwners, rowExprs, testKind?, valueForm?, listStage?, stagedList?, kind]
  have early : (leavePhase 0 ≤ ph) = False := by
    rcases control with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> exact eq_false (by decide)
  simp only [symEdgesOf, atRow, quiet.1, quiet.2.2] at mem ⊢
  simp only [stmtEdges, early, quiet.2.1, Option.getD_none, ↓reduceIte] at mem ⊢
  rcases control with ⟨kind, rfl | rfl⟩ | ⟨kind | kind, rfl | rfl⟩ | ⟨kind, rfl⟩
  all_goals simp only [kind] at mem ⊢
  all_goals first
    | exact plainEdge _ mem
    | (cases loop : enclosingLoop fn.body pos (labelOf s.stmt.kids) with
       | none => rw [loop] at mem; cases mem
       | some q =>
         rw [loop] at mem
         first
           | exact plainEdge _ mem
           | (by_cases counted : ((stmtAt fn.body q).map (·.stmt.prod) == some "for_stmt") = true <;>
               simp only [counted, ↓reduceIte] at mem ⊢ <;> exact plainEdge _ mem))

#print axioms controlRows

/-- At a point reached in the accepted reading there is an ordinary row edge. -/
theorem acceptedRows {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {pt : SourcePt}
    (named : pt.fn = fn.name) (caller : pt.caller = none)
    (seen : pt ∈ reachable (entryOf fn) (fnEdges (R.params src) (R.stateParams src) (R.source src) fn).2) :
    ∃ b, b ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn pt := by
  obtain ⟨st, state⟩ := entered_stated R src accepts (m := pt) (by
    rcases reachable_from _ _ _ pt seen with initial | ⟨y, prior, pair⟩
    · exact .inl (List.mem_map.mpr ⟨fn, listed, (List.mem_singleton.mp initial).symm⟩)
    obtain ⟨e, used, eq⟩ := List.mem_map.mp pair
    have origin : e.src = y := congrArg Prod.fst eq
    have dest : e.dst = pt := congrArg Prod.snd eq
    have live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn :=
      List.mem_filter.mpr ⟨used, List.contains_iff_mem.mpr (origin.symm ▸ prior)⟩
    obtain ⟨settled, _, entry, _, arrivals⟩ := part_built R src reads fn listed
    obtain ⟨a, ha, shape⟩ := buildFn_arrivals _ _ _ fn settled entry e live
    refine .inr (List.mem_map.mpr ⟨a, ?_, by rw [shape]; exact dest⟩)
    rw [symbolic_arrivals]
    exact List.mem_flatMap.mpr ⟨fn, listed, arrivals ▸ ha⟩)
  obtain ⟨g, hg, name, _, _, e, used, here⟩ := point_edge accepts reads caller state
  have same := same_of_nodup_map reads.functionKeys g hg fn listed (name.symm.trans named)
  subst g
  have mem : e ∈ (fnPoints fn).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn) := by
    rcases used with h | h <;>
      · have raw := (List.mem_filter.mp h).1
        rw [fnEdges_eq] at raw
        exact (List.mem_filter.mp raw).1
  have own := (edge_at _ _ _ fn mem).1
  rw [here] at own
  exact ⟨e, own⟩

#print axioms acceptedRows

private theorem countedStart {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (fn : SourceFn) (pt : SourcePt) {s : Tree}
    (atRow : stmtAt fn.body pt.pos = some s) (kind : s.stmt.prod = "for_stmt")
    (phase : pt.phase = 0) {a : SymEdge σ} (mem : a ∈ symEdgesOf prm sp src fn pt) :
    let next := throughCompletion fn.body pt.pos pt.phase ((pt.pos, 2), [.header pt.pos])
    a.exit.isSome = false ∧ a.src = pt ∧
      a.dst = { fn := pt.fn, pos := next.1.1, phase := next.1.2 } ∧ a.k = 0 ∧
      a.call.isSome = false ∧ a.passed = next.2 := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at atRow phase
  subst ph
  have moved : statementMove? prm src fn.name (scopeAt fn pos) s.stmt = none :=
    statementMove_none (by simp [partMove?, endedOwners, rowExprs, kind]) prm src fn.name
  have test : testKind? s.stmt = none := by simp [testKind?, valueForm?, kind]
  have listed : listStage? prm src fn.name s.stmt 0 = none := by simp [listStage?, stagedList?, kind]
  simp only [symEdgesOf, atRow, listed, moved] at mem
  simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte] at mem
  repeat' split at mem
  all_goals first
    | (cases mem; done)
    | (obtain ⟨⟨⟨p, n⟩, rest⟩, hit, rfl⟩ := List.mem_map.mp mem
       have eq : ((p, n), rest) = throughCompletion fn.body pos 0 ((pos, 2), [.header pos]) :=
         List.mem_singleton.mp hit
       dsimp only
       rw [← eq]
       exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Counted entry has the same destination even with different endpoint actions. -/
theorem counterEntry {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {pt : SourcePt}
    (named : pt.fn = fn.name) (caller : pt.caller = none)
    (seen : pt ∈ reachable (entryOf fn) (fnEdges (R.params src) (R.stateParams src) (R.source src) fn).2)
    {s : Tree} (atRow : stmtAt fn.body pt.pos = some s) (kind : s.stmt.prod = "for_stmt")
    (phase : pt.phase = 0) {σ : StateSetting} (left : SourceStateParams σ)
    {a : SymEdge σ} (mem : a ∈ symEdgesOf (R.params src) left (R.source src) fn pt) :
    ∃ b ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn pt, b.exit.isSome = false ∧
      b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed := by
  obtain ⟨b, used⟩ := acceptedRows accepts reads listed named caller seen
  obtain ⟨_, sa, da, ka, ca, pa⟩ := countedStart _ _ _ _ _ atRow kind phase mem
  obtain ⟨exit, sb, db, kb, cb, pb⟩ := countedStart _ _ _ _ _ atRow kind phase used
  exact ⟨b, used, exit, sb.trans sa.symm, db.trans da.symm, kb.trans ka.symm,
    cb.trans ca.symm, pb.trans pa.symm⟩

#print axioms counterEntry

private theorem liveBy {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn)
    (P : SymEdge σ → SymEdge τ → Prop)
    (rows : ∀ pt ∈ fnPoints fn, pt ∈ reachable (entryOf fn) (fnEdges prm right src fn).2 →
      ∀ a ∈ symEdgesOf prm left src fn pt, a.exit.isSome = false →
      ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
        b.src = a.src ∧ b.dst = a.dst ∧ P a b)
    {e : SymEdge σ} (live : e ∈ liveEdges prm left src fn) :
    ∃ b ∈ liveEdges prm right src fn,
      b.src = e.src ∧ b.dst = e.dst ∧ P e b := by
  let seen := fun pt => (reachable (entryOf fn) (fnEdges prm right src fn).2).contains pt = true
  have transfer : ∀ a ∈ (fnEdges prm left src fn).2, seen a.src →
      ∃ b ∈ liveEdges prm right src fn,
        b.src = a.src ∧ b.dst = a.dst ∧ P a b := by
    intro a mem reached
    rw [fnEdges_eq] at mem
    obtain ⟨listed, stays⟩ := List.mem_filter.mp mem
    obtain ⟨pt, point, atRow⟩ := List.mem_flatMap.mp listed
    have origin : a.src = pt := ((symEdges_fine prm left src).2.1 a atRow).1
    have here : seen pt := by rw [← origin]; exact reached
    obtain ⟨b, present, keep, same, rest⟩ :=
      rows pt point (List.contains_iff_mem.mp here) a atRow (by simpa using stays)
    refine ⟨b, List.mem_filter.mpr ⟨?_, ?_⟩, same, rest⟩
    · rw [fnEdges_eq]
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨pt, point, present⟩, by simp [keep]⟩
    · change seen b.src
      rw [same]
      exact reached
  have preserved : ∀ pt ∈ reachable (entryOf fn) (fnEdges prm left src fn).2, seen pt := by
    refine reachable_keeps _ seen ?_ _ _ ?_
    · intro pair mem reached
      obtain ⟨a, listed, rfl⟩ := List.mem_map.mp mem
      obtain ⟨b, used, _, dest, _⟩ := transfer a listed reached
      exact DescribeProof.SiteResume.reached_point prm right src fn (.inr ⟨b, used, dest⟩)
    · intro pt mem
      exact DescribeProof.SiteResume.reached_point prm right src fn (.inl (List.mem_singleton.mp mem))
  obtain ⟨mem, reached⟩ := List.mem_filter.mp live
  exact transfer e mem (preserved e.src (List.contains_iff_mem.mp reached))

/-- The induction supplies an ordinary edge at every remaining row and handles loop control. -/
theorem acceptedTransfer {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} (listed : fn ∈ (R.source src).fns) {σ : StateSetting} (left : SourceStateParams σ) :
    let prm := R.params src
    let source := R.source src
    let right := R.stateParams src
    (∀ pt ∈ fnPoints fn, ∀ s, stmtAt fn.body pt.pos = some s →
      ¬ (s.stmt.prod = "for_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 2 ∨ pt.phase = 3)) →
      ¬ ((s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
        ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
        (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0)) →
      ∀ ordinary ∈ symEdgesOf prm right source fn pt,
      ∀ a ∈ symEdgesOf prm left source fn pt, a.exit.isSome = false →
        ∃ b ∈ symEdgesOf prm right source fn pt, b.exit.isSome = false ∧
          b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed) →
    ∀ e ∈ liveEdges prm left source fn, ∃ b ∈ liveEdges prm right source fn,
      b.src = e.src ∧ b.dst = e.dst ∧ b.k = e.k ∧ b.call.isSome = e.call.isSome ∧ b.passed = e.passed := by
  intro prm source right rows e live
  refine liveBy prm left right source fn
    (fun a b => b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed) ?_ live
  intro pt point reached a mem stays
  have names : pt.fn = fn.name ∧ pt.caller = none := by
    obtain ⟨pos, _, phases⟩ := List.mem_flatMap.mp point
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp phases
    exact ⟨rfl, rfl⟩
  cases atRow : stmtAt fn.body pt.pos with
  | none => simp [symEdgesOf, atRow] at mem
  | some s =>
    by_cases counted : s.stmt.prod = "for_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 2 ∨ pt.phase = 3)
    · rcases counted with ⟨kind, initial | later⟩
      · exact counterEntry accepts reads listed names.1 names.2 reached atRow kind initial left mem
      · exact counterRows prm left right source fn reads pt atRow kind later mem
    by_cases control : (s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
        ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
        (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0)
    · exact controlRows prm left right source fn pt atRow control mem
    obtain ⟨b, present⟩ := acceptedRows accepts reads listed names.1 names.2 reached
    exact rows pt point s atRow counted control b present a mem stays

#print axioms acceptedTransfer

/-- Transfer reachability using only non-exit edges at the listed source points. -/
theorem liveTransfer {σ τ : StateSetting} (prm : RowParams) (left : SourceStateParams σ) (right : SourceStateParams τ)
    (src : Source) (fn : SourceFn)
    (rows : ∀ pt ∈ fnPoints fn, ∀ a ∈ symEdgesOf prm left src fn pt, a.exit.isSome = false →
      ∃ b ∈ symEdgesOf prm right src fn pt, b.exit.isSome = false ∧
        b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome)
    {e : SymEdge σ} (live : e ∈ liveEdges prm left src fn) :
    ∃ b ∈ liveEdges prm right src fn,
      b.src = e.src ∧ b.dst = e.dst ∧ b.k = e.k ∧ b.call.isSome = e.call.isSome := by
  exact liveBy prm left right src fn (fun a b => b.k = a.k ∧ b.call.isSome = a.call.isSome)
    (fun pt point _ => rows pt point) live

#print axioms liveTransfer

/-- Compare continuation dependencies from source rows before reachability filtering. -/
theorem continuationFromRows {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    (∀ pt ∈ fnPoints fn, ∀ a ∈ symEdgesOf prm sp source fn pt, a.exit.isSome = false →
      ∃ b ∈ symEdgesOf prm (R.stateParams src) source fn pt, b.exit.isSome = false ∧
        b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome) →
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps := by
  intro prm source sp rows settled core table x mem p before info after call
  apply continuationTable read sites listed settled core table x mem p before info after call
  intro e live called _
  obtain ⟨b, used, same, _, ordinal, yes⟩ :=
    liveTransfer prm sp (R.stateParams src) source fn rows live
  exact ⟨b, used, same, ordinal, yes.trans called⟩

#print axioms continuationFromRows

/-- Compare continuation dependencies from source rows outside loop control. -/
theorem acceptedContinuation {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let right := R.stateParams src
    (∀ pt ∈ fnPoints fn, ∀ s, stmtAt fn.body pt.pos = some s →
      ¬ (s.stmt.prod = "for_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 2 ∨ pt.phase = 3)) →
      ¬ ((s.stmt.prod = "loop_stmt" ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∨
        ((s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt") ∧ (pt.phase = 0 ∨ pt.phase = 13)) ∨
        (s.stmt.prod = "invariant_stmt" ∧ pt.phase = 0)) →
      ∀ ordinary ∈ symEdgesOf prm right source fn pt,
      ∀ a ∈ symEdgesOf prm sp source fn pt, a.exit.isSome = false →
        ∃ b ∈ symEdgesOf prm right source fn pt, b.exit.isSome = false ∧
          b.src = a.src ∧ b.dst = a.dst ∧ b.k = a.k ∧ b.call.isSome = a.call.isSome ∧ b.passed = a.passed) →
    ∀ (settled : List (SPt × HeaderInfo)) (core : List (SPt × Into (siteStateSetting source) SPt)),
      (buildFn prm sp source fn settled).table =
        core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn, ∀ p before info after,
        x.2 = .continuation p before info after →
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps := by
  intro prm source sp right rows settled core table x mem p before info after call
  apply continuationTable read sites listed settled core table x mem p before info after call
  intro e live called _
  obtain ⟨b, used, same, _, ordinal, yes, _⟩ := acceptedTransfer accepts read listed sp rows e live
  exact ⟨b, used, same, ordinal, yes.trans called⟩

#print axioms acceptedContinuation

/-- Compare the invariant walk after a reached header at the actual destination phase. -/
theorem headerDependencies {R : Reader} {src : SourceProgram} (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns)
    {σ : StateSetting} (sp : SourceStateParams σ) {e : SymEdge σ}
    (live : e ∈ liveEdges (R.params src) sp (R.source src) fn) {q : SPos}
    (head : DescribeProof.Formed.headerOf e.passed = some q) :
    let source := R.source src
    let H : SPt := { fn := fn.name, pos := q, tag := "header" }
    let a := passChain (σ := siteStateSetting source) fn
      ((siteStateParams source (R.params src)).localInvariant fn) H "header" (H, []) (headerTail e.passed) 0 []
    let b := passChain (σ := R.setting src) fn
      ((R.stateParams src).localInvariant fn) H "header" (H, []) (bodyStart fn.body q e.dst.phase) 0 []
    a.1.map (fun t => (t.1, t.2.deps)) = b.1.map (fun t => (t.1, t.2.deps)) ∧
      a.2.1.1 = b.2.1.1 ∧ a.2.2 = b.2.2 := by
  have good := (live_arrives _ _ _ _ _ live).1
  have suffix : headerTail e.passed = bodyStart fn.body q e.dst.phase := good.suffix q head
  have loop : entryLoop fn.body e.dst.pos e.dst.phase = some q := good.headed.symm.trans head
  have kind : prodAt fn.body q = some "loop_stmt" ∨ prodAt fn.body q = some "for_stmt" := by
    rcases entryLoop_cases loop with h | h | ⟨_, _, h, _⟩
    · exact .inr h.1
    · exact .inl h.1
    · exact .inl h
  have odd := loop_odd kind
  rw [suffix]
  apply passDependencies
  intro p mem
  apply localPresence read sites listed
  unfold bodyStart at mem
  split at mem
  · cases mem
  · obtain ⟨j, leading, eq⟩ := List.mem_map.mp mem
    have pos : q ++ [0] ++ [j] = p := Passed.invariant.inj eq
    subst p
    cases block : blockAt fn.body (q ++ [0]) with
    | none => simp [block, leadingInvariants] at leading
    | some ss =>
      have lt : j < ss.length := by simpa [block] using leadingBound _ 0 j leading
      have found : stmtAt fn.body (q ++ [0] ++ [j]) = some ss[j] := by
        rw [stmtAt_snoc _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          block, Option.bind_some, List.getElem?_eq_getElem lt]
      exact ⟨_, List.mem_filterMap.mpr ⟨_, mem_bodyPositions found, by rw [found]; rfl⟩⟩

#print axioms headerDependencies

/-- Only loop records and internal dependencies are supplied. -/
theorem liveOrder {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      (∀ e ∈ liveEdges prm sp source fn, ∀ q, entryLoop fn.body e.dst.pos e.dst.phase = some q →
        ∃ part, fnHeaderPart prm sp source fn settled q = some part) ∧
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c := by
  intro prm source sp c compareRows
  apply bodyOrder accepts read sites listed
  intro settled core built table
  obtain ⟨opened, deps⟩ := compareRows settled core built table
  refine ⟨?_, deps⟩
  intro e live
  obtain ⟨sig, entry, _⟩ := sites.entry fn listed
  have found : sp.entry fn = some sig := entry
  exact destinationKey prm sp source fn found settled core (built.symm.trans table) live (opened e live)

/-- Only internal dependencies are supplied. -/
theorem internalOrder {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (read : R.Reads src)
    {bound : List (String × Owned)} {fn : SourceFn}
    (sites : SiteReads (R.source src) (R.params src) bound) (listed : fn ∈ (R.source src).fns) :
    let prm := R.params src
    let source := R.source src
    let sp := siteStateParams source prm
    let c := siteSym prm source fn
    (∀ settled (core : List (SPt × Into (siteStateSetting source) SPt)),
      c.table = (buildFn prm sp source fn settled).table →
      c.table = core ++ ((exitEdges prm sp source fn).filterMap SymEdge.exitPoints).flatMap (·.1) →
      ∀ x ∈ fnPointsOnEdges prm sp source fn ++
        ((fnLoops prm sp source fn).filterMap (fnHeaderPart prm sp source fn settled)).flatMap (·.1) ++
        (fnJoined prm sp source fn).map (·.1),
        ∀ d ∈ x.2.deps, d ∈ core.map (·.1) ∧
          ∃ i, (x.1, i) ∈ (R.symbolic src).table ∧ d ∈ i.deps) →
    SymCode.Ordered c := by
  intro prm source sp c compareRows
  apply liveOrder accepts read sites listed
  intro settled core built table
  exact ⟨fun e live q loop => liveHeader prm sp source fn live loop settled,
    compareRows settled core built table⟩

#print axioms internalOrder

#print axioms liveOrder

#print axioms liveJoin

#print axioms bodyOrder

#print axioms entryTable

#print axioms entryPosition
#print axioms passDependencies
#print axioms entryDependencies

#print axioms acceptedOrder

#print axioms siteOrdered

end Kernel.SiteSteps

namespace Kernel.MemberEntry

private theorem lookupEdit {α : Type} (edit : SPt → α → α)
    {xs : List (SPt × α)} {q : SPt} {i : α} (found : xs.lookup q = some i) :
    (xs.map fun (p, a) => (p, edit p a)).lookup q = some (edit q i) := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    obtain ⟨p, a⟩ := x
    by_cases h : q = p
    · subst p
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      subst i
      simp
    · simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr h] at found ⊢
      exact ih found

private theorem omitted {α : Type} (q : SPt) (xs : List (SPt × α)) :
    (xs.filter (·.1 != q)).lookup q = none := by
  simp
  intro a _ _ ne
  exact Ne.symm ne

variable {src : Source} {fn : String} {c : SrcCode (siteStateSetting src)} {m : SoloMember}

/-- Keep the original invariant indices at this layer. A later layer
numbers its survivors again. -/
theorem layerLookup {q : SPt} {i : Into (siteStateSetting src) SPt}
    (found : (m.code fn c).table.lookup q = some i) :
    let base := m.code fn c
    let dropped := match innerInvariants fn m base with
      | 0 => []
      | n => undrawn src fn m base (n+1) []
    (enterAlone src fn c m).table.lookup q = some (match i with
      | .header e acts h => .header e acts { h with invariants :=
          (h.invariants.zipIdx.filter fun x => !dropped.contains (q, x.2)).map (·.1) }
      | _ => i) := by
  let base := m.code fn c
  have without (lost : List (SPt × Nat)) :
      (base.without lost).table.lookup q = some (match i with
        | .header e acts h => .header e acts { h with invariants :=
            (h.invariants.zipIdx.filter fun x => !lost.contains (q, x.2)).map (·.1) }
        | _ => i) := by
    cases lost with
    | nil =>
      cases i <;> simp [SrcCode.without, base, found]
      have keep (l : List (HeaderInvariant × Nat)) : l.filter (fun _ => true) = l := by
        induction l <;> simp_all only [List.filter_cons, List.filter_nil, ite_true]
      rw [keep, List.zipIdx_map_fst]
    | cons x xs =>
      have edited := lookupEdit (fun p (a : Into (siteStateSetting src) SPt) => match a with
        | .header e acts h => .header e acts { h with invariants :=
            (h.invariants.zipIdx.filter fun v => !(x::xs).contains (p, v.2)).map (·.1) }
        | _ => a) found
      cases i <;> refine Eq.trans ?_ edited <;> apply congrArg (List.lookup q) <;>
        apply List.map_congr_left <;> rintro ⟨_, a⟩ _ <;> cases a <;> rfl
  dsimp only
  unfold enterAlone
  dsimp only
  cases innerInvariants fn m (m.code fn c) with
  | zero => exact without []
  | succ n => exact without _

private theorem nexts :
    (enterAlone src fn c m).nexts = (m.code fn c).nexts := by
  unfold enterAlone
  dsimp only
  split
  · rfl
  · unfold SrcCode.without
    split <;> rfl

variable {prm : RowParams} {f : SourceFn} {outer : List SoloMember} {p first : SPos}

theorem statementEntry {i : Into (siteStateSetting src) SPt} (later : first ≠ p)
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p } = some i) :
    (soloCode prm src f (outer ++ [.statement first p])).table.lookup { fn := f.name, pos := p } =
      some (.step { fn := f.name, pos := first } []) := by
  let q : SPt := { fn := f.name, pos := p }
  let e : SPt := { fn := f.name, pos := first }
  have step : ((SoloMember.statement first p).code f.name (soloCode prm src f outer)).table.lookup q =
      some (.step e []) := by
    simp only [SoloMember.code, beq_eq_false_iff_ne.mpr later, Bool.false_eq_true, ite_false]
    have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => if t == q then .step e [] else a) found
    simpa only [q, beq_self_eq_true, ite_true] using edited
  rw [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact layerLookup step

theorem iterationEntry {e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p, tag := "header" } =
      some (.header e acts h)) :
    let c := soloCode prm src f (outer ++ [.iteration p])
    let q : SPt := { fn := f.name, pos := p, tag := "header" }
    c.table.lookup q = some (.header e acts { h with writes := [], summaries := [], invariants := [] }) ∧
      c.nexts.lookup q = none := by
  let q : SPt := { fn := f.name, pos := p, tag := "header" }
  have step : ((SoloMember.iteration p).code f.name (soloCode prm src f outer)).table.lookup q =
      some (.header e acts { h with writes := [], summaries := [], invariants := [] }) := by
    have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => match a with
      | .header x ys z => if t == q then .header x ys { z with writes := [], summaries := [], invariants := [] }
          else a
      | _ => a) found
    simp only [SoloMember.code]
    simp only [q, beq_self_eq_true, ite_true] at edited
    refine Eq.trans ?_ edited
    apply congrArg (List.lookup q)
    apply List.map_congr_left
    rintro ⟨x, i⟩ _
    cases i <;> rfl
  dsimp only
  rw [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil, nexts]
  exact ⟨layerLookup step, omitted q (soloCode prm src f outer).nexts⟩

#print axioms statementEntry
#print axioms iterationEntry

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A point selected after the last enterAlone uses the products of
that very code. Aliases and joins participate in the lookup too. -/
theorem scaledHistory {src : Source} {code : SrcCode (siteStateSetting src)}
    {st : State (siteStateSetting src)} {place : PlaceKind} {n : Nat}
    {goal : Stated} {steps : List ProofUse}
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (derived : siteDerivationFor src code st (.holds place n goal (some steps)) = true) :
    (∃ made, (productHistory st, made) ∈ (siteProducts src code).get) ∧
    ∀ made, (productHistory st, made) ∈ (siteProducts src code).get →
      derivesWith src made st (.holds place n goal (some steps)) = true := by
  let obligation := Obligation.holds place n goal (some steps)
  let paths := (siteProducts src code).get.filter fun x => x.1 == productHistory st
  change (if steps.any (fun | .scaled .. => true | _ => false) then
    !paths.isEmpty && paths.all (fun x => derivesWith src x.2 st obligation)
    else siteDerives src st obligation) = true at derived
  split at derived
  case isFalse absent => exact False.elim (absent scaled)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at derived
  obtain ⟨nonempty,all⟩ := derived
  constructor
  · obtain ⟨⟨key,made⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨listed,same⟩ := List.mem_filter.mp mem
    have eq : key = productHistory st := beq_iff_eq.mp same
    subst key
    exact ⟨made, listed⟩
  · intro made listed
    exact List.all_eq_true.mp all (productHistory st,made) (List.mem_filter.mpr ⟨listed,beq_self_eq_true _⟩)

private theorem selectionDerivation {src : Source} (code : SrcCode (siteStateSetting src))
    (st : SiteState src) (place : PlaceKind) (n : Nat) :
    siteDerivationFor src code st ∘ ScopedRead.obligation place n =
      siteDerives src st ∘ ScopedRead.obligation place n := by
  funext r
  simp only [Function.comp_apply, ScopedRead.obligation]
  cases r.binders <;> rfl

theorem unscaledGoal {src : Source} (code : SrcCode (siteStateSetting src)) (st : SiteState src)
    (inv : LocalInvariant) {steps : List ProofUse}
    (plain : steps.any (fun | .scaled .. => true | _ => false) = false) :
    siteDerivationFor src code st (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) =
      siteDerives src st (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) := by
  unfold siteDerivationFor
  dsimp only
  split
  · rename_i scaled
    exact False.elim (Bool.false_ne_true (plain.symm.trans scaled))
  · rfl

/-- The selections and the clause are both judged at this cut. A certificate
without a scaled step uses the site's step scope with no named products. -/
theorem unscaledTransfer {src : Source} (code : SrcCode (siteStateSetting src)) (st : SiteState src)
    (inv : LocalInvariant) (site : String) {steps : List ProofUse} (cert : inv.certificate = some steps)
    (plain : steps.any (fun | .scaled .. => true | _ => false) = false) :
    State.localInvariant (siteDerivationFor src code) st inv site =
      State.localInvariant (siteDerives src) st inv site := by
  simp only [State.localInvariant, owedAtInvariant, List.all_append, List.all_map, List.all_cons,
    List.all_nil, selectionDerivation, cert, unscaledGoal code st inv plain]

/-- When a transfer admits its invariant, every matching history must
discharge its scaled certificate, including the one of the actual run. -/
theorem scaledTransfer {src : Source} {code : SrcCode (siteStateSetting src)} {st : SiteState src}
    {inv : LocalInvariant} {steps : List ProofUse} (cert : inv.certificate = some steps)
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (accepted : (owedAtInvariant inv).all (siteDerivationFor src code st) = true) :
    (∃ made, (productHistory st, made) ∈ (siteProducts src code).get) ∧
    ∀ made, (productHistory st, made) ∈ (siteProducts src code).get →
      derivesWith src made st (.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps)) = true := by
  apply scaledHistory scaled
  exact List.all_eq_true.mp accepted _ (by simp [owedAtInvariant, cert])

#print axioms unscaledTransfer
#print axioms unscaledGoal
#print axioms scaledTransfer
#print axioms scaledHistory

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

variable {code : Started SiteCode} {env : Env} {Q : Type} {J : Judges Q}
  {views : SourcePt → SiteView Q} {ms : Nat → Machine SourcePt} {p i j : Nat}
  {t : Strand SourcePt} {f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {z y : StrandId} {l : MemberKey}
  (run : RunTo code env ms p) (layers : Layers code env J views ms p j y) (lt : j < p)
  (L : MemberLaunch code env ms p i t f es cs q z l) (earlier : i ≤ j) (below : z <+: y)

include run layers lt L earlier below

/-- The earlier member is still recorded at the inner birth. Uniqueness
on this run identifies the frame whose permission the layer supplies. -/
theorem layerPermission : (views f.point).permits J = true := by
  have mem := members_of_reaches (run.started L.begins.lt)
    (run.reaches (Nat.succ_le_succ earlier) lt) L.begins.listed
  obtain ⟨_, _, _, _, _, _, _, other, _, ok, _⟩ := layers z l mem L.begins.taken below
  rw [(L.same run other).2.2.1] at ok
  exact ok

/-- For a statement check the actual entry count before using the
indexed judgment. Each iteration instead has the loop's common view. -/
theorem layerJudgment (formed : SitesFormed code.code) (read : ViewsHaveTheirMembers code.code J views) :
    J.obligations ((views f.point).member l.index) = .proved ∧
    J.obligations ((viewsAt code views (ms p) l.origin l.site).member l.index) = .proved := by
  have ok := layerPermission run layers lt L earlier below
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨s, here, ⟨_, _, entries⟩, _, _⟩ := SiteCode.launch_row (c := code.code) row
  have view := (read f.point s here).1
  have fits : (views f.point).fitsLaunch true es.length = true := by
    unfold SourceSite.HasView at view
    cases form : s.form with
    | run =>
      obtain ⟨_, _, _, sound⟩ := formed s (List.mem_of_find?_eq_some here)
      simp only [form] at view entries sound
      obtain ⟨items, eq, length⟩ := view
      have two := sound.1
      have count : es.length = s.count := by
        rw [mapM_ok_length entries]
        simp [SourceSite.positions]
      have more : s.count ≠ 1 := by omega
      rw [eq]
      simp [SiteView.fitsLaunch, length, count, more]
    | loop | certified =>
      simp only [form] at view
      obtain ⟨_, eq⟩ := view
      rw [eq]
      rfl
  have free := (views f.point).unbarred J fits ok L.index
  simp [Member.barred] at free
  rw [L.origin, L.count, launch_view (views := views) run L.site L.begins.begins.step L.begins.lt]
  exact ⟨free.2, free.2⟩

#print axioms layerPermission
#print axioms layerJudgment

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

variable {src : Source} {fn : String} {p : SPos} {c : SrcCode (siteStateSetting src)}
  {e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}

private theorem editHeader (m : SoloMember)
    (found : c.table.lookup {fn, pos := p, tag := "header"} = some (.header e acts h)) :
    ∃ z, (m.code fn c).table.lookup {fn, pos := p, tag := "header"} = some (.header e acts z) ∧
      z.name = h.name ∧ z.counted = h.counted ∧ z.invariants.Sublist h.invariants := by
  let pt : SPt := {fn, pos := p, tag := "header"}
  cases m with
  | statement first here =>
    refine ⟨h, ?_, rfl, rfl, List.Sublist.refl _⟩
    by_cases same : first = here
    · simpa only [SoloMember.code, same, beq_self_eq_true, ite_true] using found
    · let q : SPt := {fn, pos := here}
      have ne : pt ≠ q := by
        intro eq
        have tags := congrArg SPt.tag eq
        exact (by decide : ("header" : String) ≠ "") tags
      have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) =>
        if t == q then .step {fn, pos := first} [] else a) found
      have diff : ({fn, pos := p, tag := "header"} : SPt) ≠ q := ne
      rw [beq_eq_false_iff_ne.mpr diff] at edited
      simpa only [SoloMember.code, beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ite_false] using edited
  | iteration path =>
    let q : SPt := {fn, pos := path, tag := "header"}
    let z := if pt == q then {h with writes := [], summaries := [], invariants := []} else h
    refine ⟨z, ?_, ?_⟩
    · have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => match a with
        | .header x ys b => if t == q then .header x ys {b with writes := [], summaries := [], invariants := []}
            else a
        | _ => a) found
      have eq : ((SoloMember.iteration path).code fn c).table.lookup pt =
          some (if pt == q then .header e acts {h with writes := [], summaries := [], invariants := []}
            else .header e acts h) := by
        refine Eq.trans ?_ edited
        apply congrArg (List.lookup pt)
        apply List.map_congr_left
        rintro ⟨x, i⟩ _
        cases i <;> rfl
      change ((SoloMember.iteration path).code fn c).table.lookup pt = some (.header e acts z)
      rw [eq]
      unfold z
      split <;> rfl
    · unfold z
      split
      · exact ⟨rfl, rfl, List.nil_sublist _⟩
      · exact ⟨rfl, rfl, List.Sublist.refl _⟩

/-- Each removal uses indices in the previous list. Surviving clauses
therefore retain their order even when different layers drop duplicates. -/
private theorem throughHeaders (outer : List SoloMember)
    (found : c.table.lookup {fn, pos := p, tag := "header"} = some (.header e acts h)) :
    ∃ z, (outer.foldl (enterAlone src fn) c).table.lookup {fn, pos := p, tag := "header"} =
      some (.header e acts z) ∧ z.name = h.name ∧ z.counted = h.counted ∧
      z.invariants.Sublist h.invariants := by
  induction outer generalizing c h with
  | nil => exact ⟨h, found, rfl, rfl, List.Sublist.refl _⟩
  | cons m rest ih =>
    obtain ⟨z, edited, name, count, old⟩ := editHeader m found
    have step := layerLookup (src := src) (fn := fn) (m := m) (c := c) edited
    dsimp only at step
    obtain ⟨after, lookup, same, kept, sub⟩ := ih step
    refine ⟨after, lookup, same.trans name, kept.trans count, sub.trans (List.Sublist.trans ?_ old)⟩
    have keep : (z.invariants.zipIdx.map Prod.fst).Sublist z.invariants := by
      rw [List.zipIdx_map_fst]
      exact List.Sublist.refl _
    exact (List.Sublist.map _ List.filter_sublist).trans keep

/-- The indexed child receives the source binder. The symbolic entry
keeps the original header's counter after all enclosing edits. -/
theorem launchedHeader {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn}
    (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (header : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h)) :
    ∃ pi, posInfo fn site.first = some pi ∧
    (∃ v : Int, (es[k.index]'L.index).2 =
      (loopBinder pi.stmt site.first, Held.owned (.int 64 false v)) ::
        ((loopMember site.fn fn g.point.inside g.act site.first pi (g.point.refs.map (·.1))).inputs ++
          g.point.refs)) ∧
    let pt : SPt := {fn := fn.name, pos := site.first, tag := "header"}
    let read := soloCode code.code.base.params code.code.base.source fn
    (∃ before, (read site.outer).table.lookup pt = some (.header e acts before) ∧
      before.counted = h.counted ∧ before.invariants.Sublist h.invariants) ∧
    (read (site.outer ++ [.iteration site.first])).table.lookup pt =
      some (.header e acts {h with writes := [], summaries := [], invariants := []}) ∧
    (read (site.outer ++ [.iteration site.first])).nexts.lookup pt = none := by
  obtain ⟨actual, here, ⟨body, source, made⟩, _, _⟩ := sourceLaunchRow L
  have siteEq := Option.some.inj (here.symm.trans atSite)
  subst actual
  have fnEq := Option.some.inj (source.symm.trans found)
  subst body
  have inputs : ∃ pi, posInfo fn site.first = some pi ∧
      ∃ v : Int, (es[k.index]'L.index).2 =
        (loopBinder pi.stmt site.first, Held.owned (.int 64 false v)) ::
          ((loopMember site.fn fn g.point.inside g.act site.first pi (g.point.refs.map (·.1))).inputs ++
            g.point.refs) := by
    cases form : site.form with
    | run => exact (loop form).elim
    | loop | certified =>
      rw [form] at made
      obtain ⟨pi, info, all⟩ := made
      exact ⟨pi, info, all _ (List.getElem_mem L.index)⟩
  obtain ⟨pi, info, args⟩ := inputs
  refine ⟨pi, info, args, ?_⟩
  obtain ⟨before, outer, name, count, sub⟩ := throughHeaders site.outer header
  have entered := iterationEntry (src := code.code.base.source) (prm := code.code.base.params)
    (f := fn) (outer := site.outer) (p := site.first) outer
  have clean : {before with writes := [], summaries := [], invariants := []} =
      {h with writes := [], summaries := [], invariants := []} := by
    cases before
    cases h
    dsimp only at name count
    cases name
    cases count
    rfl
  refine ⟨⟨before, outer, count, sub⟩, ?_, entered.2⟩
  rw [← clean]
  exact entered.1

#print axioms launchedHeader

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof ReadProgram

/-- Use the permission of this actual ancestor at its recorded launch.
The key retains the source root and write classification. It does not
identify a physical offset or assert that the access has executed. -/
theorem layerSource {given : ReadProgram.Given} {src : SourceProgram} {r : Parallel}
    (read : readParallel given src = .ok r) (complete : r.unread = [])
    {code : Started SiteCode} (same : code.code = r.code)
    {env : Env} {ms : Nat → Machine SourcePt} {p i j : Nat}
    {t : Strand SourcePt} {f : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {z y : StrandId} {l : MemberKey}
    (run : RunTo code env ms p) (layers : Layers code env r.judges r.views ms p j y) (lt : j < p)
    (L : MemberLaunch code env ms p i t f es cs q z l) (earlier : i ≤ j) (below : z <+: y) :
    ∃ s fn m, ∃ xs : List (ReadProgram.MemberAccess (Loc Ty)),
      Indexed r.code f.point s l.index fn m ∧ (context r.code s fn m).proved = true ∧
      r.accesses s l.index = some xs ∧
      ∀ a ∈ xs, ∃ b ∈ ((viewsAt code r.views (ms p) l.origin l.site).member l.index).accesses,
        nodeKey r.calls fn.name a = some (viewKey b) ∧
        (a.foot.use.writes = true →
          ∃ pos ∈ m.positions fn, b ∈ (context r.code s fn m).statementAccesses pos) := by
  have ok := layerPermission run layers lt L earlier below
  obtain ⟨s, fn, m, idx, _, ready, branch⟩ := ReadProgram.atLaunch read complete same L ok
  obtain ⟨xs, keys, extra, got, mapped, perm, _⟩ := indexedAccesses read complete idx
  refine ⟨s, fn, m, xs, idx, ?_, got, ?_⟩
  · simp only [MemberCtx.proved, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨ready, branch⟩
  intro a mem
  obtain ⟨key, listed, atKey⟩ := (mapM_some_each mapped).2 a mem
  have inView := perm.mem_iff.mp (List.mem_append_left extra (List.mem_append_left _ listed))
  obtain ⟨b, here, rfl⟩ := List.mem_map.mp inView
  rw [L.origin, L.count, launch_view (views := r.views) run L.site L.begins.begins.step L.begins.lt]
  refine ⟨b, here, atKey, ?_⟩
  intro write
  apply idx.writeAt here
  unfold nodeKey at atKey
  obtain ⟨part, _, rest⟩ := Option.bind_eq_some_iff.mp atKey
  obtain ⟨pt, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  have sameWrite : a.foot.use.writes = b.use.writes :=
    congrArg AccessKey.writes (Option.some.inj eq)
  exact sameWrite.symm.trans write

#print axioms layerSource

end Kernel.MemberEntry
