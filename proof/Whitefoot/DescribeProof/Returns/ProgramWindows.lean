module

public import Whitefoot.DescribeProof.Returns.TableOperation
public import Whitefoot.ReadProgram.Boundaries
public import Whitefoot.ReadProgram.WindowProof

/-! # Operation and write evidence at the program reader -/

@[expose] public section


namespace Kernel.ReadProgram

open DescribeProof.Returns WindowRecords

theorem chapterInput_comparison (g : Given) (src : SourceProgram) (prm : RowParams) :
    let b := builtOf g src
    let I := chapterInput b (outerOf b) prm
    WindowSlotsFixed I.chapterSetting ∧ RecordRows I.chapterSetting ∧ WindowResultsShaped I.chapterSetting ∧
      WindowComparisonLaw I.chapterSetting (ChapterOperands I) := by
  intro _ I
  exact ⟨chapter_window_slots I, chapterInput_records g src prm, (chapter_comparison I).shapes, chapter_comparison I⟩

/-- The same lookup identifies both the region's declaration and
whether a window selector is evaluated at a table call. -/
theorem chapterInput_suppliedRegion {g : Given} {src : SourceProgram} (prm : RowParams)
    {fn x : String} {r : RowRegion} {a : Prelude.Application} {s : Prelude.Specialization}
    (found : (outerOf (builtOf g src)).app? fn = some (a, s)) :
    let b := builtOf g src
    let σ := (chapterInput b (outerOf b) prm).chapterSetting
    (x, r) ∈ σ.rowWrites fn → SuppliedRegion (σ.rowOp fn) r := by
  intro b _ listed
  obtain ⟨outside, _, z, built, same⟩ := suppliedApplication found
  -- State both lookups at the bound name, which is what the goal reads.
  have source : b.callable? fn = none := outside
  have lookup : (outerOf b).app? fn = some (a, s) := found
  change (x, r) ∈ rowRegions b (outerOf b) .writes fn at listed
  simp only [rowRegions, source, lookup, same] at listed
  change SuppliedRegion (((outerOf b).app? fn).bind fun (app, spec) =>
    operationOf b.relationInput.cells app spec) r
  rw [lookup]
  change SuppliedRegion (operationOf b.relationInput.cells a s) r
  refine specialized_regions (read := regionOf b.inv) built ⟨fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩ ?_ listed
  intro refs row
  have nonempty : (windowParams s).isEmpty = false := by
    unfold windowParams
    rw [same]
    exact refs
  have window : (windowRow? a s).isSome = true := by
    have eq : windowRow? a s = windowRows.find? (·.op.spelling == a.name) :=
      ite_eq_right (by rw [nonempty]; exact Bool.false_ne_true)
    rw [eq]
    exact row
  simp [operationOf, window]

/-- Invert the program's supplied signature before using the caller's
parameter equality. The declared context and range modes come from one lookup. -/
theorem suppliedSignature_parts {σ : StateSetting} {toTy : MT → Option σ.Ty}
    {a : Prelude.Application} {s : Prelude.Specialization} {sig : EntrySig σ}
    (read : suppliedSignature σ toTy a s = some sig) :
    ∃ d, suppliedOf σ toTy a s = some d ∧ sig.ctx = d.ctx ∧
      sig.params = (s.fn.boundary.params.zip d.ctx.params).map
        (fun (p, x, t) => (x, t, p.mode != .owned)) ∧
      sig.ranges = s.fn.boundary.params.filterMap constructionRangeBinding := by
  obtain ⟨d, declared, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  exact ⟨d, declared, rfl, rfl, rfl⟩

/-- The two readers agree on the supplied declaration even when the
function name in the specialization has been replaced by an instance id. -/
theorem supplied_context {b : Built} {o : Outer} {fn : String} {I : ChapterInput}
    {prm : RowParams} {sig : EntrySig I.chapterSetting} {ty : MT} {written : List MT}
    {d : DeclaredFn I.chapterSetting} (outside : b.callable? fn = none)
    (decl : declarationOf? b o I.chapterSetting some fn = some (sig, ty, written))
    (state : (stateParams b o prm I).declared fn = some d) :
    ∃ a s, o.app? fn = some (a, s) ∧ suppliedSignature I.chapterSetting some a s = some sig ∧
      suppliedOf I.chapterSetting some a s = some d ∧ sig.ctx = d.ctx := by
  change (match b.callable? fn with
    | some c => declaredOf b o I.chapterSetting some c
    | none => (o.app? fn).bind fun (a, s) => suppliedOf I.chapterSetting some a s) = some d at state
  simp only [outside] at state
  obtain ⟨⟨a, s⟩, found, read⟩ := Option.bind_eq_some_iff.mp state
  simp only [declarationOf?, outside] at decl
  obtain ⟨pair, lookup, rest⟩ := Option.bind_eq_some_iff.mp decl
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨entry, signed, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_, same, context, _⟩ := suppliedSignature_parts signed
  obtain rfl := Option.some.inj (same.symm.trans read)
  exact ⟨a, s, found, signed, read, context⟩

/-- A selected operation fixes the application used for the signature,
the state declaration and the reference positions, even for a bound call. -/
theorem selected_application (g : Given) (src : SourceProgram) (prm : RowParams)
    (fn op : String) :
    let b := builtOf g src
    let o := outerOf b
    let I := chapterInput b o prm
    let σ := I.chapterSetting
    ∀ (sig : EntrySig σ) (ty : MT) (written : List MT) (d : DeclaredFn σ),
      σ.rowOp fn = some op →
      declarationOf? b o σ some fn = some (sig, ty, written) →
      (stateParams b o prm I).declared fn = some d →
      ∃ a s, o.app? fn = some (a, s) ∧
        operationOf b.relationInput.cells a s = some op ∧
        σ.rowRefs fn = referenceOrdinals s ∧
        suppliedOf σ some a s = some d ∧ sig.ctx = d.ctx ∧
        sig.params = (s.fn.boundary.params.zip d.ctx.params).map
          (fun (p, x, t) => (x, t, p.mode != .owned)) ∧
        sig.ranges = s.fn.boundary.params.filterMap constructionRangeBinding := by
  intro b o I σ sig ty written d selected decl state
  change (o.app? fn).bind (fun (a, s) => operationOf b.relationInput.cells a s) = some op at selected
  obtain ⟨⟨a, s⟩, found, read⟩ := Option.bind_eq_some_iff.mp selected
  have outside := (suppliedApplication (g := g) (src := src) found).1
  obtain ⟨a', s', lookup, signed, declared, context⟩ :=
    supplied_context (b := b) (o := o) (I := I) (prm := prm) outside decl state
  obtain ⟨ha, hs⟩ := Prod.mk.inj (Option.some.inj (lookup.symm.trans found))
  subst a' s'
  obtain ⟨d', supplied, _, params, ranges⟩ := suppliedSignature_parts signed
  obtain rfl := Option.some.inj (supplied.symm.trans declared)
  refine ⟨_, _, found, read, ?_, supplied, context, params, ranges⟩
  change ((o.app? fn).map fun x => windowParams x.2).getD [] = referenceOrdinals s
  rw [found]
  rfl

/-- The exact form of `SuppliedTables.operations` at the program reader. -/
theorem chapterInput_operation (g : Given) (src : SourceProgram) (prm : RowParams) (fn op : String) :
    let b := builtOf g src
    let o := outerOf b
    let I := chapterInput b o prm
    let σ := I.chapterSetting
    ∀ (sig : EntrySig σ) (ty : MT) (written : List MT), σ.rowOp fn = some op →
      declarationOf? b o σ some fn = some (sig, ty, written) → SuppliedOperation σ fn op sig := by
  intro b o I σ sig ty written selected decl
  change (o.app? fn).bind (fun (a, s) => operationOf b.relationInput.cells a s) = some op at selected
  obtain ⟨⟨a, s⟩, found, read⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨outside, ⟨i, key⟩, z, built, same⟩ := suppliedApplication (g := g) (src := src) found
  have callable : b.callable? fn = none := outside
  simp only [declarationOf?, callable] at decl
  obtain ⟨pair, lookup, rest⟩ := Option.bind_eq_some_iff.mp decl
  obtain rfl := Option.some.inj (lookup.symm.trans found)
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨entry, signed, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨d, declared, _, params, ranges⟩ := suppliedSignature_parts signed
  refine supplied_operation (application := a) (app := s) key built same read ?_ declared params ranges
  change ((o.app? fn).map fun x => windowParams x.2).getD [] = referenceOrdinals s
  rw [found]
  rfl

#print axioms chapterInput_operation
#print axioms selected_application
#print axioms supplied_context
#print axioms chapterInput_comparison
#print axioms chapterInput_suppliedRegion

end Kernel.ReadProgram
