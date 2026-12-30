import Whitefoot.DescribeProof.Returns.WindowDeclaration
import Whitefoot.DescribeProof.Returns.WholeAgreement
import Whitefoot.Prelude.Storage

/-! # Reference parameters in a construction application -/

namespace Kernel.DescribeProof.Returns

open Prelude

private def constructionName (name : String) : Bool :=
  ["box_new", "array_filled", "slots_new", "ring_new", "slots_from_array", "slots_into_array",
    "box_array_filled", "box_segments_filled", "box_slots_new", "box_ring_new", "box_paged_new",
    "paged_page_len"].contains name

private theorem construction_name {tc : TypeCells Ty} {name : String} {ts : List Ty}
    {cs : List CArg} {result : Ty} {run : List Held → Row Unit}
    (found : construction tc name ts cs result = some run) : constructionName name = true := by
  unfold construction at found
  split at found <;> first | contradiction | decide +kernel

/-- In PRE-1 the lengths of box_segments_filled are a run even before
substitution. No construction takes a reference to a single place. -/
private theorem construction_headers : (Prelude.functions.all fun f =>
    !constructionName f.name || f.header.params.all fun p =>
      p.kind != "&" || (elabTy f.scope none default p.ty).toOption.any fun
        | .run .. => true
        | _ => false) = true := by
  decide +kernel

private theorem construction_modes {name : String} {ts : List Ty} {cs : List CArg}
    {inv : Inventory} {ctx : List Bound} {app : Specialization}
    (built : specializationOf name ts cs inv ctx = some app)
    (kind : constructionName name = true) :
    ∀ p ∈ app.fn.boundary.params, p.mode ≠ .owned → p.mode = .rangeRef := by
  unfold specializationOf function? at built
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp built
  have named : f.name = name := by simpa using List.find?_some found
  have modes := List.all_eq_true.mp construction_headers f (List.mem_of_find?_eq_some found)
  rw [named, kind] at modes
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, read, built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  intro p member ref
  obtain ⟨x, hx, input⟩ := (ExitProof.mapM_mem _ _ _ read).2 p member
  obtain ⟨t, typed, eq⟩ := Option.bind_eq_some_iff.mp input
  cases Option.some.inj eq
  have mode := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp modes).resolve_left (by decide)) x hx
  by_cases actual : x.kind = "&"
  · simp only [actual, bne_self_eq_false, Bool.false_or] at mode
    obtain ⟨u, hu, run⟩ := (Option.any_eq_true _ _).mp mode
    obtain ⟨v, hv, substTy⟩ := Option.bind_eq_some_iff.mp typed
    have same := Option.some.inj (hu.symm.trans hv)
    subst v
    cases Option.some.inj substTy
    cases u <;> first | contradiction | simp [actual, Ty.subst]
  · simp [actual] at ref

/-- The parameter projection of the concrete reader's appliedRanges. -/
def constructionRangeBinding (p : BoundaryParam Ty) : Option (String × RangeMode) :=
  match p.mode, p.type with
  | .rangeRef, .run false _ => some (p.name, .contiguous)
  | .rangeRef, _ | .ref, .named (.prelude "Entries") _ _ _ => some (p.name, .run)
  | _, _ => none

private theorem range_binding {p : BoundaryParam Ty} (mode : p.mode = .rangeRef) :
    ∃ m, constructionRangeBinding p = some (p.name, m) := by
  unfold constructionRangeBinding
  rw [mode]
  cases p.type <;> first | exact ⟨_, rfl⟩ | rename_i flag el; cases flag <;> exact ⟨_, rfl⟩

/-- Apply the range lookup used by the supplied signature to the
same boundary and parameter order as the declaration. -/
theorem construction_ranges {σ : StateSetting} {info : CallInfo σ} {sig : EntrySig σ}
    {name : String} {ts : List Ty} {cs : List CArg} {tc : TypeCells Ty} {result : Ty}
    {run : List Held → Row Unit} {inv : Inventory} {ctx : List Bound} {app : Specialization}
    (built : specializationOf name ts cs inv ctx = some app)
    (found : construction tc name ts cs result = some run)
    (entered : info.sig.params = sig.params)
    (positions : info.ctx.params.zipIdx.filterMap (fun p =>
      if (σ.referent p.1.2).isSome then some (p.1.1, p.2) else none) = referenceOrdinals app)
    (ranges : sig.ranges = app.fn.boundary.params.filterMap constructionRangeBinding) :
    ∀ x ty, (x, ty, true) ∈ sig.params → ∃ mode, sig.ranges.lookup x = some mode := by
  intro x ty mem
  rw [← entered] at mem
  change (x, ty, true) ∈ info.ctx.params.map (fun (n, t) => (n, t, (σ.referent t).isSome)) at mem
  obtain ⟨⟨y, t⟩, member, eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨nameEq, typeEq, isRef⟩ := eq
  subst x ty
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp member
  have ordinal : (y, i) ∈ referenceOrdinals app := by
    rw [← positions]
    exact List.mem_filterMap.mpr ⟨((y, t), i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp [isRef]⟩
  obtain ⟨⟨p, j⟩, index, hit⟩ := List.mem_filterMap.mp ordinal
  have hp := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp index)
  have ref : p.mode ≠ .owned := by intro owned; simp [owned] at hit
  have mode := construction_modes built (construction_name found) p hp ref
  have named : p.name = y := by simpa [mode] using congrArg (Option.map Prod.fst) hit
  rw [ranges, ← named]
  apply Option.isSome_iff_exists.mp
  obtain ⟨m, hitMode⟩ := range_binding mode
  exact ExitProof.lookup_isSome_of_mem (b := m) (List.mem_filterMap.mpr ⟨p, hp, hitMode⟩)

/-- Specialize the construction case at the entry of the supplied
execution. The construction lookup is at the prelude spelling, while
the caller uses the instance identifier as its operation. -/
theorem supplied_construction {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {next n : Machine SourcePt} {s : StrandId} {y under : Strand SourcePt} {f k : Frame SourcePt}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    {a b : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {name op : String} {ts : List Ty} {cs : List CArg} {tc : TypeCells Ty} {result : Ty}
    {run : List Held → Row Unit} {inv : Inventory} {ctx : List Bound} {app : Specialization}
    {toTy : MT → Option (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    (actual : SuppliedRuns (R := R) src env start next s y f n s under k info.callee sig ty written)
    (selected : (R.setting src).rowOp info.callee = some op)
    (outside : windowRows.find? (·.op.spelling == op) = none)
    (built : specializationOf name ts cs inv ctx = some app)
    (found : construction tc name ts cs result = some run)
    (declared : ({ app with fn := { app.fn with name } } : Specialization).declared
      (R.setting src) toTy = some d)
    (signature : sig.params = (app.fn.boundary.params.zip d.ctx.params).map
      fun (p, x, t) => (x, t, p.mode != .owned))
    (ranges : sig.ranges = app.fn.boundary.params.filterMap constructionRangeBinding)
    (entered : info.sig.params = sig.params)
    (stores : TableStores (R.setting src) a.store next.store params (R.enteredWith src sig next s f))
    (call : TableInputs (R.setting src) st info v a.store params)
    (bounds : ∀ j t, (j, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll (R.setting src) v st) = true →
      t.src.within (R.setting src) (v.place t.src.root)
        (t.src.projection.bind (contentIn (evalAll (R.setting src) v st)))
        (contentIn (evalAll (R.setting src) v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll (R.setting src) v st) t.before) = true) :
    rowAgrees (R.setting src) st info v a b params = true := by
  have ordinals := declared_ordinals (info := info) (app := { app with fn := { app.fn with name } })
    declared signature entered
  have modes := construction_ranges (info := info) built found entered ordinals ranges
  exact construction_agreement selected outside actual.meets modes stores call bounds

end Kernel.DescribeProof.Returns
