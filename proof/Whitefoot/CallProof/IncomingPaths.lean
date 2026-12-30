import Whitefoot.CallProof.Incoming
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.DescribeStatements.SuppliedOperands

/-! # From the operands to the actual entry roots and back -/

namespace Kernel.CallProof.Incoming

open DescribeProof.EntryArguments DescribeProof.EntryRows

variable {T K P C : Type} {r : Realization T P} {m n : Machine P} {g : Frame P}
  {gn : String} {k : Nat} {site : CallSite} {act : ActId} {t : CallTarget}
  {passed xs : List (String × Held)} {values : List Held} {store : Store}

/-- Read back the whole value, including any selector support. -/
theorem installed (stored : n.store = bindArgs store act passed)
    (distinct : (passed.map Prod.fst).Nodup) (fresh : ∀ x, store.root? (.binding act x) = none)
    (x : String) (v : Held) : n.store.root? (.binding act x) = some v ↔ (x, v) ∈ passed := by
  rw [stored]
  refine ⟨fun got => ?_, bindArgs_lookup _ _ _ distinct⟩
  by_cases named : x ∈ passed.map Prod.fst
  · obtain ⟨⟨y,w⟩, mem, rfl⟩ := List.mem_map.mp named
    rw [bindArgs_lookup _ _ _ distinct mem] at got
    cases got
    exact mem
  · rw [bindArgs_unnamed _ _ _ named, fresh] at got
    cases got

/-- No ordinary parameter may borrow the name of an entry copy. Exact
list equality matters here, since membership alone would allow extra roots. -/
theorem saved (pass : passArgs t.params values = .ok xs)
    (exactArgs : passed = boundArgs t.referenceParams xs)
    (plain : ∀ x, entryName x ∉ t.params.map Prod.fst)
    (x : String) (v : Held) :
    (entryName x, v) ∈ passed ↔ (x, v) ∈ xs ∧ x ∈ t.referenceParams := by
  rw [exactArgs, boundArgs, List.mem_append]
  constructor
  · rintro (ordinary | copy)
    · have name : entryName x ∈ xs.map Prod.fst := List.mem_map_of_mem ordinary
      rw [passArgs_names _ _ _ pass] at name
      exact absurd name (plain x)
    · obtain ⟨⟨y,w⟩, mem, eq⟩ := List.mem_map.mp copy
      obtain ⟨first, second⟩ := Prod.mk.inj eq
      have same : y = x := (String.append_right_inj "$in").mp first
      have value : w = v := second
      subst y w
      exact (List.mem_filter.mp mem).imp_right List.contains_iff_mem.mp
  · rintro ⟨mem, ref⟩
    exact .inr (List.mem_map.mpr ⟨(x,v), List.mem_filter.mpr ⟨mem, List.contains_iff_mem.mpr ref⟩, rfl⟩)

/-- Every declared reference, including an empty range, has its own
ordinary binding and matching saved copy. -/
theorem copies (bound : t.bindsValues values passed = true)
    (stored : n.store = bindArgs store act passed) (distinct : (passed.map Prod.fst).Nodup)
    {x : String} (ref : x ∈ t.referenceParams) :
    ∃ v u, n.store.root? (.binding act x) = some v ∧
      n.store.root? (.binding act (entryName x)) = some v ∧ v.sel? = some u := by
  obtain ⟨xs, pass, rfl⟩ := CallTarget.bindsValues_iff.mp bound
  have listed := ref
  obtain ⟨⟨y,md⟩, mem, rfl⟩ := List.mem_map.mp listed
  obtain ⟨param, ne⟩ := List.mem_filter.mp mem
  obtain ⟨v, ts, hv, targets⟩ := passArgs_reference pass param (bne_iff_ne.mp ne)
  have copy : (entryName y, v) ∈ boundArgs t.referenceParams xs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(y,v),
      List.mem_filter.mpr ⟨hv, List.contains_iff_mem.mpr ref⟩, rfl⟩)
  rw [stored]
  have sel : ∃ u, v.sel? = some u := by
    cases v <;> first | exact ⟨_, rfl⟩ | cases targets
  obtain ⟨u, hu⟩ := sel
  exact ⟨v, u, bindArgs_lookup _ _ _ distinct (List.mem_append_left _ hv),
    bindArgs_lookup _ _ _ distinct copy, hu⟩

attribute [local instance] PointReading.own

section
variable [DecidableEq T] [TypeSys T] [ContractReads K]
  {actual : Boundary T K} {o : OverlapAt T} {val : Valuation}
  {ch : String → CodePath} {targets : String → Option Sel}

/-- Local inputs of the operand reader. The preservation obligation concerns
the calling row only, from evaluation to the store with the new bindings.
The declaration's saved roots are not inputs. -/
structure Operands (r : Realization T P) (m : Machine P) (g : Frame P) (gn : String) (k : Nat)
    (site : CallSite) (actual : Boundary T K) (n : Machine P) (t : CallTarget)
    (xs : List (String × Held)) (o : OverlapAt T) (val : Valuation)
    (ch : String → CodePath) (targets : String → Option Sel) : Prop where
  paths : DirectPaths r m g gn k site actual o val ch targets
  mode : ∀ x ps, actual.argument site.args x = some (.ref ps) → x ∈ t.referenceParams
  read : ∀ x v, (x,v) ∈ xs → targets x = v.sel?
  keeps : ∀ x ps l y, actual.argument site.args x = some (.ref ps) → ParamKept n actual x →
    (r.states gn k).resolve (ch x) = some l →
    LocStands (r.states gn k).tc (r.val m g) m.store g.act (r.targets m g) l y →
    LocStands (r.states gn k).tc (r.val m g) (m.store.recall n.store g.act) g.act (r.targets m g) l y

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
private theorem of_saved {x : String} {v : Held}
    (got : n.store.root? (.binding act (entryName x)) = some v) :
    rootSel n.store act (.refParam x) = v.sel? := by
  simp only [rootSel, got]
  cases v <;> rfl

/-- Both directions use the very same selected paths and evaluated operands.
The converse covers every name in the store, not only declared parameters. -/
theorem stand (pass : passArgs t.params values = .ok xs)
    (exactArgs : passed = boundArgs t.referenceParams xs)
    (stored : n.store = bindArgs store act passed) (distinct : (passed.map Prod.fst).Nodup)
    (fresh : ∀ x, store.root? (.binding act x) = none)
    (plain : ∀ x, entryName x ∉ t.params.map Prod.fst)
    (ops : Operands r m g gn k site actual n t xs o val ch targets) :
    PassedPaths r m g gn k actual site.args n act ch ∧
    PassedPathsStand r m g gn k actual site.args n act := by
  have read := installed stored distinct fresh
  have forward : ∀ x ps, actual.argument site.args x = some (.ref ps) →
      ∃ u, rootSel n.store act (.refParam x) = some u ∧ targets x = some u := by
    intro x ps arg
    obtain ⟨v, u, _, got, sel⟩ := copies (CallTarget.bindsValues_iff.mpr ⟨xs, pass, exactArgs⟩)
      stored distinct (ops.mode x ps arg)
    have mem := ((saved pass exactArgs plain x v).mp ((read _ _).mp got)).1
    exact ⟨u, (of_saved got).trans sel, (ops.read x v mem).trans sel⟩
  have paths : PassedPaths r m g gn k actual site.args n act ch := by
    intro x ps arg
    obtain ⟨u, root, target⟩ := forward x ps arg
    obtain ⟨_, _, y, _, resolved, stands, pre⟩ := ops.paths.operand x u target
    refine ⟨ops.paths.chosenArg x ps arg, u, y, ?_, root, pre⟩
    unfold Realization.selectedAt OverlapAt.selected
    rw [resolved]
    exact stands.select
  refine ⟨paths, ⟨ch, paths, ?_⟩, ?_⟩
  · intro x ps arg
    obtain ⟨u, root, target⟩ := forward x ps arg
    obtain ⟨_, l, y, _, resolved, stands, pre⟩ := ops.paths.operand x u target
    refine ⟨u, root, fun kept => ?_⟩
    have after := ops.keeps x ps l y arg kept resolved stands
    exact ⟨l, y, resolved, after.held, after.target, after.select, pre⟩
  · intro x u root
    cases got : n.store.root? (.binding act (entryName x)) with
    | none => simp [rootSel, got] at root
    | some v =>
      have mem := ((saved pass exactArgs plain x v).mp ((read _ _).mp got)).1
      have sel := (ops.read x v mem).trans ((of_saved got).symm.trans root)
      obtain ⟨ps, _, _, arg, _⟩ := ops.paths.operand x u sel
      exact ⟨ps, arg⟩

end

end Kernel.CallProof.Incoming
