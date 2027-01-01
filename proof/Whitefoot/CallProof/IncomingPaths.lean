module

public import Whitefoot.CallProof.Incoming
public import Whitefoot.DescribeProof.SuppliedEntry
public import Whitefoot.DescribeStatements.SuppliedOperands

/-! # From the operands to the actual entry roots and back -/

@[expose] public section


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

/-- The declaration reader can use the same list of evaluated operands.
Distinct installed names make its first match the unique value. -/
theorem read_operand {σ : StateSetting} {params : List (RootEntry σ.toRelSetting)}
    (ordered : xs = params.map fun e => (e.name, e.held))
    (exactArgs : passed = boundArgs t.referenceParams xs)
    (stored : n.store = bindArgs store act passed) (distinct : (passed.map Prod.fst).Nodup)
    (x : String) (v : Held) (mem : (x, v) ∈ xs) :
    targetOf (σ := σ) params x = v.sel? := by
  have read : ∀ y w, (y, w) ∈ xs → n.store.root? (.binding act y) = some w := by
    intro y w hw
    rw [stored]
    apply bindArgs_lookup _ _ _ distinct
    rw [exactArgs]
    exact List.mem_append_left _ hw
  unfold targetOf
  cases found : params.find? (fun e => e.name == x) with
  | none =>
    rw [ordered] at mem
    obtain ⟨e, inside, eq⟩ := List.mem_map.mp mem
    exact absurd (beq_iff_eq.mpr (Prod.mk.inj eq).1) (List.find?_eq_none.mp found e inside)
  | some e =>
    have hit := List.find?_some found
    have name : e.name = x := by simpa using hit
    have other : (x, e.held) ∈ xs := by
      rw [ordered, ← name]
      exact List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some found, rfl⟩
    have eq := Option.some.inj ((read _ _ other).symm.trans (read _ _ mem))
    exact congrArg Held.sel? eq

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
    unfold Realization.selectedSeen OverlapAt.selected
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

/-- The domain is determined before looking up either the target or its
bindings. A missing lookup cannot remove an edge from the domain. -/
structure Edge (T K P : Type) where
  prior : Machine P
  strand : StrandId
  caller : Strand P
  frame : Frame P
  next : Machine P
  activation : ActId
  fn : String
  node : Nat
  decl : Fn T K
  body : BodyView T
  written : CallSite

namespace Edge

variable [Code C P] {c : C} {env : Env} {prog : Prog T K} {e : Edge T K P}
  {scope smaller claim : Edge T K P → Prop}

def Eligible (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (e : Edge T K P) : Prop :=
  BeginsAt c env e.prior e.strand e.caller e.frame e.next e.activation ∧
  AtNode prog r e.frame.point e.fn e.node e.decl e.body ∧
  (e.body.node e.node).callSite? = some e.written

def On (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (scope claim : Edge T K P → Prop) : Prop :=
  ∀ e, Eligible c env prog r e → scope e → claim e

theorem restrict (all : On c env prog r scope claim) (sub : ∀ e, smaller e → scope e) :
    On c env prog r smaller claim :=
  fun edge eligible inScope => all edge eligible (sub edge inScope)

theorem single (eligible : Eligible c env prog r e) :
    On c env prog r (· = e) claim ↔ claim e := by
  exact ⟨fun all => all e eligible rfl, fun h _ _ eq => eq.symm ▸ h⟩

def Through (ms : Nat → Machine P) (i : Nat) (e : Edge T K P) : Prop :=
  ∃ j < i, e.prior = ms j ∧ e.next = ms (j+1)

theorem on_prefix {ms : Nat → Machine P} {i : Nat} (run : RunTo c env ms i)
    (all : On c env prog r (fun e => Reaches c env e.next (ms i)) claim) :
    On c env prog r (Through ms i) claim := by
  apply restrict all
  rintro edge ⟨j, lt, _, eq⟩
  rw [eq]
  exact run.reaches lt (Nat.le_refl i)

/-- In a selected prefix retain the scheduler choice as well as both
machines. -/
def Chosen (ms : Nat → Machine P) (sources : Nat → StepSource) (i : Nat) (e : Edge T K P) : Prop :=
  ∃ j < i, e.prior = ms j ∧ e.next = ms (j+1) ∧ sources j = .strand e.strand

theorem at_turn {ms : Nat → Machine P} {sources : Nat → StepSource} {i : Nat} (run : RunTo c env ms i)
    (all : On c env prog r (fun e => Reaches c env e.next (ms i)) claim) :
    On c env prog r (Chosen ms sources i) claim := by
  apply restrict (on_prefix run all)
  rintro edge ⟨j, lt, a, b, _⟩
  exact ⟨j, lt, a, b⟩

theorem at_arrival (all : On c env prog r (fun e => Reaches c env e.next m) claim) :
    On c env prog r (fun e => e.next = m) claim := by
  apply restrict all
  intro edge eq
  rw [eq]
  exact .refl _

variable [DecidableEq T]

def Direct (prog : Prog T K) (r : Realization T P) (e : Edge T K P) : Prop :=
  ∀ b, boundaryOf prog e.written.callee = some b →
    PassedPathsStand r e.prior e.frame e.fn e.node b e.written.args e.next e.activation

theorem standing :
    On c env prog r (fun e => Reaches c env e.next m) (Direct prog r) ↔
      PassedPathsStandAt c env prog r m := by
  constructor
  · intro all a s st f b id fn i d body call callee begins reaches node here lookup
    exact all ⟨a,s,st,f,b,id,fn,i,d,body,call⟩ ⟨begins,node,here⟩ reaches callee lookup
  · rintro all edge ⟨begins,node,here⟩ reaches callee lookup
    exact all _ _ _ _ _ _ _ _ _ _ _ _ begins reaches node here lookup

theorem arriving :
    On c env prog r (fun e => e.next = m) (Direct prog r) ↔
      PassedPathsArriveAt c env prog r m := by
  constructor
  · intro all a s st f id fn i d body call callee begins node here lookup
    exact all ⟨a,s,st,f,m,id,fn,i,d,body,call⟩ ⟨begins,node,here⟩ rfl callee lookup
  · rintro all ⟨a,s,st,f,b,id,fn,i,d,body,call⟩ ⟨begins,node,here⟩ eq callee lookup
    change b = m at eq
    subst b
    exact all _ _ _ _ _ _ _ _ _ _ _ begins node here lookup

/-- The scoped form is exactly the path evidence that `SelectedCallArrival`
takes at the turns of the prefix. No other edge into its machines is asked. -/
theorem chosen {ms : Nat → Machine P} {sources : Nat → StepSource} {i : Nat} :
    On c env prog r (Chosen ms sources i) (Direct prog r) ↔ ∀ j < i, PassedOnSelected c env prog r ms sources j := by
  constructor
  · intro all j lt s st g act gn k gf gb site callee begins source node here lookup
    exact all ⟨ms j,s,st,g,ms (j+1),act,gn,k,gf,gb,site⟩ ⟨begins,node,here⟩ ⟨j,lt,rfl,rfl,source⟩ callee lookup
  · rintro all ⟨a,s,st,g,b,act,gn,k,gf,gb,site⟩ ⟨begins,node,here⟩ ⟨j,lt,before,after,source⟩ callee lookup
    change a = ms j at before
    change b = ms (j+1) at after
    subst a
    subst b
    exact all j lt s st g act gn k gf gb site callee begins source node here lookup

end Edge

#print axioms Edge.chosen

end Kernel.CallProof.Incoming
