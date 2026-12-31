module

public import Whitefoot.WriteActs
public import Whitefoot.StateCallsAgree
public import Whitefoot.DescribeProof.Returns.Positions

/-!
# From declared regions to substituted effects (EFF-1, EFF-5)

A region has at most one selection. Its code forgets whether an index
selects a segment, but keeps every position name. The supporting word of
a page count has already been chosen by Boundary.regionsRead.
-/

@[expose] public section


namespace Kernel.CallPlaces

open DescribeProof.Returns.Positions

private theorem plain (p : SPath) :
    (p.map SStep.code).map declaredStep = (p.map Sum.inl : List DeclaredStep).map some := by
  induction p with
  | nil => rfl
  | cons h t ih => cases h <;> simp only [List.map_cons, ih] <;> rfl

private theorem named {r : RowRegion} {p : List RStep} (h : writtenAs r p = true)
    {s : SRowSelection} (sel : r.selection = s) (one : s.declared = [.inr s]) :
    ∃ a, declaredStep a = some (.inr s) := by
  have eq := of_decide_eq_true h
  have mem : some (.inr s) ∈ p.map declaredStep := by
    rw [eq]
    simp [RowRegion.declared, sel, one]
  obtain ⟨a, _, ha⟩ := List.mem_map.mp mem
  exact ⟨a, ha⟩

private theorem unique {p q : List RStep} {ds : List DeclaredStep}
    (hp : p.map declaredStep = ds.map some) (hq : q.map declaredStep = ds.map some) : p = q := by
  induction ds generalizing p q with
  | nil => exact (List.map_eq_nil_iff.mp hp).trans (List.map_eq_nil_iff.mp hq).symm
  | cons d ds ih =>
    cases p <;> cases q <;> simp only [List.map_cons, List.cons.injEq] at hp hq
    all_goals try contradiction
    rw [declaredStep_injective (by rw [hp.1]; rfl) (hp.1.trans hq.1.symm), ih hp.2 hq.2]

/-- Each complete declared region has exactly the steps of its entry. -/
theorem code_of_written {r : RowRegion} {p : List RStep} (h : writtenAs r p = true) :
    r.code = some p := by
  obtain ⟨a, sel, b⟩ := r
  have make : ∀ xs : List RStep, xs.map declaredStep = sel.declared.map some →
      a.map SStep.code ++ xs ++ b.map SStep.code = p := by
    intro xs eq
    apply unique (ds := (RowRegion.mk a sel b).declared) _ (of_decide_eq_true h)
    simp only [RowRegion.declared, List.map_append, plain, eq]
  cases sel with
  | all =>
    obtain ⟨s, hs⟩ := named h (s := .all) rfl rfl
    cases s <;> simp [declaredStep] at hs
  | window x =>
    obtain ⟨s, hs⟩ := named h (s := .window x) rfl rfl
    cases s <;> simp [declaredStep] at hs
    case part w =>
      subst x
      have part : windowPart? (partWord w) = some w := by cases w <;> rfl
      simp only [RowRegion.code, part, Option.map_some]
      exact congrArg some (make [.part w] rfl)
  | whole => exact congrArg some (make [] rfl)
  | page i => exact congrArg some (make [.page i] rfl)
  | interval l u => exact congrArg some (make [.range l u] rfl)
  | segment i => exact congrArg some (make [.index i] rfl)
  | measure m => exact congrArg some (make [.measure m] rfl)

/-- Region comparison keeps the full list, including its order and multiplicities. -/
theorem codes_of_regions {ds : List (String × RowRegion)} {ps : List (String × List RStep)}
    (h : regionsWritten ds ps = true) :
    ds.map (fun (x, r) => (x, r.code)) = ps.map (fun (x, p) => (x, some p)) := by
  induction ds generalizing ps with
  | nil => cases ps <;> simp_all [regionsWritten]
  | cons d ds ih =>
    obtain ⟨x, r⟩ := d
    cases ps with
    | nil => simp [regionsWritten] at h
    | cons a ps =>
      obtain ⟨y, p⟩ := a
      simp only [regionsWritten, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.map_cons, List.map_cons, ih h.2]
      simp only [h.1.1, code_of_written h.1.2]

/-- Positions take their actual values, and a body's window parts stand
for all slots it may reach. -/
def atCall (body : Bool) (f : String → String) : RStep → RStep
  | .index x => .index (f x)
  | .range l u => .range (f l) (f u)
  | .page x => .page (f x)
  | s => if body then s.duringCall else s

private theorem path_code (p : SPath) (body : Bool) (f : String → String) :
    (p.map (step f)).map SStep.code = (p.map SStep.code).map (atCall body f) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro s _
  cases s <;> cases body <;> rfl

theorem substitute_code (body : Bool) (f : String → String) (r : RowRegion)
    {p : List RStep} (h : r.code = some p) :
    (if body then (substitute f r).reached else substitute f r).code = some (p.map (atCall body f)) := by
  obtain ⟨a, sel, b⟩ := r
  have paths := fun q => path_code q body f
  have window : ∀ x w, windowPart? x = some w → x = partWord w := by
    intro x w e
    unfold windowPart? at e
    split at e <;> cases e <;> rfl
  have both : ∀ xs ys : List RStep, ys = xs.map (atCall body f) →
      (a.map (step f)).map SStep.code ++ ys ++ (b.map (step f)).map SStep.code =
        (a.map SStep.code ++ xs ++ b.map SStep.code).map (atCall body f) := by
    intro xs ys same
    rw [paths, paths, same, List.map_append, List.map_append]
  cases sel with
  | window x =>
    cases e : windowPart? x with
    | none => simp [RowRegion.code, e] at h
    | some w =>
      have eq := window x w e
      subst x
      simp only [RowRegion.code, e, Option.map_some, Option.some.injEq] at h
      subst p
      have same := both [.part w] _ rfl
      cases w <;> cases body <;> exact congrArg some same
  | all => cases h
  | whole =>
    cases h
    cases body <;> exact congrArg some (both [] _ rfl)
  | interval l u =>
    cases h
    cases body <;> exact congrArg some (both [.range l u] _ rfl)
  | measure m =>
    cases h
    cases body <;> exact congrArg some (both [.measure m] _ rfl)
  | page i =>
    cases h
    cases body <;> exact congrArg some (both [.page i] _ rfl)
  | segment i =>
    cases h
    cases body <;> exact congrArg some (both [.index i] _ rfl)

variable {σ : StateSetting} {info : CallInfo σ} {canon : String → String}

/-- Agreement is needed only for the actual positions used in this region. -/
def Supplies (info : CallInfo σ) (canon f : String → String) (xs : List String) : Prop :=
  ∀ x ∈ xs, (info.values.lookup x).map canon = some (f x)

private theorem path_subst {f : String → String} (p : SPath)
    (ok : Supplies info canon f p.subscripts) :
    p.mapM (fun s => match s with
      | .index n => ((info.values.lookup n).map canon).map SStep.index
      | s => some s) = some (p.map (step f)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have tail := ih fun n hn => ok n (List.mem_filterMap.mpr (by
      obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp hn
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩))
    rw [List.mapM_cons, tail]
    cases a with
    | index n =>
      have eq := ok n (List.mem_filterMap.mpr ⟨.index n, List.mem_cons_self, rfl⟩)
      simp [eq, step]
    | _ => rfl

/-- A supplied entry survives filterMap. This also covers a segment's
index and both ends of a range. -/
theorem actual {x ref : String} {r : RowRegion} {f : String → String}
    (root : info.refs.lookup x = some ref) (ok : Supplies info canon f r.positions) :
    info.actualWrite canon (x, r) = some (canon ref,
      if !(σ.rowOp info.callee).isSome then (substitute f r).reached else substitute f r) := by
  obtain ⟨a, sel, b⟩ := r
  have left := path_subst (info := info) (canon := canon) (f := f) a
    fun n hn => ok n (List.mem_append_left _ (List.mem_append_left _ hn))
  have right := path_subst (info := info) (canon := canon) (f := f) b
    fun n hn => ok n (List.mem_append_right _ hn)
  unfold CallInfo.actualWrite
  refine Option.bind_eq_some_iff.mpr ⟨ref, root, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, left, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, right, ?_⟩
  cases sel with
  | interval l u =>
    have lo := ok l (by simp [RowRegion.positions])
    have hi := ok u (by simp [RowRegion.positions])
    simp only [lo, hi]
    cases (σ.rowOp info.callee).isSome <;> rfl
  | segment i | page i =>
    have pos := ok i (by simp [RowRegion.positions])
    simp only [pos]
    cases (σ.rowOp info.callee).isSome <;> rfl
  | _ => cases (σ.rowOp info.callee).isSome <;> rfl

theorem actual_code {x ref : String} {r : RowRegion} {p : List RStep} {f : String → String}
    (root : info.refs.lookup x = some ref) (ok : Supplies info canon f r.positions)
    (written : writtenAs r p = true) :
    ∃ q, info.actualWrite canon (x, r) = some (canon ref, q) ∧
      q.code = some (p.map (atCall (!(σ.rowOp info.callee).isSome) f)) :=
  ⟨_, actual root ok, substitute_code _ _ _ (code_of_written written)⟩

variable {T K : Type} {b : Boundary T K} {args : List CallArg}

/-- Resolve reference values in the caller at the argument that supplied them.
The argument number distinguishes two uses of one reference. -/
structure ArgumentsRead (info : CallInfo σ) (canon : String → String) (b : Boundary T K)
    (args : List CallArg) (name : String → String) (paths : Nat → String → List CodePath) : Prop where
  distinct : (b.params.map (·.name)).Nodup
  arity : args.length = b.params.length
  refs : ∀ x ∈ b.refParams, ∃ i ref, b.params.findIdx? (·.name == x) = some i ∧
    info.refs.lookup x = some ref ∧ args[i]? = some (.ref (paths i (canon ref)))
  values : ∀ x ∈ b.valueParams, ∃ i move src offsets v w,
    b.params.findIdx? (·.name == x) = some i ∧ args[i]? = some (.byValue move src offsets v) ∧
    info.values.lookup x = some w ∧ canon w = name v

variable {name : String → String} {paths : Nat → String → List CodePath}

/-- Formation conditions on the declaration, before substituting anything. -/
def Formed (b : Boundary T K) (ds : List (String × RowRegion)) : Prop :=
  ∀ d ∈ ds, d.1 ∈ b.refParams ∧ ∀ x ∈ d.2.positions, x ∈ b.valueParams

theorem supplied (a : ArgumentsRead info canon b args name paths) {r : RowRegion}
    (h : ∀ x ∈ r.positions, x ∈ b.valueParams) :
    Supplies info canon (name ∘ substName b args) r.positions := by
  intro x hx
  obtain ⟨i, m, src, os, v, w, hi, hv, hw, eq⟩ := a.values x (h x hx)
  simp [hw, eq, substName, hi, hv]

/-- Read one substituted effect in state value names. Only the suffix from
the declaration can be widened. The actual path belongs to the caller. -/
def observed (body : Bool) (name : String → String) (e : CallEffect) : Nat × CodePath :=
  let p := e.access.path
  let n := p.steps.length - (e.declared.getD []).length
  (e.arg, { p with steps := p.steps.take n ++ (p.steps.drop n).map (atCall body name) })

def expand (i : Nat) (ps : List CodePath) (steps : List RStep) : List (Nat × CodePath) :=
  ps.map fun p => (i, { p with steps := p.steps ++ steps })

/-- Expand the state's actuals in declaration order. The zip is total by
the length equality in actuals_eq. -/
def expanded (b : Boundary T K) (paths : Nat → String → List CodePath)
    (ds actuals : List (String × RowRegion)) : List (Nat × CodePath) :=
  (ds.zip actuals).flatMap fun ((x, _), (ref, r)) =>
    let i := (b.params.findIdx? (·.name == x)).getD b.params.length
    expand i (paths i ref) (r.code.getD [])

def fromEntry (b : Boundary T K) (args : List CallArg) (body : Bool) (name : String → String)
    (d : String × List RStep) : List (Nat × CodePath) :=
  match b.params.findIdx? (·.name == d.1) with
  | none => []
  | some i =>
    match args[i]? with
    | some (.ref ps) => expand i ps (d.2.map (atCall body (name ∘ substName b args)))
    | _ => []

theorem actuals_eq (a : ArgumentsRead info canon b args name paths)
    {ds : List (String × RowRegion)} {ps : List (String × List RStep)}
    (formed : Formed b ds) (written : regionsWritten ds ps = true) :
    let actuals := ds.filterMap (info.actualWrite canon)
    actuals.length = ds.length ∧ expanded b paths ds actuals =
      ps.flatMap (fromEntry b args (!(σ.rowOp info.callee).isSome) name) := by
  induction ds generalizing ps with
  | nil => cases ps <;> simp_all [regionsWritten, expanded]
  | cons d ds ih =>
    obtain ⟨x, r⟩ := d
    cases ps with
    | nil => simp [regionsWritten] at written
    | cons h ps =>
      obtain ⟨y, p⟩ := h
      simp only [regionsWritten, Bool.and_eq_true, beq_iff_eq] at written
      obtain ⟨⟨rfl, hw⟩, rest⟩ := written
      obtain ⟨hx, hr⟩ := formed (x, r) List.mem_cons_self
      obtain ⟨i, ref, hi, root, arg⟩ := a.refs x hx
      obtain ⟨q, actual, code⟩ := actual_code root (supplied a hr) hw
      obtain ⟨len, eq⟩ := ih (fun d hd => formed d (List.mem_cons_of_mem _ hd)) rest
      unfold expanded at eq
      simp only [List.filterMap_cons, actual, List.length_cons, len, expanded, List.zip_cons_cons,
        List.flatMap_cons, hi, Option.getD_some, code, fromEntry, arg]
      exact ⟨trivial, congrArg (_ ++ ·) eq⟩

private theorem at_subst (b : Boundary T K) (args : List CallArg) (body : Bool)
    (name : String → String) (s : RStep) :
    atCall body name (substStep b args s) = atCall body (name ∘ substName b args) s := by
  cases s <;> rfl

private theorem observed_path (b : Boundary T K) (args : List CallArg) (body : Bool)
    (name : String → String) (i : Nat) (p : CodePath) (steps : List RStep) (w : Bool) :
    observed body name { arg := i, declared := some steps, access :=
      { write := w, path := { p with steps := p.steps ++ steps.map (substStep b args) } } } =
      (i, { p with steps := p.steps ++ steps.map (atCall body (name ∘ substName b args)) }) := by
  have same : (atCall body name ∘ substStep b args) = atCall body (name ∘ substName b args) :=
    funext (at_subst b args body name)
  simp [observed, List.map_map, same]

/-- Project the declared effects of one category, optionally restricted
to an argument. Values used in the actual prefix are unchanged. -/
theorem from_entries (b : Boundary T K) (args : List CallArg) (body : Bool)
    (name : String → String) (cat : Cat) (keep : Nat → Bool) :
    (((b.substRow args).filter fun e => e.access.write == (cat == .writes) && keep e.arg).map
      (observed body name)) =
    ((b.entriesOf cat).filter fun d => keep ((b.params.findIdx? (·.name == d.1)).getD b.params.length)).flatMap
      (fromEntry b args body name) := by
  unfold Boundary.substRow Boundary.entriesOf
  induction b.row with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, ih]
    cases hi : b.params.findIdx? (·.name == e.root) with
    | none =>
      cases hc : e.cat == cat <;> cases hk : keep b.params.length <;>
        simp [hc, hi, hk, fromEntry]
    | some i =>
      cases ha : args[i]? with
      | none =>
        cases hc : e.cat == cat <;> cases hk : keep i <;>
          simp [hc, hi, hk, ha, fromEntry]
      | some arg =>
        cases arg with
        | byValue =>
          cases hc : e.cat == cat <;> cases hk : keep i <;>
            simp [hc, hi, hk, ha, fromEntry]
        | ref ps =>
          have same : ((e.cat == .writes) == (cat == .writes)) = (e.cat == cat) := by
            cases e.cat <;> cases cat <;> rfl
          cases hc : e.cat == cat <;> cases hk : keep i <;>
            simp [List.filter_map, Function.comp_def, same, hc, hi, hk, ha,
              fromEntry, expand, observed_path]
          rw [List.filter_eq_self.mpr (fun _ _ => rfl)]

/-- Every declared write has an actual. Expanding each actual at its
argument yields exactly the write effects, in order. -/
theorem callWrites_eq_substRow (a : ArgumentsRead info canon b args name paths)
    (regions : b.regionsRead σ info.callee = true)
    (formed : Formed b (σ.rowWrites info.callee)) :
    (callWrites σ info canon).length = (σ.rowWrites info.callee).length ∧
      expanded b paths (σ.rowWrites info.callee) (callWrites σ info canon) =
        ((b.substRow args).filter (·.access.write)).map
          (observed (!(σ.rowOp info.callee).isSome) name) := by
  obtain ⟨len, eq⟩ := actuals_eq a formed (Bool.and_eq_true_iff.mp regions).2
  refine ⟨len, eq.trans ?_⟩
  have all := from_entries b args (!(σ.rowOp info.callee).isSome) name .writes (fun _ => true)
  have keep : (b.entriesOf .writes).filter (fun _ => true) = b.entriesOf .writes :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simpa [keep] using all.symm

private theorem at_param {x : String} {i : Nat} (hi : b.params.findIdx? (·.name == x) = some i)
    (y : String) : (((b.params.findIdx? (·.name == y)).getD b.params.length) == i) = (y == x) := by
  obtain ⟨lt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  by_cases same : y = x
  · subst y
    simp [hi]
  cases hy : b.params.findIdx? (·.name == y) with
  | none => exact (beq_eq_false_iff_ne.mpr (Nat.ne_of_gt lt)).trans (beq_eq_false_iff_ne.mpr same).symm
  | some j =>
    have ne : j ≠ i := by
      intro eq
      subst j
      obtain ⟨_, other, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hy
      exact same ((eq_of_beq other).symm.trans (eq_of_beq hit))
    exact (beq_eq_false_iff_ne.mpr ne).trans (beq_eq_false_iff_ne.mpr same).symm

/-- The state records reads per reference parameter, at the supporting word. -/
def reads (σ : StateSetting) (fn x : String) : List (String × RowRegion) :=
  ((σ.rowPaths fn x).map RowRegion.readWord).map (x, ·)

theorem reads_eq_substRow (a : ArgumentsRead info canon b args name paths)
    (regions : b.regionsRead σ info.callee = true) {x : String} (hx : x ∈ b.refParams)
    {i : Nat} (hi : b.params.findIdx? (·.name == x) = some i)
    (formed : Formed b (reads σ info.callee x)) :
    let ds := reads σ info.callee x
    let actuals := ds.filterMap (info.actualWrite canon)
    actuals.length = ds.length ∧ expanded b paths ds actuals =
      ((b.substRow args).filter fun e => !e.access.write && e.arg == i).map
        (observed (!(σ.rowOp info.callee).isSome) name) := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp regions).1 x hx
  obtain ⟨len, eq⟩ := actuals_eq a formed here
  refine ⟨len, eq.trans ?_⟩
  have all := from_entries b args (!(σ.rowOp info.callee).isSome) name .reads (· == i)
  simpa [at_param hi, show (Cat.reads == Cat.writes) = false from rfl] using all.symm

end Kernel.CallPlaces
