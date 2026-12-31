module

public import Whitefoot.WriteActs
public import Whitefoot.StateCallsAgree
public import Whitefoot.RegionSteps

/-!
# From declared regions to substituted effects (EFF-1, EFF-5)

A region's code forgets whether an index selects a segment, but keeps every
selection in order and every position name. The supporting word of
a page count has already been chosen by Boundary.regionsRead.
-/

@[expose] public section


namespace Kernel.CallPlaces

/-- The steps that declare the parts of a region have its code. -/
private theorem code_of_steps : ∀ {ds : List DeclaredStep} {xs : List RStep},
    xs.map declaredStep = (ds.flatMap DeclaredStep.declared).map some → stepsCode ds = some xs
  | [], _, h => by
    cases List.map_eq_nil_iff.mp h
    rfl
  | d :: ds, xs, h => by
    rw [List.flatMap_cons, List.map_append] at h
    have one {x : DeclaredStep} (is_ : DeclaredStep.declared d = [x]) :
        ∃ a ys, xs = a :: ys ∧ declaredStep a = some x ∧ stepsCode ds = some ys := by
      rw [is_] at h
      cases xs with
      | nil => cases h
      | cons a ys =>
        obtain ⟨first, rest⟩ := List.cons.inj h
        exact ⟨a, ys, rfl, first, code_of_steps rest⟩
    cases d with
    | inl s =>
      obtain ⟨a, ys, rfl, first, rest⟩ := one rfl
      have same : a = s.code := declaredStep_injective (by rw [first]; rfl) (by rw [first]; cases s <;> rfl)
      show (stepsCode ds).map _ = _
      rw [rest, same]
      rfl
    | inr sel =>
      show (sel.code.bind fun here => (stepsCode ds).map (here ++ ·)) = _
      cases sel with
      | whole =>
        rw [code_of_steps h]
        rfl
      | segment i =>
        obtain ⟨a, ys, rfl, first, rest⟩ := one rfl
        rw [rest]
        cases a <;> simp [declaredStep] at first
        subst first
        rfl
      | _ =>
        obtain ⟨a, ys, rfl, first, rest⟩ := one rfl
        rw [rest]
        cases a <;> simp [declaredStep] at first
        all_goals
          first
          | (subst first; first | rfl | (rename_i w; cases w <;> rfl))
          | (obtain ⟨rfl, rfl⟩ := first; rfl)

/-- Each complete declared region has exactly the steps of its entry. -/
theorem code_of_written {r : RowRegion} {p : List RStep} (h : writtenAs r p = true) :
    r.code = some p := by
  have all : stepsCode (r.path.map Sum.inl ++ r.after) = some p := by
    refine code_of_steps ?_
    rw [of_decide_eq_true h, List.flatMap_append]
    refine congrArg (List.map some) (congrArg (· ++ _) ?_)
    induction r.path with
    | nil => rfl
    | cons s l ih => exact congrArg (List.cons _) ih
  have split : ∀ (q : SPath) (ds : List DeclaredStep),
      stepsCode (q.map Sum.inl ++ ds) = (stepsCode ds).map (q.map SStep.code ++ ·) := by
    intro q ds
    induction q with
    | nil => cases h : stepsCode ds <;> simp [h]
    | cons s q ih =>
      show (stepsCode (q.map Sum.inl ++ ds)).map _ = _
      rw [ih, Option.map_map]
      rfl
  exact (split r.path r.after).symm.trans all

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

/-- Positions take their actual values. A part of a window stays the one the row
names: a body reaches more slots by it than one, and the steps after it are
taken from each of these. -/
def atCall (f : String → String) : RStep → RStep
  | .index x => .index (f x)
  | .range l u => .range (f l) (f u)
  | .page x => .page (f x)
  | s => s

private theorem steps_mapped {f g : String → String} {h : SRowSelection → SRowSelection}
    (step : ∀ s : SStep, (s.rename g).code = atCall f s.code)
    (sel : ∀ s : SRowSelection, (h s).code = s.code.map (·.map (atCall f))) :
    ∀ ds : List DeclaredStep, stepsCode (ds.map (DeclaredStep.map g h)) = (stepsCode ds).map (·.map (atCall f))
  | [] => rfl
  | .inl s :: ds => by
    show (stepsCode (ds.map (DeclaredStep.map g h))).map ((s.rename g).code :: ·) = ((stepsCode ds).map (s.code :: ·)).map _
    rw [steps_mapped step sel ds, step s, Option.map_map, Option.map_map]
    rfl
  | .inr s :: ds => by
    show ((h s).code.bind fun here => (stepsCode (ds.map (DeclaredStep.map g h))).map (here ++ ·)) =
      (s.code.bind fun here => (stepsCode ds).map (here ++ ·)).map _
    rw [steps_mapped step sel ds, sel s]
    cases s.code <;> cases stepsCode ds <;> simp

theorem substitute_code (f : String → String) (r : RowRegion) {p : List RStep} (h : r.code = some p) :
    (r.rename f).code = some (p.map (atCall f)) := by
  obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp h
  have after : (r.rename f).after = r.after.map (DeclaredStep.map f (SRowSelection.rename f)) :=
    after_map f (SRowSelection.rename f) r
  have steps := steps_mapped (f := f) (g := f) (h := SRowSelection.rename f) (fun s => by cases s <;> rfl)
    (fun s => by
      cases s with
      | window p | reached p =>
        show (windowPart? p).map _ = ((windowPart? p).map _).map _
        cases windowPart? p <;> rfl
      | _ => rfl) r.after
  show (stepsCode (r.rename f).after).map ((r.path.map (SStep.rename f)).map SStep.code ++ ·) = _
  rw [after, steps, tail, Option.map_some, Option.map_some, List.map_append, List.map_map, List.map_map]
  refine congrArg some (congrArg (· ++ _) (List.map_congr_left fun s _ => ?_))
  cases s <;> rfl

/-- Marking the parts a body reaches keeps the steps the row names. -/
theorem reached_code (r : RowRegion) : r.reached.code = r.code := by
  have marked : ∀ s : SRowSelection, s.atBody.code = s.code := by
    intro s
    cases s with
    | window p =>
      show SRowSelection.code (if _ then SRowSelection.reached p else .window p) = _
      split <;> rfl
    | _ => rfl
  have rest : ∀ l : List (SRowSelection × SPath),
      stepsCode ((l.map fun x => (x.1.atBody, x.2)).flatMap fun x => .inr x.1 :: x.2.map .inl) =
        stepsCode (l.flatMap fun x => .inr x.1 :: x.2.map .inl) := by
    have path : ∀ (q : SPath) (a b : List DeclaredStep), stepsCode a = stepsCode b →
        stepsCode (q.map .inl ++ a) = stepsCode (q.map .inl ++ b) := by
      intro q a b same
      induction q with
      | nil => exact same
      | cons s q ih => exact congrArg (Option.map (s.code :: ·)) ih
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
      show (x.1.atBody.code.bind fun here => (stepsCode (x.2.map .inl ++ _)).map (here ++ ·)) =
        (x.1.code.bind fun here => (stepsCode (x.2.map .inl ++ _)).map (here ++ ·))
      rw [marked, path x.2 _ _ ih]
  have whole : stepsCode r.reached.after = stepsCode r.after := by
    show (r.selection.atBody.code.bind fun here => (stepsCode (r.suffix.map .inl ++ _)).map (here ++ ·)) =
      (r.selection.code.bind fun here => (stepsCode (r.suffix.map .inl ++ _)).map (here ++ ·))
    have path : ∀ (q : SPath), stepsCode (q.map .inl ++ (r.rest.map fun x => (x.1.atBody, x.2)).flatMap
        fun x => .inr x.1 :: x.2.map .inl) = stepsCode (q.map .inl ++ r.rest.flatMap fun x => .inr x.1 :: x.2.map .inl) := by
      intro q
      induction q with
      | nil => exact rest r.rest
      | cons s q ih => exact congrArg (Option.map (s.code :: ·)) ih
    rw [marked]
    show (r.selection.code.bind fun here => (stepsCode (r.suffix.map .inl ++ (r.rest.map fun x => (x.1.atBody, x.2)).flatMap
        fun x => .inr x.1 :: x.2.map .inl)).map (here ++ ·)) = _
    rw [path r.suffix]
  exact congrArg (Option.map (r.path.map SStep.code ++ ·)) whole

variable {σ : StateSetting} {info : CallInfo σ} {canon : String → String}

/-- Agreement is needed only for the actual positions used in this region. -/
def Supplies (info : CallInfo σ) (canon f : String → String) (xs : List String) : Prop :=
  ∀ x ∈ xs, (info.values.lookup x).map canon = some (f x)

private theorem path_subst {f : String → String} (p : SPath)
    (ok : Supplies info canon f p.subscripts) :
    p.placed (fun x => (info.values.lookup x).map canon) = some (p.map (SStep.rename f)) := by
  unfold SPath.placed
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
      simp [eq, SStep.rename]
    | _ => rfl

private theorem selection_subst {f : String → String} (s : SRowSelection) (ok : Supplies info canon f s.positions) :
    s.placed (fun x => (info.values.lookup x).map canon) = some (s.rename f) := by
  cases s with
  | interval l u =>
    have lo := ok l List.mem_cons_self
    have hi := ok u (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SRowSelection.placed, lo, hi, Option.bind_some, Option.map_some, SRowSelection.rename]
  | segment i | page i =>
    have pos := ok i List.mem_cons_self
    simp only [SRowSelection.placed, pos, Option.map_some, SRowSelection.rename]
  | _ => rfl

private theorem rest_subst {f : String → String} : ∀ (l : List (SRowSelection × SPath)),
    Supplies info canon f (l.flatMap fun x => x.1.positions ++ x.2.subscripts) →
    l.mapM (fun x => (x.1.placed fun y => (info.values.lookup y).map canon).bind fun s =>
      (x.2.placed fun y => (info.values.lookup y).map canon).map (s, ·)) =
        some (l.map fun x => (x.1.rename f, x.2.map (SStep.rename f)))
  | [], _ => rfl
  | x :: l, ok => by
    have here : ∀ n ∈ x.1.positions ++ x.2.subscripts, (info.values.lookup n).map canon = some (f n) :=
      fun n hn => ok n (by rw [List.flatMap_cons]; exact List.mem_append_left _ hn)
    rw [List.mapM_cons, rest_subst l fun n hn => ok n (by rw [List.flatMap_cons]; exact List.mem_append_right _ hn),
      selection_subst x.1 fun n hn => here n (List.mem_append_left _ hn),
      path_subst x.2 fun n hn => here n (List.mem_append_right _ hn)]
    rfl

/-- A supplied entry survives filterMap. This also covers a segment's
index and both ends of a range, and each selection after the first. -/
theorem actual {x ref : String} {r : RowRegion} {f : String → String}
    (root : info.refs.lookup x = some ref) (ok : Supplies info canon f r.positions) :
    info.actualWrite canon (x, r) = some (canon ref,
      if (σ.rowOp info.callee).isSome then r.rename f else (r.rename f).reached) := by
  have path := path_subst (info := info) (canon := canon) (f := f) r.path
    fun n hn => ok n (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  have selection := selection_subst (info := info) (canon := canon) (f := f) r.selection
    fun n hn => ok n (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hn)))
  have suffix := path_subst (info := info) (canon := canon) (f := f) r.suffix
    fun n hn => ok n (List.mem_append_left _ (List.mem_append_right _ hn))
  have rest := rest_subst (info := info) (canon := canon) (f := f) r.rest
    fun n hn => ok n (List.mem_append_right _ hn)
  unfold CallInfo.actualWrite
  refine Option.bind_eq_some_iff.mpr ⟨ref, root, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, path, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, suffix, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_, selection, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, rest, rfl⟩

theorem actual_code {x ref : String} {r : RowRegion} {p : List RStep} {f : String → String}
    (root : info.refs.lookup x = some ref) (ok : Supplies info canon f r.positions)
    (written : writtenAs r p = true) :
    ∃ q, info.actualWrite canon (x, r) = some (canon ref, q) ∧
      q.code = some (p.map (atCall f)) := by
  refine ⟨_, actual root ok, ?_⟩
  split
  · exact substitute_code _ _ (code_of_written written)
  · exact (reached_code _).trans (substitute_code _ _ (code_of_written written))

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
def observed (name : String → String) (e : CallEffect) : Nat × CodePath :=
  let p := e.access.path
  let n := p.steps.length - (e.declared.getD []).length
  (e.arg, { p with steps := p.steps.take n ++ (p.steps.drop n).map (atCall name) })

def expand (i : Nat) (ps : List CodePath) (steps : List RStep) : List (Nat × CodePath) :=
  ps.map fun p => (i, { p with steps := p.steps ++ steps })

/-- Expand the state's actuals in declaration order. The zip is total by
the length equality in actuals_eq. -/
def expanded (b : Boundary T K) (paths : Nat → String → List CodePath)
    (ds actuals : List (String × RowRegion)) : List (Nat × CodePath) :=
  (ds.zip actuals).flatMap fun ((x, _), (ref, r)) =>
    let i := (b.params.findIdx? (·.name == x)).getD b.params.length
    expand i (paths i ref) (r.code.getD [])

def fromEntry (b : Boundary T K) (args : List CallArg) (name : String → String)
    (d : String × List RStep) : List (Nat × CodePath) :=
  match b.params.findIdx? (·.name == d.1) with
  | none => []
  | some i =>
    match args[i]? with
    | some (.ref ps) => expand i ps (d.2.map (atCall (name ∘ substName b args)))
    | _ => []

theorem actuals_eq (a : ArgumentsRead info canon b args name paths)
    {ds : List (String × RowRegion)} {ps : List (String × List RStep)}
    (formed : Formed b ds) (written : regionsWritten ds ps = true) :
    let actuals := ds.filterMap (info.actualWrite canon)
    actuals.length = ds.length ∧ expanded b paths ds actuals =
      ps.flatMap (fromEntry b args name) := by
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
      exact ⟨trivial, congrArg (HAppend.hAppend _) eq⟩

private theorem at_subst (b : Boundary T K) (args : List CallArg)
    (name : String → String) (s : RStep) :
    atCall name (substStep b args s) = atCall (name ∘ substName b args) s := by
  cases s <;> rfl

private theorem observed_path (b : Boundary T K) (args : List CallArg)
    (name : String → String) (i : Nat) (p : CodePath) (steps : List RStep) (w : Bool) :
    observed name { arg := i, declared := some steps, access :=
      { write := w, path := { p with steps := p.steps ++ steps.map (substStep b args) } } } =
      (i, { p with steps := p.steps ++ steps.map (atCall (name ∘ substName b args)) }) := by
  have same : (atCall name ∘ substStep b args) = atCall (name ∘ substName b args) :=
    funext (at_subst b args name)
  simp [observed, List.map_map, same]

/-- Project the declared effects of one category, optionally restricted
to an argument. Values used in the actual prefix are unchanged. -/
theorem from_entries (b : Boundary T K) (args : List CallArg)
    (name : String → String) (cat : Cat) (keep : Nat → Bool) :
    (((b.substRow args).filter fun e => e.access.write == (cat == .writes) && keep e.arg).map
      (observed name)) =
    ((b.entriesOf cat).filter fun d => keep ((b.params.findIdx? (·.name == d.1)).getD b.params.length)).flatMap
      (fromEntry b args name) := by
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
          (observed name) := by
  obtain ⟨len, eq⟩ := actuals_eq a formed (Bool.and_eq_true_iff.mp regions).2
  refine ⟨len, eq.trans ?_⟩
  have all := from_entries b args name .writes (fun _ => true)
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
        (observed name) := by
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp regions).1 x hx
  obtain ⟨len, eq⟩ := actuals_eq a formed here
  refine ⟨len, eq.trans ?_⟩
  have all := from_entries b args name .reads (· == i)
  simpa [at_param hi, show (Cat.reads == Cat.writes) = false from rfl] using all.symm

end Kernel.CallPlaces
