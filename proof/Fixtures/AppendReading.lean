import Fixtures.SuppliedCallConditions
import Fixtures.BoundAppend
import Whitefoot.TypeProof.ActualCells
import Whitefoot.OwnProofs.CopiedTarget

/-! # Local reading of the two operands of a linked append -/

namespace SuppliedRowsFixture

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates
open SuppliedCallConditions StateProof.SuppliedComparison
open ComparedCalls (frame argumentsApart_of)
open ComparedCalls.BoundAppend (layoutCheck layout_sound unfrozenWrites unfrozen_sound)
open DescribeProof.EntryArguments RegionReads StateProof.EntryApart

local instance : DecidableEq Ty := Ty.decEq
local instance : TypeSys Ty := L3.typeSys (Inventory.of []) (fun _ _ _ => [])

private def capacity (x : String) := if x == "destination" || x == "to" then 2 else 1

private def localName (x : String) :=
  if x == "destination" then binderName "a" [0] else binderName "b" [1]

private def choose (x : String) : CodePath := ⟨.binding (localName x), []⟩
private def baseLoc (x : String) : Loc Ty := .path ⟨.binding (localName x), []⟩
private def place (x : String) := Place.binding frame.act (localName x)

private def rootType (r : Root) : Option Ty :=
  some (LinkedRegions.window (if r == (place "destination").root then 2 else 1))

private def resolveSteps (path : CodePath) : Option (List (StepR Ty)) :=
  let n := match path.root with
    | .refParam x => capacity x
    | .binding x => if x == binderName "a" [0] then 2 else 1
    | _ => 1
  path.steps.mapM fun s => match s with
    | .measure "len" => some (.measure Layout.len)
    | .measure "cap" => some (.measure Layout.cap)
    | .part w => some (.part (LinkedRegions.window n) w)
    | _ => none

def viewFor (p : SuppliedCallStates.Prog) : OverlapAt Ty :=
  { LinkedRegions.view p.input with
    resolve := fun path => (resolveSteps path).map fun steps => .path ⟨path.root, steps⟩ }

def callerAt (p : SuppliedCallStates.Prog) : Realization Ty Nat :=
  { callerView p with states := fun _ _ => viewFor p }

variable {p : SuppliedCallStates.Prog} {sig : EntrySig p.setting} {b formal : Boundary Ty RelClause}
  {site : CallSite} {m : Machine Nat} {rs : List (RootEntry p.setting.toRelSetting)}

def regionCheck (p : SuppliedCallStates.Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) : Bool :=
  sig.params.all fun (x, _, ref) => !ref ||
    (decide (∃ a ∈ b.params, a.name = x ∧ a.type = LinkedRegions.window (capacity x)) &&
      LinkedRegions.checks p.input (capacity x) b (formalReads p.setting sig x))

private theorem regions (hd : windowDeclaration p sig b = true) (hr : regionCheck p sig b = true) :
    SuppliedRegions sig MT.owned b (viewFor p) := by
  obtain ⟨views, modes⟩ := windowDeclaration_sound hd
  refine ⟨views, modes, ?_⟩
  intro x ty mem
  have ok := List.all_eq_true.mp hr (x, ty, true) mem
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨a, ha, name, same⟩ := ok.1
  refine ⟨_, ⟨a, ha, name, same⟩, ?_, LinkedRegions.listed p.input (capacity x)
    (o := viewFor p) ⟨rfl, rfl, fun _ => rfl⟩ ok.2⟩
  rw [← same]
  exact views.types (x, ty, true) mem a ha name.symm

private theorem lawful (p : SuppliedCallStates.Prog) : LawfulCells (viewFor p).tc :=
  actualCells_lawful p.input.inv L3.segmentOps.lengths

private theorem fit_below {s : Store} {z : Place} {t : Ty}
    (fit : holdsFitExcept (viewFor p).tc s t z [] = true)
    (addr : RowEdit.addressTy (viewFor p).tc s rootType z = some t)
    (c : Place) (u : Ty) (v : Owned) (cov : z.covers c = true)
    (atC : RowEdit.addressTy (viewFor p).tc s rootType c = some u)
    (got : ownedAt s c = some v) : ∃ n, fitsF (viewFor p).tc n u v [] = true := by
  have get : s.get? c = some (.owned v) := by
    unfold ownedAt at got
    split at got
    · cases got; assumption
    · cases got
  have held : s.holds c = true := by simp [Store.holds, get]
  have pre : ∀ n, n < c.path.length → s.holds ⟨c.root, c.path.take n⟩ = true := by
    intro n _
    apply RowHeldFit.holds_of_below (r := c.path.drop n)
    simpa [Place.below] using held
  have small := RowHeldFit.project (lawful p) fit addr atC cov pre (.inl held)
  unfold holdsFitExcept at small
  rw [get] at small
  exact ⟨v.size + 1, small⟩

/-- Check the actual roots, their declared types and the fit of the
referents before any comparison. -/
private def inputs (p : SuppliedCallStates.Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause)
    (s : Store) (rs : List (RootEntry p.setting.toRelSetting)) : Bool :=
  (rs.all fun e => decide (e.held = .ref (place e.name))) &&
  sig.params.all fun (x, ty, _) =>
    (sig.ranges.lookup x).isNone &&
    ((rs.find? (fun e => e.name == x)).any fun e =>
      MT.same e.ty ty &&
      (p.setting.referent ty).any fun t => captureTyped p.setting t (sig.ranges.lookup x) s (place x) e.held) &&
    b.params.all fun a => a.name != x ||
      (decide (RowEdit.addressTy (viewFor p).tc s rootType (place x) = some a.type) &&
        holdsFitExcept (viewFor p).tc s a.type (place x) [])

private theorem held_at {x : String} {e : RootEntry p.setting.toRelSetting}
    (h : inputs p sig b m.store rs = true) (found : rs.find? (fun e => e.name == x) = some e) :
    e.held = .ref (place x) := by
  have eq := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 e
    (List.mem_of_find?_eq_some found))
  have named := List.find?_some found
  rwa [eq_of_beq named] at eq

private theorem captured (h : inputs p sig b m.store rs = true) : Captures sig m.store rs := by
  intro x ty mem t ref
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (x, ty, true) mem
  have found := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  cases eq : rs.find? (fun e => e.name == x) with
  | none => rw [eq] at found; cases found
  | some e =>
    simp only [eq, Option.any_some, ref, Bool.and_eq_true] at found
    exact ⟨e, .one (place x), place x, rfl, (MT.same_iff e.ty ty).mp found.1, found.2, by rw [held_at h eq]; rfl⟩

private theorem operand_types (h : inputs p sig b m.store rs = true) :
    OperandTypes sig MT.owned b (viewFor p) rootType m.store rs := by
  intro x ty mem a ha name e y q found _ _ sel
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (x, ty, true) mem
  have typed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a ha
  simp only [name, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at typed
  have none_ := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have eq := held_at h found
  rw [eq] at sel
  change some (Sel.one (place x)) = some y at sel
  cases sel
  refine ⟨a.type, by rw [none_]; rfl, ?_, ?_, ?_⟩
  · intro _ _ _ bad
    rw [eq] at bad
    cases bad
  · intro z hz
    cases List.mem_singleton.mp hz
    exact fit_below (p := p) typed.2 typed.1
  · intro z hz
    cases List.mem_singleton.mp hz
    exact .inl typed.1

/-- The append declaration has no symbolic indices. Check every observation
of its finite regions against the actual held value. -/
private def observations (p : SuppliedCallStates.Prog) (sig : EntrySig p.setting)
    (s : Store) (rs : List (RootEntry p.setting.toRelSetting)) : Bool :=
  (entryRoots p.setting sig).known.all fun (_, d) =>
    let idx := entryIndex p.setting sig s rs d
    let clauses := (clausesOf d).regions p.setting idx true
    (positionTerms p.setting d).isEmpty && (d.rows.all fun row => row.positions.isEmpty) &&
      (clauses.all fun r => r.all fun step => match step with | .missing => false | _ => true) &&
      ((rs.find? fun e => e.name == d.parameter).any fun e =>
        (p.setting.referent e.ty).any fun ty =>
          (d.rows.all fun row => (shown p.setting idx s ty e.held (row.region idx)).all (·.typed)) &&
          clauses.all fun r => (shown p.setting idx s ty e.held r).all (·.typed))

private theorem positions (ok : observations p sig m.store rs = true) :
    EntryPositionsRead p.setting b (viewFor p) (fun _ => 0) sig rs m.store where
  positions := by
    intro r d mem w c loc hc res i step t n sym hs ht pair e he
    have h := List.all_eq_true.mp ok (r, d) mem
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.1.1.1] at he
    cases he
  counted := by
    intro r d mem row hr n hn
    have h := List.all_eq_true.mp ok (r, d) mem
    simp only [Bool.and_eq_true] at h
    rw [List.isEmpty_iff.mp (List.all_eq_true.mp h.1.1.2 row hr)] at hn
    cases hn
  known := by
    intro r d mem region hr missing
    have h := List.all_eq_true.mp ok (r, d) mem
    simp only [Bool.and_eq_true] at h
    exact Bool.false_ne_true (List.all_eq_true.mp (List.all_eq_true.mp h.1.2 region hr) .missing missing)

private theorem typed (ok : observations p sig m.store rs = true) (rt : Root → Option Ty) (val : Valuation) :
    ArgumentsTyped sig rs b (viewFor p) rt val m.store (targetOf (σ := p.setting) rs) := by
  intro r d mem e ty _ _ _ found ref _
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (r, d) mem)).2
  simp only [found, ref, Option.any_some, Bool.and_eq_true, List.all_eq_true] at h
  exact h

/-- Each compared path here is one step from a local window. Check both
cuts and the complete resolved suffix, including its storage type. -/
private def suffixCheck (o : OverlapAt Ty) (x : String) (ss : List RStep) (q : CodePath) : Bool :=
  match o.resolve ⟨.refParam x, ss⟩ with
  | some (.path a) => decide (a.steps.length ≤ 1 ∧ o.resolve q = some ((baseLoc x).extend a.steps) ∧
      o.resolve (q.upTo 0) = some (baseLoc x))
  | _ => false

private def suffixes (o : OverlapAt Ty) (b : Boundary Ty RelClause) (site : CallSite) : Bool :=
  (b.row.all fun e => suffixCheck o e.root e.steps
    { choose e.root with steps := (choose e.root).steps ++ e.steps.map (substStep b site.args) }) &&
  b.contractReads.all fun rd => rd.read.isCapturedLength b.params ||
    (pathChoices b (selfArgs b) rd.others).all fun own =>
      let x := rd.read.param
      suffixCheck o x (rd.stepsAt true b (selfArgs b) ((x, ⟨.refParam x, []⟩) :: own))
        { choose x with
          steps := (choose x).steps ++ rd.stepsAt false b site.args
            ((x, choose x) :: b.chosenPaths site.args choose rd.others) }

private theorem cuts {o : OverlapAt Ty} {q : CodePath} {x : String} {ts : List (StepR Ty)}
    (len : ts.length ≤ 1) (full : o.resolve q = some ((baseLoc x).extend ts))
    (zero : o.resolve (q.upTo 0) = some (baseLoc x)) (k : Nat) :
    ∃ n, o.resolve (q.upTo n) = some ((baseLoc x).extend (ts.take k)) := by
  cases k with
  | zero => exact ⟨0, zero⟩
  | succ k =>
    refine ⟨q.steps.length, ?_⟩
    rw [List.take_of_length_le (by omega : ts.length ≤ k + 1)]
    simpa [CodePath.upTo] using full

private def pathsCheck (b : Boundary Ty RelClause) (site : CallSite)
    (rs : List (RootEntry p.setting.toRelSetting)) : Bool :=
  (b.params.all fun a => decide (b.argument site.args a.name = some (.ref [choose a.name]))) &&
    rs.all fun e => decide (b.argument site.args e.name = some (.ref [choose e.name]))

private theorem target {x : String} {u : Sel} (h : inputs p sig b m.store rs = true)
    (eq : targetOf (σ := p.setting) rs x = some u) :
    u = .one (place x) ∧ ∃ e ∈ rs, e.name = x := by
  obtain ⟨e, found, sel⟩ := Option.bind_eq_some_iff.mp eq
  rw [held_at h found] at sel
  have named := List.find?_some found
  exact ⟨(Option.some.inj sel).symm, e, List.mem_of_find?_eq_some found, eq_of_beq named⟩

private theorem directPaths (h : inputs p sig b m.store rs = true)
    (args : pathsCheck (p := p) b site rs = true) (suffix : suffixes (viewFor p) b site = true) :
    DirectPaths (callerAt p) m frame "main" 0 site b (viewFor p) (fun _ => 0) choose
      (targetOf (σ := p.setting) rs) where
  cells := rfl
  chosenArg := by
    intro x ps arg
    obtain ⟨i, hit, _⟩ := Option.bind_eq_some_iff.mp arg
    obtain ⟨lt, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have one := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp args).1 _ (List.getElem_mem lt))
    rw [eq_of_beq named] at one
    rw [one] at arg
    cases arg
    exact List.mem_cons_self
  operand := by
    intro x u eq
    obtain ⟨rfl, e, mem, rfl⟩ := target h eq
    exact ⟨_, baseLoc e.name, .one (place e.name),
      of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp args).2 e mem),
      rfl, ⟨rfl, rfl, rfl⟩, .refl _⟩
  rooted := by
    intro c x ts eq
    change ((resolveSteps c).map fun steps => Loc.path ⟨c.root, steps⟩) = some (.path ⟨.refParam x, ts⟩) at eq
    obtain ⟨_, _, loc⟩ := Option.map_eq_some_iff.mp eq
    exact (RPlace.mk.inj (Loc.path.inj loc)).1
  suffix := by
    intro w c q x ts l origin root resolved loc
    have check : suffixCheck (viewFor p) x c.steps q = true := by
      cases origin with
      | row e mem =>
        cases root
        exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp suffix).1 e mem
      | read rd own mem nc listed =>
        cases root
        have reads := List.all_eq_true.mp (Bool.and_eq_true_iff.mp suffix).2 rd mem
        rw [nc, Bool.false_or] at reads
        exact List.all_eq_true.mp reads own listed
    have eq : (⟨.refParam x, c.steps⟩ : CodePath) = c := by rw [← root]
    unfold suffixCheck at check
    rw [eq, resolved] at check
    obtain ⟨len, full, zero⟩ := of_decide_eq_true check
    have same : baseLoc x = l := Option.some.inj loc
    subst l
    exact ⟨ts, CallProof.from_shapes rfl _, rfl, full, cuts len full zero⟩

/-- A formal cover here either stops at the window or keeps the complete
one-step path. No position can be discarded inside a keyed run. -/
private def coversCheck (o : OverlapAt Ty) (b formal : Boundary Ty RelClause) (site : CallSite) : Bool :=
  b.params.all fun a =>
    (b.substRow site.args ++ footprint b site.args).all fun e =>
      (formal.substRow site.args ++ footprint formal site.args).all fun f =>
        if b.params.findIdx? (·.name == a.name) == some e.arg && covers e f then
          decide (f.access.path = choose a.name) ||
          match o.resolve e.access.path with
          | some (.path u) => decide (u.steps.length ≤ 1 ∧ f.access.path = e.access.path ∧
              o.resolve (f.access.path.upTo 0) = some (baseLoc a.name))
          | _ => false
        else true

private theorem covered (h : inputs p sig b m.store rs = true)
    (ok : coversCheck (viewFor p) b formal site = true) :
    CoverPaths (callerAt p) m "main" 0 site b formal (viewFor p) (fun _ => 0) choose
      (targetOf (σ := p.setting) rs) frame := by
  intro name x l ts us e f hx idx he hf cov loc shape _ res
  obtain ⟨rfl, _⟩ := target h hx
  have same : baseLoc name = l := Option.some.inj loc
  subst l
  obtain ⟨lt, named, _⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
  have atName := List.all_eq_true.mp ok _ (List.getElem_mem lt)
  have hit := List.all_eq_true.mp (List.all_eq_true.mp atName e (List.mem_append.mpr he)) f hf
  simp only [eq_of_beq named, idx, cov, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hit
  rcases Bool.or_eq_true_iff.mp hit with short | full
  · rw [of_decide_eq_true short]
    refine ⟨0, rfl, fun k => ⟨0, ?_⟩, ?_⟩
    · cases k <;> rfl
    intro _ base es stand
    have impossible := stand.2
    change some (Sel.one (place name)) = some (.elems base es) at impossible
    cases impossible
  · change (viewFor p).resolve e.access.path = some ((baseLoc name).extend us) at res
    rw [res] at full
    obtain ⟨len, eq, zero⟩ := of_decide_eq_true full
    have whole : (viewFor p).resolve f.access.path = some ((baseLoc name).extend us) := by rw [eq]; exact res
    refine ⟨us.length, ?_⟩
    rw [List.take_length, ← CallProof.from_length shape, List.take_length]
    exact ⟨whole, cuts len whole zero, fun ne => absurd rfl ne⟩

deriving instance DecidableEq for ComparedPart

/-- Construct the reading before applying the same installation theorem
used by Incoming.apart. Compare whole optional lists across the two
store changes, without assuming that either list exists. -/
def checkedEntry (p : SuppliedCallStates.Prog) (m : Machine Nat) (site : CallSite)
    (b formal : Boundary Ty RelClause) (direct : Bool) (args : List (String × Held))
    (sig : EntrySig p.setting) (evaluated : Store) (arrival : ArrivalAt p.setting) :
    Option (PLift (comparedApart p.setting sig arrival.entry (entryFrame p.setting sig arrival).roots = true)) :=
  let rs := (entryFrame p.setting sig arrival).roots
  let o := viewFor p
  let r := callerAt p
  let front := if direct then b else formal
  if formed : sig.formed then
  if hd : windowDeclaration p sig b then
  if hr : regionCheck p sig b then
  if h : inputs p sig b m.store rs then
  if known : observations p sig m.store rs then
  if argsOk : pathsCheck (p := p) b site rs then
  if suff : suffixes o b site then
  if hj : judged r m site front args then
  if moves : comparisonParts p.setting sig m.store rs = comparisonParts p.setting sig evaluated rs then
  if installed : comparisonParts p.setting sig evaluated rs = comparisonParts p.setting sig arrival.entry rs then
    let finish := fun (reading : ReadAt r m frame "main" 0 site b front sig MT.owned o rs) =>
      some (PLift.up (read_installed (params := rs) (evaluated := evaluated) (arrival := arrival)
        (typed (b := b) (m := m) known) (lawful p) formed (regions hd hr) (captured (m := m) h)
        (argumentsApart_of (r := r) (m := m) (s := site) (b := front) (args := args) hj)
        reading moves installed))
    let paths := directPaths (m := m) (site := site) h argsOk suff
    if same : direct then
      finish ⟨rootType, fun _ => 0, choose, positions (m := m) known, operand_types (m := m) h,
        paths, .inl (by simp [front, same])⟩
    else if agree : agrees b front site.args then
    if cutsOk : coversCheck o b front site then
    if inside : (comparisonParts p.setting sig m.store rs).any
        (fun ps => ps.all fun a => ps.all (layoutCheck a)) then
    if plain : (comparisonParts p.setting sig m.store rs).any unfrozenWrites then
      finish ⟨rootType, fun _ => 0, choose, positions (m := m) known, operand_types (m := m) h,
        paths, .inr ⟨agree, covered (m := m) (site := site) (formal := front) h cutsOk, layout_sound inside, unfrozen_sound plain⟩⟩
    else none
    else none
    else none
    else none
  else none
  else none
  else none
  else none
  else none
  else none
  else none
  else none
  else none
  else none

#print axioms checkedEntry

end SuppliedRowsFixture
