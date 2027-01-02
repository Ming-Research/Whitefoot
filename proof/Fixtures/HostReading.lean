import Fixtures.ProgramFilesDefs
import Whitefoot.ReadProgram.HostDeclared
import Fixtures.SuppliedCallConditions
import Whitefoot.CallProof.Walks

/-!
# What the reading gives of a host call (#2385)

`HostInterpreted`, a field of `SitePremises.hostRead`, asks of each row that calls
the host that the boundary chapter 9 has of the function list what its
declaration reads and writes (`SuppliedRegions`), and that the paths of the site
lead to the operands (`Interpreted`). Here both are proved of the row that calls
`std::probe::stir` in a linked program that runs, with the operands, the
declaration and the store of that very row. The operands meet what
`HostInterpreted` supposes of them: the names, types and modes of the
declaration, the owned values of the control, and `Captures`. The declaration
is refused where the boundary writes through the other parameter.

The clauses of `HostDeclared` compare the same declaration with itself here
(`clauses_agree`). Its condition on the body chapter 7 gives the function
(`HostReferenceParameters`) is checked below on the actual read_at declaration and ownership body.
-/

namespace HostCallReading

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions RegionReads
open Kernel.DescribeProof.EntryArguments

local instance : DecidableEq Ty := Ty.decEq
local instance (p : Prog) : DecidableEq p.setting.Ty := inferInstanceAs (DecidableEq MT)
local instance : TypeSys Ty := L3.typeSys (Inventory.of []) (fun _ _ _ => [])

/-! ## Whole places -/

/-- Resolution of a path with no step, the only paths the call has. -/
def wholePlaces (I : ChapterInput) : OverlapAt Ty where
  tc := I.cells
  opened := []
  pr _ := false
  resolve path := match path.steps with
    | [] => some (.path ⟨path.root, []⟩)
    | _ => none

theorem whole_of {I : ChapterInput} {c : CodePath} {l : Loc Ty} (h : (wholePlaces I).resolve c = some l) :
    c.steps = [] ∧ l = .path ⟨c.root, []⟩ := by
  obtain ⟨root, steps⟩ := c
  cases steps with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons => cases h

def hostView (p : Prog) : Realization Ty SourcePt where
  site _ := none
  entry _ := none
  states _ _ := wholePlaces p.input
  val _ _ _ := 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1

/-! ## The regions of a declaration -/

/-- Each entry of the row at the parameter names the whole of it, and
the boundary has the same entry. -/
def wholeRow (b : Boundary Ty RelClause) (d : FormalReads) : Bool :=
  d.mode.isNone && d.requirements.isEmpty && d.postconditions.isEmpty &&
    d.reads.all (fun r => decide (r = { path := [] } ∧ ∃ e ∈ b.row, e.root = d.parameter ∧ e.steps = [])) &&
    d.writes.all fun r => decide (r = { path := [] } ∧
      ∃ e ∈ b.row, e.root = d.parameter ∧ e.steps = [] ∧ (e.cat == .writes) = true)

theorem whole_listed (I : ChapterInput) {b : Boundary Ty RelClause} {d : FormalReads} (ty : I.chapterSetting.Ty)
    (t : Ty) (ok : wholeRow b d = true) : EntryListed I.chapterSetting I.cells b (wholePlaces I) d ty t := by
  simp only [wholeRow, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨mode, requirements⟩, postconditions⟩, reads⟩, writes⟩ := ok
  have whole : ∀ r ∈ d.rows, r = { path := [] } := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact (reads r mem).1
    · exact (writes r mem).1
  have goes : ∀ idx val, RegionReads.Goes I.chapterSetting I.cells d idx val ty t [] [] := by
    intro idx val
    unfold RegionReads.Goes
    rw [mode]
    exact ⟨.cut _ _, .nil _⟩
  have ends : ∀ val, Whole val ([] : ObservationPath) ([] : List (StepR Ty)) := fun val =>
    ⟨rfl, fun _ => List.not_mem_nil, fun _ => List.not_mem_nil, fun i z a s h => by simp at h⟩
  refine ⟨?_, ?_, ?_, fun h => by rw [mode] at h; cases h⟩
  · intro eval val _ r mem
    by_cases written : r ∈ d.writes
    · obtain ⟨rfl, e, inRow, root, steps, cat⟩ := writes r written
      exact ⟨e, inRow, root, fun _ => cat, (congrArg (writtenAs { path := [] }) steps).trans rfl, [],
        (congrArg (fun ss => (wholePlaces I).resolve ⟨.refParam d.parameter, ss⟩) steps).trans rfl, goes _ _,
        fun _ => ⟨goes _ _, fun _ => ends val, fun h => nomatch h⟩⟩
    · have read : r ∈ d.reads := (List.mem_append.mp mem).resolve_right written
      obtain ⟨rfl, e, inRow, root, steps⟩ := reads r read
      exact ⟨e, inRow, root, fun h => absurd h written, (congrArg (writtenAs { path := [] }) steps).trans rfl, [],
        (congrArg (fun ss => (wholePlaces I).resolve ⟨.refParam d.parameter, ss⟩) steps).trans rfl, goes _ _,
        fun h => absurd h written⟩
  · intro eval val _ r mem
    simp [FormalReads.regions, clausesOf, FormalReads.rows, requirements, postconditions] at mem
  · intro r mem
    rw [whole r mem]
    exact RowRegion.selects_plain rfl rfl rfl _

variable {p : Prog} {sig : EntrySig p.setting} {b : Boundary Ty RelClause}

def wholeRegions (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) : Bool :=
  sig.params.all fun (x, _, ref) => !ref ||
    (decide (∃ a ∈ b.params, a.name = x) && wholeRow b (formalReads p.setting sig x))

theorem regions_of (views : windowDeclaration p sig b = true) (regions : wholeRegions p sig b = true) :
    SuppliedRegions sig MT.owned b (wholePlaces p.input) := by
  obtain ⟨views, modes⟩ := windowDeclaration_sound views
  refine ⟨views, modes, ?_⟩
  intro x ty mem
  have ok := List.all_eq_true.mp regions (x, ty, true) mem
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨a, ha, name⟩, row⟩ := ok
  exact ⟨a.type, ⟨a, ha, name, rfl⟩, views.types (x, ty, true) mem a ha name.symm, whole_listed p.input _ _ row⟩

/-- A boundary that writes through other parameters than the declaration is
refused, whatever the types and the resolution. -/
theorem other_writes (differ : (p.setting.rowWrites sig.fn).map (fun w => (w.1, w.2.rowTokens)) ≠
    (b.rowEntries .writes).map fun e => (e.1, some e.2)) (tyOf : Ty → p.setting.Ty) (o : OverlapAt Ty) :
    ¬ SuppliedRegions sig tyOf b o :=
  fun regions => differ regions.views.writes

/-! ## The operands of the row -/

/-- The first path the site has for a parameter. -/
def chosenPath (b : Boundary Ty RelClause) (args : List CallArg) (x : String) : CodePath :=
  match b.argument args x with
  | some (.ref (path :: _)) => path
  | _ => ⟨.refParam x, []⟩

def someArgument : CallArg → Bool
  | .ref [] => false
  | _ => true

/-- The type of each root an operand lies at, by its parameter. -/
def rootTy (b : Boundary Ty RelClause) (params : List (RootEntry p.setting.toRelSetting)) (r : Root) : Option Ty :=
  params.findSome? fun e => match e.held with
    | .ref q _ => if q.root == r then (b.params.find? (·.name == e.name)).map (·.type) else none
    | _ => none

/-- A reference is to the whole of the binding its argument names, which holds
an integer of the parameter's type. -/
def operandHeld (cells : TypeCells Ty) (b : Boundary Ty RelClause) (args : List CallArg) (act : ActId) (s : Store)
    (rt : Root → Option Ty) (e : RootEntry p.setting.toRelSetting) : Bool :=
  match e.held with
  | .owned _ => true
  | .range .. => false
  | .ref q _ =>
    match b.argument args e.name with
    | some (.ref [⟨.binding y, []⟩]) => decide (q = Place.binding act y) &&
        (match s.get? q with
        | some (.owned (.int bits signed n)) => b.params.all fun a => a.name != e.name ||
            (decide (rt q.root = some a.type) && fitsF cells 1 a.type (.int bits signed n) [])
        | _ => false)
    | _ => false

theorem operand_of {cells : TypeCells Ty} {args : List CallArg} {act : ActId} {s : Store} {rt : Root → Option Ty}
    {e : RootEntry p.setting.toRelSetting} {u : Sel} (h : operandHeld cells b args act s rt e = true)
    (sel : e.held.sel? = some u) :
    ∃ y ks bits signed n, e.held = .ref (Place.binding act y) ks ∧ u = .one (Place.binding act y) ∧
      b.argument args e.name = some (.ref [⟨.binding y, []⟩]) ∧
      s.get? (Place.binding act y) = some (.owned (.int bits signed n)) ∧
      ∀ a ∈ b.params, a.name = e.name → rt (Place.binding act y).root = some a.type ∧
        fitsF cells 1 a.type (.int bits signed n) [] = true := by
  unfold operandHeld at h
  split at h
  · rename_i eq
    rw [eq] at sel
    cases sel
  · cases h
  · rename_i q ks eq
    rw [eq] at sel
    split at h
    · rename_i y found
      obtain ⟨place, value⟩ := Bool.and_eq_true_iff.mp h
      have place := of_decide_eq_true place
      subst q
      split at value
      · rename_i bits signed n stored
        refine ⟨y, ks, bits, signed, n, eq, (Option.some.inj sel).symm, found, stored, ?_⟩
        intro a ha name
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp value a ha) with other | ok
        · rw [name] at other
          simp at other
        · obtain ⟨typed, fits⟩ := Bool.and_eq_true_iff.mp ok
          exact ⟨of_decide_eq_true typed, fits⟩
      · cases value
    · cases h

/-- No entry of the declaration names a position. -/
def noPositions (p : Prog) (sig : EntrySig p.setting) : Bool :=
  (entryRoots p.setting sig).known.all fun (_, d) =>
    d.rows.all (fun r => decide (r = { path := [] })) && d.requirements.isEmpty && d.postconditions.isEmpty

theorem interpreted_of {m : Machine SourcePt} {f : Frame SourcePt} {site : CallSite}
    {params : List (RootEntry p.setting.toRelSetting)} (fn : String) (i : Nat)
    (positions : noPositions p sig = true) (clauses : b.contractReads.isEmpty = true)
    (rows : b.row.all (·.steps.isEmpty) = true)
    (single : sig.params.all (fun q => (sig.ranges.lookup q.1).isNone) = true)
    (given : site.args.all someArgument = true)
    (operands : params.all (operandHeld p.input.cells b site.args f.readAct m.store (rootTy b params)) = true) :
    Interpreted (hostView p) m f fn i site b sig MT.owned (wholePlaces p.input) params := by
  have operand : ∀ x u, targetOf (σ := p.setting) params x = some u → ∃ e : RootEntry p.setting.toRelSetting,
      e.name = x ∧ e.held.sel? = some u ∧
      operandHeld p.input.cells b site.args f.readAct m.store (rootTy b params) e = true := by
    intro x u target
    unfold targetOf at target
    obtain ⟨e, found, sel⟩ := Option.bind_eq_some_iff.mp target
    have hit := List.find?_some found
    exact ⟨e, eq_of_beq hit, sel, List.all_eq_true.mp operands e (List.mem_of_find?_eq_some found)⟩
  have plain : ∀ r d, (r, d) ∈ (entryRoots p.setting sig).known → (∀ row ∈ d.rows, row = { path := [] }) ∧
      d.requirements = [] ∧ d.postconditions = [] := by
    intro r d mem
    have ok := List.all_eq_true.mp positions (r, d) mem
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
    exact ⟨ok.1.1, ok.1.2, ok.2⟩
  refine ⟨rootTy b params, fun _ => 0, chosenPath b site.args, ⟨?_, ?_, ?_⟩, ?_, ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro r d _ w c q _ leads k step t n sym found
    rw [(whole_of leads).1] at found
    simp at found
  · intro r d mem row inRow n named
    rw [(plain r d mem).1 row inRow] at named
    exact (List.not_mem_nil (show n ∈ ([] : List String) from named)).elim
  · intro r d mem region listed
    obtain ⟨_, requirements, postconditions⟩ := plain r d mem
    simp [FormalReads.regions, clausesOf, FormalReads.rows, requirements, postconditions] at listed
  · intro x ty mem a ha name e y q found _ _ sel
    have hit := List.find?_some found
    have named : e.name = x := eq_of_beq hit
    have none_ : sig.ranges.lookup x = none :=
      Option.isNone_iff_eq_none.mp (List.all_eq_true.mp single (x, ty, true) mem)
    obtain ⟨z, ks, bits, signed, n, held, rfl, _, stored, typed⟩ :=
      operand_of (List.all_eq_true.mp operands e (List.mem_of_find?_eq_some found)) sel
    obtain ⟨root, fits⟩ := typed a ha (name.trans named.symm)
    refine ⟨a.type, by simp [none_], ?_, ?_, ?_⟩
    · intro base es keys eq
      rw [held] at eq
      cases eq
    · intro w inside c t v cover address owned
      obtain rfl := List.mem_singleton.mp (show w ∈ [Place.binding f.readAct z] from inside)
      obtain ⟨sameRoot, rest, path⟩ := StateProof.covers_iff.mp cover
      have at_ : c = ⟨(Place.binding f.readAct z).root, (Place.binding f.readAct z).path ++ rest⟩ := by
        obtain ⟨cRoot, cPath⟩ := c
        have sameRoot : cRoot = (Place.binding f.readAct z).root := sameRoot
        have path : (Place.binding f.readAct z).path ++ rest = cPath := path
        rw [sameRoot, path]
      have here : ownedAt m.store (Place.binding f.readAct z) = some (.int bits signed n) := by
        unfold ownedAt
        rw [stored]
      rw [at_] at owned address
      rw [StateProof.ownedAt_suffix, here] at owned
      cases rest with
      | cons =>
        have gone : (none : Option Owned) = some v := owned
        cases gone
      | nil =>
        obtain rfl : Owned.int bits signed n = v := Option.some.inj owned
        have same : (rootTy b params (Place.binding f.readAct z).root).bind (fun t => some t) = some t := address
        rw [root] at same
        cases same
        exact ⟨1, fits⟩
    · intro w inside
      obtain rfl := List.mem_singleton.mp (show w ∈ [Place.binding f.readAct z] from inside)
      refine .inl ?_
      exact congrArg (fun o => o.bind fun t => some t) root
  · intro x paths argument
    cases paths with
    | nil =>
      obtain ⟨k, _, at_⟩ := Option.bind_eq_some_iff.mp argument
      have bad := List.all_eq_true.mp given _ (List.mem_of_getElem? at_)
      cases bad
    | cons path rest =>
      unfold chosenPath
      rw [argument]
      exact List.mem_cons_self
  · intro x u target
    obtain ⟨e, named, sel, ok⟩ := operand x u target
    obtain ⟨y, _, _, _, _, _, rfl, argument, _⟩ := operand_of ok sel
    rw [named] at argument
    have stands := CallProof.stands_of_steps (tc := p.input.cells) (val := (hostView p).val m f) (st := m.store)
      (act := f.readAct) (r := .binding y) (ts := ([] : List (StepR Ty))) (z := .one (Place.binding f.readAct y))
      (x := .one (Place.binding f.readAct y)) List.not_mem_nil rfl rfl
    refine ⟨_, .path ⟨.binding y, []⟩, .one (Place.binding f.readAct y), argument, ?_,
      ⟨stands.1, rfl, stands.2⟩, Sel.IsPrefix.refl _⟩
    show (wholePlaces p.input).resolve (chosenPath b site.args x) = _
    unfold chosenPath
    rw [argument] <;> rfl
  · intro c x ts leads
    exact (RPlace.mk.inj (Loc.path.inj (whole_of leads).2)).1.symm
  · intro w c q x ts l compared root leads chosen
    cases compared with
    | read rd own mem =>
      rw [List.isEmpty_iff.mp clauses] at mem
      cases mem
    | row entry mem =>
      have steps : entry.steps = [] := List.isEmpty_iff.mp (List.all_eq_true.mp rows entry mem)
      obtain rfl : ts = [] := (RPlace.mk.inj (Loc.path.inj (whole_of leads).2)).2
      obtain rfl : entry.root = x := SRoot.refParam.inj root
      obtain ⟨start, rfl⟩ := whole_of chosen
      refine ⟨[], trivial, rfl, ?_, fun k => ⟨0, ?_⟩⟩
      · show (wholePlaces p.input).resolve ⟨(chosenPath b site.args entry.root).root,
          (chosenPath b site.args entry.root).steps ++ entry.steps.map (substStep b site.args)⟩ = _
        rw [start, steps] <;> rfl
      · cases k <;> rfl

/-! ## What the premise supposes of the operands -/

def capturesHeld (p : Prog) (sig : EntrySig p.setting) (s : Store) (params : List (RootEntry p.setting.toRelSetting)) :
    Bool :=
  sig.params.all fun (x, ty, ref) => !ref ||
    match params.find? (fun a => a.name == x) with
    | some e => decide (@Eq p.setting.Ty e.ty ty) &&
        (match e.held with
        | .ref q ks => (p.setting.referent ty).all fun t =>
            captureTyped p.setting t (sig.ranges.lookup x) s q (.ref q ks)
        | _ => false)
    | none => false

theorem captures_of {s : Store} {params : List (RootEntry p.setting.toRelSetting)}
    (h : capturesHeld p sig s params = true) : Captures sig s params := by
  intro x ty mem t refers
  have ok := List.all_eq_true.mp h (x, ty, true) mem
  simp only [Bool.not_true, Bool.false_or] at ok
  split at ok
  · rename_i e found
    obtain ⟨same, held⟩ := Bool.and_eq_true_iff.mp ok
    have same : @Eq p.setting.Ty e.ty ty := of_decide_eq_true same
    split at held
    · rename_i q ks eq
      rw [refers] at held
      exact ⟨e, .one q, q, found, same, by rw [eq]; exact held, by rw [eq]; rfl⟩
    · cases held
  · cases ok

/-- The clauses of `HostDeclared` at a declaration the caller itself reads. -/
theorem clauses_agree (d : DeclaredFn p.setting) (fn : String) : ParameterClausesAgree (d.sig fn) d :=
  fun _ _ _ _ _ => rfl

/-! ## The row of a run -/

/-- `HostInterpreted` at one row: its premises on the operands, then what it
concludes, with the resolution given here. -/
def RowRead (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) (m : Machine SourcePt)
    (f : Frame SourcePt) (site : CallSite) (args : List Owned) (params : List (RootEntry p.setting.toRelSetting)) : Prop :=
  (HostValuesAgree params args ∧ Captures sig m.store params) ∧
    SuppliedRegions sig MT.owned b (wholePlaces p.input) ∧
    Interpreted (hostView p) m f "main" 2 site b sig MT.owned (wholePlaces p.input) params

private def certify (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) (m : Machine SourcePt)
    (f : Frame SourcePt) (site : CallSite) (args : List Owned) (params : List (RootEntry p.setting.toRelSetting)) :
    Option (PLift (RowRead p sig b m f site args params)) :=
  if values : HostValuesAgree params args then
    if captured : capturesHeld p sig m.store params = true then
      if views : windowDeclaration p sig b = true then
        if regions : wholeRegions p sig b = true then
          if h : noPositions p sig = true ∧ b.contractReads.isEmpty = true ∧ b.row.all (·.steps.isEmpty) = true ∧
              sig.params.all (fun q => (sig.ranges.lookup q.1).isNone) = true ∧ site.args.all someArgument = true ∧
              params.all (operandHeld p.input.cells b site.args f.readAct m.store (rootTy b params)) = true then
            some ⟨⟨values, captures_of captured⟩, regions_of views regions,
              interpreted_of "main" 2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
          else none
        else none
      else none
    else none
  else none

private def refuse (p : Prog) (sig : EntrySig p.setting) (b : Boundary Ty RelClause) :
    Option (PLift (∀ (tyOf : Ty → p.setting.Ty) (o : OverlapAt Ty), ¬ SuppliedRegions sig tyOf b o)) :=
  if same : (p.setting.rowWrites sig.fn).map (fun w => (w.1, w.2.rowTokens)) =
      (b.rowEntries .writes).map fun e => (e.1, some e.2) then none
  else some ⟨other_writes same⟩

private def refArg (x : String) (i : Nat) : CallArg := .ref [⟨.binding (binderName x [i]), []⟩]

private def stirSite : CallSite := { callee := "std::probe::stir", args := [refArg "x" 0, refArg "y" 1] }

/-- Whether the reading is proved of the row that calls the host, and whether
it is refused, where the boundary is `alter` of the host's own. The operands are
the bindings the site names, with the names and types of the declaration. -/
private def readAt (p : Prog) (alter : Boundary Ty RelClause → Boundary Ty RelClause) : Option (Bool × Bool) := do
  let l ← p.linked
  let d ← p.declared l.src stirSite.callee
  let sig := d.sig stirSite.callee
  let b := alter (← host? stirSite.callee).boundary
  (p.run l).findSome? fun m => (readyOf m).findSome? fun (s, f) => do
    let .ok _ _ (.host fn args _ _ _ _) ← rowOf l m s f | none
    guard (fn == stirSite.callee)
    let params : List (RootEntry p.setting.toRelSetting) :=
      (d.ctx.params.zip stirSite.args).filterMap fun ((x, ty), a) =>
        match a with
        | .ref [⟨.binding y, _⟩] => some ⟨x, .binding f.readAct x, .ref (.binding f.readAct y), ty⟩
        | _ => none
    guard ((params.map fun e => (e.name, e.held.targets.isSome)) == sig.params.map fun q => (q.1, q.2.2))
    return ((certify p sig b m f stirSite args params).isSome, (refuse p sig b).isSome)

#guard readAt stirred id == some (true, false)
-- A boundary that writes through the parameter the declaration only reads.
#guard readAt stirred (fun b => { b with row := b.row.map fun e =>
  { e with root := if e.root == "left" then "into" else "left" } }) == some (false, true)

end HostCallReading

namespace HostCallReading
open Kernel Kernel.ReadProgram ProgramReader
local instance hostBodyEq : DecidableEq Ty := Ty.decEq

/-- Only the static projection is consulted. An ordinary reference and
a contiguous range have distinct run entries, even with an empty destination. -/
private def declaredSlot (ordinal : Nat) (wrongType : Bool) (run : Option Bool)
    (writes : List String) (p : SourceProgram := readBytes) : Option Bool := do
  let r := project (inputs p none 64) p
  let [call] := r.outer.calls | none
  let t ← r.code.base.params.target call.caller call.offset
  let .host name names false := t.kind | none
  guard (t.name == name)
  let (sig, _, _) ← declarationOf? r.built r.outer r.input.chapterSetting some name
  let i ← r.calls.points.bodies.parts.findIdx? (·.1 == name)
  let b ← r.calls.points.bodies.prog[i]?
  guard (r.mapping.name i == name)
  let some ("destination", ty, true) := sig.params[2]? | none
  let v ← r.input.chapterSetting.referent ty
  let a ← MT.ownedTy? v
  let slot ← b.params[ordinal]?
  let observed := parameterTable r (fun _ _ => some true) i
  let expected := (sig.ranges.lookup "destination").map fun _ =>
    (r.input.chapterSetting.entryElement v).isSome
  return names == writes && slot.1 == "destination" && slot.2.2 == .ref &&
    decide (slot.2.1 = if wrongType then Ty.u64 else a) &&
    observed "factory" == none && observed "destination" == expected && expected == run

private def orderedWrites := ["factory", "file", "destination"]

#guard declaredSlot 2 false (some false) orderedWrites == some true
#guard declaredSlot 1 false (some false) orderedWrites == some false
#guard declaredSlot 2 true (some false) orderedWrites == some false
#guard declaredSlot 2 false none orderedWrites == some false
#guard declaredSlot 2 false (some true) orderedWrites == some false
#guard declaredSlot 2 false (some false) ["file", "factory", "destination"] == some false

/-- With the fixture's empty range the branch returns before the call.
The stand-in handles only exercise control flow, as in beforeHost. -/
private def skippedRead := files
  (((readSource.replace "Result<u64, std::io::ReadStop>" "u64").replace "  let x ="
    "  if destination^.len == 0_u64 {\n    return 7_u64;\n  }\n  let x =").replace "return x;" "return 9_u64;")

#guard functionChecks (R skippedRead) skippedRead
#guard declaredSlot 2 false (some false) orderedWrites skippedRead == some true
#guard
  let a := R skippedRead
  match Kernel.runFrom (a.code skippedRead) {} 100 (a.startOf skippedRead (fileStart false)) with
  | .ended [.owned (.int 64 false 7)] m =>
    !m.trace.toList.any fun e => match e.kind with
      | .hostCall .. | .hostNow .. => true
      | _ => false
  | _ => false

end HostCallReading
