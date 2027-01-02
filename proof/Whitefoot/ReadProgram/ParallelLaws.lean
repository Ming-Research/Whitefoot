module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadRecords.GraphsProof
public import Whitefoot.ChapterSettingLaws
public import Whitefoot.ReadProgram.WindowProof
public import Whitefoot.SiteStates

/-! State laws at a launch and in the independent member reading. -/

@[expose] public section


namespace Kernel

/-- The state laws of the setting of a source, for a lawful input. -/
theorem siteStateLaws {src : Source} (law : (siteInput src).Lawful) :
    StateLaws (siteStateSetting src) := ChapterInput.stateLaws law

theorem sitePayload {src : Source} {t u : MT} {v f : String} {i : Nat}
    (read : (siteStateSetting src).payloadField t v f = some (i, u)) :
    (.payload v f, u) ∈ (siteStateSetting src).partSteps t :=
  ChapterInput.steps_payloads (I := siteInput src) t v f i u read

/-- This includes a source containing only the prelude types, even when
it has functions, loops and arithmetic and the signature cache is empty. -/
theorem siteInput_lawful {src : Source} (simple : src.structs = []) (enums : src.enums = [])
    (linked : src.linked = []) : (siteInput src).Lawful := by
  have inv : (siteInput src).inv = Inventory.of [] := by
    change (SiteTypes.read src).inv = _
    simp [SiteTypes.read, simple, enums, linked]
  have every : (Inventory.of []).decls.all (fun (_, d) => decide ((d.variants.map (·.name)).Nodup ∧
      (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)) = true := by decide +kernel
  have found (id : DeclId) (d : Decl) (h : (siteInput src).inv.find? id = some d) :
      (d.variants.map (·.name)).Nodup ∧ (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup := by
    rw [inv] at h
    obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp h
    subst eq
    exact of_decide_eq_true (List.all_eq_true.mp every e (List.mem_of_find?_eq_some he))
  have no (fn op : String) (h : (siteStateSetting src).rowOp fn = some op) : False := by
    change ((src.linked.lookup fn).bind fun d =>
      if (siteConstruction (SiteTypes.read src).cellsOf.cells d).isSome then some fn else d.operation) = some op at h
    rw [linked] at h
    cases h
  have kinds : (Inventory.of []).decls.all
      (fun (_, d) => !(decide (d.kind = .struct)) || d.variants.isEmpty) = true := by decide +kernel
  have plain : (siteInput src).StructsPlain := by
    intro id d h kind
    rw [inv] at h
    obtain ⟨⟨_, _⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have ok := List.all_eq_true.mp kinds _ (List.mem_of_find?_eq_some he)
    simp at ok
    exact ok.resolve_left (fun other => other kind)
  exact ⟨by rw [inv]; exact ⟨[], rfl⟩, plain, fun i d h => (found i d h).1, fun i d h => (found i d h).2,
    (fun _ h => nomatch (show false = true from h)),
    fun f op _ _ _ _ _ _ _ _ _ h => (no f op h).elim,
    fun f op _ _ _ _ _ _ _ _ _ h => (no f op h).elim⟩

namespace ReadProgram
private theorem programDecls (xs : List (DeclId × Decl))
    (program : ∀ e ∈ xs, ∃ m n, e.1 = .program m n) :
    ∃ own : List (Modules.ModId × String × Decl),
      xs = own.map fun (m, n, d) => (DeclId.program m n, d) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨m, n, h⟩ := program x List.mem_cons_self
    obtain ⟨rest, eq⟩ := ih fun e mem => program e (List.mem_cons_of_mem _ mem)
    exact ⟨(m, n, x.2) :: rest, by simp [← h, ← eq]⟩

private theorem inventoryWithResults (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (extra : List (DeclId × Decl)) (added : ∀ e ∈ extra, ∃ m n, e.1 = .program m n) :
    L3.ProgramInventory ⟨(Inventory.ofProgram pr l3 p).decls ++ extra⟩ := by
  unfold L3.ProgramInventory Inventory.ofProgram Inventory.ofNominals
  dsimp only
  rw [List.append_assoc (Prelude.decls ++ Host.decls)]
  generalize h : List.filterMap _ p.nominals = own
  have fields : ∀ e ∈ own ++ extra, ∃ m n, e.1 = .program m n := by
    intro e he
    rcases List.mem_append.mp he with decl | result
    · rw [← h] at decl
      obtain ⟨⟨m,f,d⟩, _, ok⟩ := List.mem_filterMap.mp decl
      dsimp only at ok
      split at ok <;> cases ok
      exact ⟨_, _, rfl⟩
    · exact added e result
  obtain ⟨ds, eq⟩ := programDecls _ fields
  exact ⟨ds, by rw [eq]⟩

theorem programInventory (g : Given) (p : SourceProgram) : L3.ProgramInventory (builtOf g p).inv := by
  apply inventoryWithResults g.modules g.types (ReadRecords.readProgram p)
    (listDecls (partsOf g p) (builtOf g p).listLengths)
  intro e he
  obtain ⟨c, _, ok⟩ := List.mem_filterMap.mp he
  split at ok <;> cases ok
  exact ⟨_, _, rfl⟩

theorem siteInventory (src : Source) : L3.ProgramInventory (siteInput src).inv := by
  change L3.ProgramInventory (SiteTypes.read src).inv
  unfold SiteTypes.read
  split
  · exact ⟨[], rfl⟩
  · have inv (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
        L3.ProgramInventory (Inventory.ofProgram pr l3 p) := by
      simpa using inventoryWithResults pr l3 p [] (by simp)
    exact inv _ _ _

theorem siteLawful (src : Source) (plain : (siteInput src).StructsPlain)
    (variants : ∀ id d, (siteInput src).inv.find? id = some d → (d.variants.map (·.name)).Nodup)
    (fields : ∀ id d, (siteInput src).inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)
    (records : WindowRecords.RecordRows (siteStateSetting src)) :
    (siteInput src).Lawful := by
  have inv := siteInventory src
  exact ⟨inv, plain, variants, fields, (fun _ h => nomatch (show false = true from h)),
    ChapterInput.row_keeps inv records, ChapterInput.row_changes inv records⟩

theorem programConstNames (b : Built) (o : Outer) (prm : RowParams) :
    ∀ x, ((chapterInput b o prm).consts x).isSome = true →
      ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&'] :=
  constantTable_safe b.constants

theorem programLawful (g : Given) (p : SourceProgram) (prm : RowParams) :
    let b := builtOf g p
    let I := chapterInput b (outerOf b) prm
    I.StructsPlain →
    (∀ id d, b.inv.find? id = some d → (d.variants.map (·.name)).Nodup) →
    (∀ id d, b.inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup) →
    I.Lawful := by
  intro b I plain variants fields
  have inv := programInventory g p
  obtain ⟨keeps, changes⟩ := chapterInput_windows g p prm inv
  exact ⟨inv, plain, variants, fields, programConstNames b (outerOf b) prm, keeps, changes⟩

end ReadProgram
#print axioms ReadProgram.programConstNames
#print axioms siteInput_lawful
#print axioms siteStateLaws
end Kernel

namespace Kernel.ReadProgram

private theorem classSelectors (d : Decl) :
    (classRow d).measures = Rows.struct_.measures ∧
    (classRow d).subscript = Rows.struct_.subscript := by
  unfold classRow
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- Every row inferred from a declaration has the same measure and
subscript columns. For the other types the type itself selects the row. -/
theorem selectors (I J : Inventory) (ty : Ty) :
    (rowOf I ty).measures = (rowOf J ty).measures ∧
    (rowOf I ty).subscript = (rowOf J ty).subscript := by
  have cls (d : Option Decl) :
      (match d with | some e => classRow e | none => Rows.struct_).measures = Rows.struct_.measures ∧
      (match d with | some e => classRow e | none => Rows.struct_).subscript = Rows.struct_.subscript := by
    cases d with
    | none => exact ⟨rfl, rfl⟩
    | some d => exact classSelectors d
  cases ty with
  | named d ts cs fs =>
    simp only [rowOf]
    cases namedRow d cs with
    | some r => exact ⟨rfl, rfl⟩
    | none =>
      have a := cls (I.find? d)
      have b := cls (J.find? d)
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  | int n sign =>
    by_cases a : n = 8
    · subst n; exact ⟨rfl, rfl⟩
    by_cases b : n = 16
    · subst n; exact ⟨rfl, rfl⟩
    by_cases c : n = 32
    · subst n; exact ⟨rfl, rfl⟩
    simp [rowOf]
  | float n =>
    by_cases h : n = 32
    · subst n; exact ⟨rfl, rfl⟩
    simp [rowOf]
  | run b _ => cases b <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- A measure read in independent code uses exactly the same path in
the program state, including when the measure has no path. -/
theorem measureAgreement (I : ChapterInput) (src : Source) (ty : MT) (w : Owned) (m : String) :
    (siteStateSetting src).measurePath ty w m = I.chapterSetting.measurePath ty w m := by
  change (siteInput src).measurePath ty m = I.measurePath ty m
  cases ty with
  | ref | unread => rfl
  | owned t =>
    simp only [ChapterInput.measurePath, ChapterInput.measureCell, measuresOf,
      (selectors (siteInput src).inv I.inv t).1]

theorem selectionShape (I : ChapterInput) (t : Ty) :
    I.chapterSetting.selectsElement (.owned t) =
      (!(rowOf I.inv t).subscript.contains .segmentOffset) := rfl

private theorem refSelection (I : ChapterInput) (k : RefKind) :
    I.chapterSetting.selectsElement (.ref k) = true := rfl

private theorem unreadSelection (I : ChapterInput) (b : Bool) :
    I.chapterSetting.selectsElement (.unread b) = true := rfl

theorem selectionAgreement (I : ChapterInput) (src : Source) (ty : MT) :
    (siteStateSetting src).selectsElement ty = I.chapterSetting.selectsElement ty := by
  unfold siteStateSetting
  cases ty with
  | ref k => exact (refSelection _ k).trans (refSelection _ k).symm
  | unread b => exact (unreadSelection _ b).trans (unreadSelection _ b).symm
  | owned t =>
    exact (selectionShape _ t).trans ((congrArg (fun xs : List SubscriptCell =>
      !xs.contains .segmentOffset) (selectors (siteInput src).inv I.inv t).2).trans (selectionShape I t).symm)

end Kernel.ReadProgram

namespace Kernel.ReadProgram
open WindowRecords

/-- Check the records carried by a linked source against the window table.
Non-window operations cannot return stored windows. -/
def windowRecord (d : LinkedDecl) : Bool :=
  d.operation.all fun name =>
    (windowRows.find? (·.op.spelling == name)).all fun row =>
      decide ((d.params.zipIdx.filterMap fun ((x, mode, _), i) =>
        if mode == .owned then none else some (x, i)) = windowRefs row.op) &&
      decide ((d.effects.filter Prod.fst).map Prod.snd = windowWrites row.op)

/-- An application's instance has a name that no row of the window table has. -/
def applicationNamed (e : String × LinkedDecl) : Bool :=
  e.2.actuals.isNone || (windowRows.find? (·.op.spelling == e.1)).isNone

def windowsRead (src : Source) := src.linked.all fun e => windowRecord e.2 && applicationNamed e

theorem siteRecords {src : Source} (ok : windowsRead src = true) :
    RecordRows (siteStateSetting src) := by
  intro fn name h
  change ((src.linked.lookup fn).bind fun d =>
    if (siteConstruction (SiteTypes.read src).cellsOf.cells d).isSome then some fn else d.operation) = some name at h
  obtain ⟨d, found, op⟩ := Option.bind_eq_some_iff.mp h
  have both : (windowRecord d && applicationNamed (fn, d)) = true :=
    List.all_eq_true.mp ok (fn,d) (ReadRecords.mem_of_lookup found)
  obtain ⟨check, named⟩ := Bool.and_eq_true_iff.mp both
  have plain : windowRows.find? (·.op.spelling == name) = none →
      ∀ os ws r, (siteInput src).rowStored name os = some (ws, r) → ws = [] := by
    intro row os ws r stored
    unfold ChapterInput.rowStored at stored
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp stored
    rw [row] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  by_cases built : (siteConstruction (SiteTypes.read src).cellsOf.cells d).isSome = true
  · rw [ite_eq_left built] at op
    cases op
    refine .inr (plain ?_)
    obtain ⟨c, made⟩ := Option.isSome_iff_exists.mp built
    unfold siteConstruction at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_, actuals, _⟩ := Option.bind_eq_some_iff.mp made
    unfold applicationNamed at named
    rw [show (fn, d).2.actuals = _ from actuals] at named
    simpa using named
  rw [ite_eq_right built] at op
  unfold windowRecord at check
  rw [op] at check
  cases row : windowRows.find? (·.op.spelling == name) with
  | some w =>
    simp only [Option.all_some, row, Bool.and_eq_true, decide_eq_true_eq] at check
    have test := List.find?_some row
    refine .inl ⟨w.op, (beq_iff_eq.mp test).symm, ?_, ?_⟩
    · change ((src.linked.lookup fn).map fun d =>
        d.params.zipIdx.filterMap fun ((x, mode, _), i) =>
          if mode == .owned then none else some (x, i)).getD [] = _
      rw [found]
      exact check.1
    · change (siteInput src).rowWrites fn = _
      simp only [siteInput, found]
      exact check.2
  | none => exact .inr (plain row)

theorem siteLawfulOfRecords (src : Source) (plain : (siteInput src).StructsPlain)
    (variants : ∀ id d, (siteInput src).inv.find? id = some d → (d.variants.map (·.name)).Nodup)
    (fields : ∀ id d, (siteInput src).inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)
    (checked : windowsRead src = true) : (siteInput src).Lawful :=
  siteLawful src plain variants fields (siteRecords checked)

private theorem projected_effects (op : WinOp) :
    Prelude.projectedRow (effects op) = some ((windowWrites op).map fun w => (true, w)) := by
  cases op <;> rfl

/-- The declaration linked for an application has its record's references
and writes, whichever types it is applied to. -/
theorem suppliedLink_record {b : Built} {app : Prelude.Application × Prelude.Specialization} {d : LinkedDecl}
    (mem : app ∈ (outerOf b).apps) (link : suppliedLink app = some d) : windowRecord d = true := by
  obtain ⟨a, s⟩ := app
  obtain ⟨_, z, made, boundary⟩ := listedOrigin mem
  obtain ⟨d₀, linked, rfl⟩ := Option.map_eq_some_iff.mp link
  unfold Prelude.linkedDecl at linked
  obtain ⟨es, row, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  change Prelude.projectedRow s.fn.boundary.row = some es at row
  cases linked
  simp only [windowRecord, encodedDecl, Option.all_some]
  cases found : windowRows.find? (·.op.spelling == a.name) with
  | none => rfl
  | some w =>
    have test := List.find?_some found
    have spelling : a.name = w.op.spelling := (beq_iff_eq.mp test).symm
    rw [spelling] at made
    obtain ⟨refs, effect, _⟩ := specialized made
    rw [boundary, effect, projected_effects] at row
    cases row
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rw [← refs]
      unfold windowParams
      rw [boundary, List.map_map, List.zipIdx_map, List.filterMap_map]
      rfl
    · induction windowWrites w.op with
      | nil => rfl
      | cons x xs ih => simpa using ih

/-- A host function is no operation of the window table. -/
theorem hostLink_record {b : Built} {o : Outer} {n : String} {d : LinkedDecl}
    (link : hostLink b o n = some d) : windowRecord d = true := by
  unfold hostLink at link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨⟨_, _, _⟩, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, linked, link⟩ := Option.bind_eq_some_iff.mp link
  cases link
  unfold Prelude.linkedDecl at linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  cases linked
  rfl

private theorem listed_named {b : Built} {app : Prelude.Application × Prelude.Specialization} {d : LinkedDecl}
    (mem : app ∈ (outerOf b).apps) : applicationNamed (app.1.id, d) = true := by
  unfold applicationNamed
  refine Bool.or_eq_true_iff.mpr (.inr (Option.isNone_iff_eq_none.mpr (List.find?_eq_none.mpr ?_)))
  intro row _ same
  exact listed_apart mem row.op (beq_iff_eq.mp same).symm

theorem hostLink_actuals {b : Built} {o : Outer} {n : String} {d : LinkedDecl}
    (link : hostLink b o n = some d) : d.actuals = none := by
  unfold hostLink at link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨⟨_, _, _⟩, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, linked, link⟩ := Option.bind_eq_some_iff.mp link
  cases link
  unfold Prelude.linkedDecl at linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  cases linked
  rfl

/-- A formal is no operation of the window table. -/
theorem formalLink_record {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty} {c : Callable}
    {d : LinkedDecl} (link : formalLink b o σ toTy c = some d) : windowRecord d = true := by
  unfold formalLink at link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  cases link
  rfl

theorem formalLink_actuals {b : Built} {o : Outer} {σ : StateSetting} {toTy : MT → Option σ.Ty} {c : Callable}
    {d : LinkedDecl} (link : formalLink b o σ toTy c = some d) : d.actuals = none := by
  unfold formalLink at link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  obtain ⟨_, _, link⟩ := Option.bind_eq_some_iff.mp link
  cases link
  rfl

/-- Every declaration that the reader links carries its own record. -/
theorem linked_windows (g : Given) (p : SourceProgram) : windowsRead (builtOf g p).source = true := by
  apply List.all_eq_true.mpr
  rintro ⟨n, d⟩ mem
  rcases List.mem_append.mp mem with outside | formal
  rcases List.mem_append.mp outside with supplied | host
  · obtain ⟨a, listed, row⟩ := List.mem_filterMap.mp supplied
    obtain ⟨d', link, eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    exact Bool.and_eq_true_iff.mpr ⟨suppliedLink_record listed link, listed_named listed⟩
  · obtain ⟨m, _, row⟩ := List.mem_filterMap.mp host
    obtain ⟨d', link, eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    refine Bool.and_eq_true_iff.mpr ⟨hostLink_record link, ?_⟩
    simp [applicationNamed, hostLink_actuals link]
  · unfold formalLinks at formal
    split at formal
    · cases formal
    · obtain ⟨c, _, row⟩ := List.mem_filterMap.mp formal
      obtain ⟨d', link, eq⟩ := Option.map_eq_some_iff.mp row
      cases eq
      refine Bool.and_eq_true_iff.mpr ⟨formalLink_record link, ?_⟩
      simp [applicationNamed, formalLink_actuals link]

theorem sourceRecords (g : Given) (p : SourceProgram) :
    RecordRows (siteStateSetting (builtOf g p).source) :=
  siteRecords (linked_windows g p)

end Kernel.ReadProgram
