module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadRecords.GraphsProof
public import Whitefoot.ChapterSettingLaws
public import Whitefoot.ReadProgram.WindowProof
public import Whitefoot.SiteStates

/-! State laws at a launch and in the independent member reading. -/

@[expose] public section


namespace Kernel

theorem measureInside : ChapterMeasureInside := by
  intro I _ ty a m eq
  change I.measurePath ty m = some [] at eq
  unfold ChapterInput.measurePath at eq
  obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
  cases h

theorem projectionSlots : ChapterProjectionRowSlots := by
  intro I _ ty el a b sel idx he counts
  change I.element ty = some el at he
  change I.rowSlots (I.projectionTy ty) a sel idx = I.rowSlots (I.projectionTy ty) b sel idx
  cases ty with
  | ref | unread => cases he
  | owned t =>
    obtain ⟨_, e, _, h⟩ := ChapterInput.element_spec he
    obtain ⟨rfl, _⟩ := ChapterInput.partMode_some h
    simp only [ChapterInput.projectionTy, he, ChapterInput.rowSlots, MT.isRun, ↓reduceIte, counts]

/-- These are the outstanding chapter laws, independent of a choice of
source or a site. Both chapter inputs use the same proofs. -/
structure PartLaws : Prop where
  ranges : ChapterRanges
  parts : ChapterParts
  replaced : ChapterPartReplaced
  present : ChapterPartPresent
  slots : ChapterSlotsTyped
  entries : ChapterEntriesTyped
  slotInside : ChapterSlotInside
  measured : ChapterMeasurePresent
  equal : ChapterEqualValues

theorem PartLaws.state {I : ChapterInput} (h : PartLaws) (law : I.Lawful) :
    StateLaws I.chapterSetting :=
  ChapterInput.stateLaws law h.ranges h.parts h.replaced measureInside projectionSlots
    h.present h.slots h.entries h.slotInside h.measured h.equal

theorem PartLaws.site {src : Source} (h : PartLaws) (law : (siteInput src).Lawful) :
    StateLaws (siteStateSetting src) := h.state law

theorem sitePayload {src : Source} {t u : MT} {v f : String} {i : Nat}
    (read : (siteStateSetting src).payloadField t v f = some (i, u)) :
    (.payload v f, u) ∈ (siteStateSetting src).partSteps t :=
  ChapterInput.steps_payloads (I := siteInput src) t v f i u read

theorem chapterInts (I : ChapterInput) : I.chapterSetting.toRelSetting.IntsHaveNoParts := by
  intro b s
  refine ⟨ChapterInput.int_no_field (I := I) b s, ChapterInput.int_no_payload (I := I) b s,
    rfl, rfl, ChapterInput.int_no_element (I := I) b s, fun m => ?_⟩
  change ((measuresOf I.inv (.int b s)).find? (·.name == m)).isSome = false
  unfold measuresOf rowOf
  split <;> first | rfl | contradiction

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
    change (src.linked.lookup fn).bind (·.operation) = some op at h
    rw [linked] at h
    cases h
  exact ⟨by rw [inv]; exact ⟨[], rfl⟩, fun i d h => (found i d h).1, fun i d h => (found i d h).2,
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
    (listDecls (partsOf g p) (builtOf g p).callables)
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

theorem siteLawful (src : Source)
    (variants : ∀ id d, (siteInput src).inv.find? id = some d → (d.variants.map (·.name)).Nodup)
    (fields : ∀ id d, (siteInput src).inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)
    (records : WindowRecords.RecordRows (siteStateSetting src)) :
    (siteInput src).Lawful := by
  have inv := siteInventory src
  exact ⟨inv, variants, fields, (fun _ h => nomatch (show false = true from h)),
    ChapterInput.row_keeps inv records, ChapterInput.row_changes inv records⟩

theorem programLawful (g : Given) (p : SourceProgram) (prm : RowParams) :
    let b := builtOf g p
    let I := chapterInput b (outerOf b) prm
    (∀ id d, b.inv.find? id = some d → (d.variants.map (·.name)).Nodup) →
    (∀ id d, b.inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup) →
    (∀ x, (constantTable b.constants x).isSome = true → ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&']) →
    I.Lawful := by
  intro b I variants fields names
  have inv := programInventory g p
  obtain ⟨keeps, changes⟩ := chapterInput_windows g p prm inv
  exact ⟨inv, variants, fields, names, keeps, changes⟩

end ReadProgram
#print axioms siteInput_lawful
#print axioms PartLaws.site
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

def windowsRead (src : Source) := src.linked.all fun e => windowRecord e.2

theorem siteRecords {src : Source} (ok : windowsRead src = true) :
    RecordRows (siteStateSetting src) := by
  intro fn name h
  change (src.linked.lookup fn).bind (·.operation) = some name at h
  obtain ⟨d, found, op⟩ := Option.bind_eq_some_iff.mp h
  have check : windowRecord d = true :=
    List.all_eq_true.mp ok (fn,d) (ReadRecords.mem_of_lookup found)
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
  | none =>
    right
    intro os ws r stored
    change (siteInput src).rowStored name os = some (ws,r) at stored
    unfold ChapterInput.rowStored at stored
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp stored
    rw [row] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

theorem siteLawfulOfRecords (src : Source)
    (variants : ∀ id d, (siteInput src).inv.find? id = some d → (d.variants.map (·.name)).Nodup)
    (fields : ∀ id d, (siteInput src).inv.find? id = some d → (d.fields.map (·.name)).Nodup ∧
      ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup)
    (checked : windowsRead src = true) : (siteInput src).Lawful :=
  siteLawful src variants fields (siteRecords checked)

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

/-- Every declaration that the reader links carries its own record. -/
theorem linked_windows (g : Given) (p : SourceProgram) : windowsRead (builtOf g p).source = true := by
  apply List.all_eq_true.mpr
  rintro ⟨n, d⟩ mem
  rcases List.mem_append.mp mem with supplied | host
  · obtain ⟨a, listed, row⟩ := List.mem_filterMap.mp supplied
    obtain ⟨d', link, eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    exact suppliedLink_record listed link
  · obtain ⟨m, _, row⟩ := List.mem_filterMap.mp host
    obtain ⟨d', link, eq⟩ := Option.map_eq_some_iff.mp row
    cases eq
    exact hostLink_record link

theorem sourceRecords (g : Given) (p : SourceProgram) :
    RecordRows (siteStateSetting (builtOf g p).source) :=
  siteRecords (linked_windows g p)

end Kernel.ReadProgram
