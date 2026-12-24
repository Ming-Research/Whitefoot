import Whitefoot.Chapter6Statements
import Whitefoot.TypeProof.RootCycles

/-! # TYPE-2 condition 4, part 16

The traversal terminates independently of the results here. Field
retention (#1562), search (#1563) and reporting (#1564) are separate
obligations. `CycleFields.lean` proves retention from premises,
`CycleSearch.lean` proves search and `CycleReports.lean` proves
reporting; the L3 composition (#1043) supplies the premises of
retention. The module comparison (#1558) needs only the two agreement
clauses. -/

namespace Kernel

open Modules (ModId)
open L3
open L3.LayoutSearch

/-- #1562, CycleFields.lean. Every selected declaration in a regular
inventory passes the finite traversal's guard. -/
def LayoutFieldsRetained : Prop :=
  ∀ inv, Regular inv → ∀ id d, inv.find? id = some d → ∀ f ∈ d.allFields,
    fieldBlock inv id f = none

namespace L3.LayoutSearch

/-- An ordinal on a repeated element has no field guard. -/
def decision (inv : Inventory) (t : Ty) (i : Nat) : Option Obstruction := do
  let .named id _ _ _ := t | none
  match (rowOf inv t).layout with
  | .fieldsInSequence | .tagThenPayloads =>
    let d ← inv.find? id
    let f ← d.allFields[i]?
    let why ← fieldBlock inv id f
    return ⟨t, i, why⟩
  | _ => none

def indexed (inv : Inventory) (t : Ty) : Edges :=
  (layoutFieldSteps inv t).zipIdx.map fun ((u, _), i) =>
    match decision inv t i with
    | some b => .error b
    | none => .ok ⟨t, i, u⟩

def Answers (inv : Inventory) (t : Ty) : Query → Prop
  | .exactRoot => LayoutCycle inv t
  | .belowRoot => CyclicBelow inv t

def Replay (inv : Inventory) (t : Ty) (q : Query) (r : Return) : Prop :=
  (q = .exactRoot → r.stem = []) ∧
  ∃ u, LayoutTrace inv t r.stem u ∧ r.cycle ≠ [] ∧ LayoutTrace inv u r.cycle u

def Retained (inv : Inventory) (r : Return) : Prop :=
  ∀ e ∈ r.stem ++ r.cycle, decision inv e.owner e.index = none

/-- The relevant identities include the nested applications of the selected
rows recursively. Neither inventory needs unique rows. -/
structure Lookups (a b : Inventory) (relevant : DeclId → Prop) : Prop where
  same : ∀ i, relevant i → a.find? i = b.find? i
  closed : ∀ i, relevant i → ∀ j, Arc a i j → relevant j

def Includes (a : Inventory) (relevant : DeclId → Prop) (start : Ty) : Prop :=
  ∀ i ts cs fs, Reach (layoutStepTys a) start (.named i ts cs fs) → relevant i

structure Agreement : Prop where
  fields : ∀ a b relevant, Lookups a b relevant → ∀ i, relevant i →
    ∀ d, a.find? i = some d → ∀ f ∈ d.allFields, fieldBlock a i f = fieldBlock b i f
  order : ∀ a b t, layoutFieldSteps a t = layoutFieldSteps b t →
    (∀ i ts cs fs, t = .named i ts cs fs → a.find? i = b.find? i ∧
      ∀ d, a.find? i = some d → ∀ f ∈ d.allFields, fieldBlock a i f = fieldBlock b i f) →
    edges a t = edges b t
  search_eq : ∀ a b t, (∀ u, Reach (layoutStepTys a) t u → edges a u = edges b u) →
    ∀ q, search a q t = search b q t

/-- Search correctness on the retained graph and the additional evidence
required to account for an omitted return on the full graph. -/
structure Laws : Prop where
  agreement : Agreement
  equality : ∀ t u : Ty, (t == u) = true ↔ t = u
  successors : ∀ inv t, edges inv t = indexed inv t
  replay : ∀ inv q t r, search inv q t = .found r →
    Replay inv t q r ∧ Retained inv r ∧ Answers inv t q
  projection : ∀ inv t r, search inv .exactRoot t = .found r →
    ∃ n, project inv r.cycle ∈ layoutCycles inv t n [] t
  complete : ∀ inv q t r, Replay inv t q r → Retained inv r →
    ∃ found, search inv q t = .found found
  excluded : ∀ inv q t b, search inv q t = .blocked b → LayoutObstruction inv t b
  exhaustive : ∀ inv q t, Answers inv t q →
    (∃ r, search inv q t = .found r) ∨ ∃ b, search inv q t = .blocked b

end L3.LayoutSearch

/-- #1563, CycleSearch.lean. The reference traces and returns are
independent of the worklist and its decreasing measure. -/
def LayoutSearchExact : Prop := LayoutSearch.Laws

namespace L3.LayoutReports

/-- The only inputs to site selection: the ordered fields of each
cycle key (with their resolved names), and the relative order of sites.
Absolute record ordinals need not agree. -/
def Correspond (a b : Source) (steps : List LayoutStep) : Prop :=
  (∀ key ∈ keys steps, a.records key = b.records key) ∧
  ∀ x ∈ eligible a steps, ∀ y ∈ eligible a steps, earlier a x y = earlier b x y

def CorrespondOn (a b : Source) (inv : Inventory) (roots : List Ty) : Prop :=
  ∀ t ∈ roots, ∀ r, search inv .belowRoot t = .found r → Correspond a b r.cycle

structure Agreement : Prop where
  reports : ∀ a b inv inv' roots roots', roots = roots' →
    (∀ t ∈ roots, search inv .belowRoot t = search inv' .belowRoot t) →
    CorrespondOn a b inv roots → faults a inv roots = faults b inv' roots'

/-- A minimum with its first occurrence retained among tied candidates. -/
def FirstAt (src : Source) (steps : List LayoutStep) (c : Candidate) : Prop :=
  ∃ prior rest, eligible src steps = prior ++ c :: rest ∧
    (∀ a ∈ prior, earlier src c a = true) ∧ (∀ a ∈ rest, earlier src a c = false)

structure Selection : Prop where
  names : ∀ steps id, id ∈ identities steps ↔ ∃ s ∈ steps, ∃ ts cs fs, s.owner = .named id ts cs fs
  ordinals : ∀ steps m name i, (DeclId.program m name, i) ∈ keys steps ↔
    ∃ s ∈ steps, ∃ ts cs fs, s.owner = .named (.program m name) ts cs fs ∧ s.index = i
  unique : ∀ steps, (identities steps).Nodup ∧ (keys steps).Nodup
  records : ∀ pr l3 p ds m name i,
    fields pr l3 p ds (.program m name, i) =
      ds.filterMap fun (n, file, d) =>
        if m == n && name == d.name then
          (d.fields.filter (!·.payload) ++
            d.variants.flatMap fun v => d.fields.filter (·.variant == some v))[i]?.map fun f =>
            ⟨n, file, f, resolved (NameScope.of pr l3 p n file d) f⟩
        else none
  resolution : ∀ sc f id, id ∈ resolved sc f ↔ NamesNominal sc f id
  candidates : ∀ pr l3 p steps m file f, CycleField pr l3 p steps m file f ↔
    ∃ c ∈ eligible (source pr l3 p p.nominals p.unitOrdinal) steps, c.owner = m ∧ c.file = file ∧ c.field = f
  minimum : ∀ src steps c, first src steps = some c ↔ FirstAt src steps c

/-- A start of module `m` among the nominal declarations `ds`. -/
def Start (ds : List (ModId × Modules.FileId × Modules.DeclView)) (inv : Inventory) (m : ModId)
    (t : Ty) : Prop :=
  ∃ file d decl, (m, file, d) ∈ ds ∧ inv.find? (.program m d.name) = some decl ∧
    t = ownInstance (.program m d.name) decl

structure Laws : Prop where
  agreement : Agreement
  selection : Selection
  /-- Deduplication keeps precisely the reports from the module's selected returns. -/
  issued : ∀ pr l3 p inv ds order m r, r ∈ layoutCycleFaults pr l3 p inv ds order m ↔
    ∃ t result, Start ds inv m t ∧ search inv .belowRoot t = .found result ∧
      report (source pr l3 p ds order) result.cycle = some r
  selected : ∀ pr l3 p unit, Modules.boundUnit p = .ok unit → PassesFN6 pr l3 p →
    let inv := Inventory.ofProgram pr l3 p
    Declarations inv → (∀ m ∈ p.unitModules, type6Inventory pr l3 p m = []) →
    ∀ m t result, Start p.nominals inv m t → search inv .belowRoot t = .found result →
      Replay inv t .belowRoot result →
      ∃ r owner, report (source pr l3 p p.nominals p.unitOrdinal) result.cycle = some r ∧
        CycleDiagnostic pr l3 p unit owner result.cycle r ∧
        (Modules.Stage.semantic, r) ∈ moduleStaged pr l3 p m

theorem filterMap_agree {α β : Type} {xs : List α} {f g : α → Option β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

end L3.LayoutReports

/-- #1564, CycleReports.lean. Source order ranges over the whole cycle,
independently of the module whose start reached it. -/
def LayoutReportsExact : Prop := LayoutReports.Laws

private theorem no_block (fields : LayoutFieldsRetained) {inv : Inventory} (regular : Regular inv)
    {t : Ty} {b : Obstruction} (h : LayoutObstruction inv t b) : False := by
  obtain ⟨_, id, _, _, _, d, f, _, _, _, _, _, get, mem, bad, _⟩ := h
  rw [fields inv regular id d get f (List.mem_of_getElem? mem)] at bad
  contradiction

/-- The regular-domain exact decision and its original projected path. -/
theorem layoutCycleDecides_of (fields : LayoutFieldsRetained) (searches : LayoutSearchExact) :
    LayoutCycleDecides := by
  intro inv t regular _
  have laws : LayoutSearch.Laws := searches
  unfold decideLayoutCycle
  cases res : search inv .exactRoot t with
  | found r =>
    constructor
    · exact ⟨fun _ => (laws.replay _ _ _ _ res).2.2, fun _ => rfl⟩
    · intro path eq
      cases eq
      exact laws.projection _ _ _ res
  | blocked b => exact (no_block fields regular (laws.excluded _ _ _ _ res)).elim
  | done =>
    constructor
    · constructor
      · intro h; contradiction
      · intro cyc
        rcases laws.exhaustive inv .exactRoot t cyc with ⟨r, h⟩ | ⟨b, h⟩ <;>
          rw [res] at h <;> contradiction
    · intro path eq; contradiction

/-- The checking module is fixed by the start. An obstructed raw search
has to exhibit a reachable excluded field and contradict regularity. -/
theorem layoutCyclesBelow_of (fields : LayoutFieldsRetained) (searches : LayoutSearchExact)
    (reports : LayoutReportsExact) : LayoutCyclesBelow := by
  have walkLaw : LayoutSearch.Laws := searches
  have reportLaw : LayoutReports.Laws := reports
  intro pr l3 p unit bound fn6 inv decls clean
  have selected (m : ModId) (t : Ty) (result : Return) (start : LayoutReports.Start p.nominals inv m t)
      (found : search inv .belowRoot t = .found result) :
      ∃ r owner,
        LayoutReports.report (LayoutReports.source pr l3 p p.nominals p.unitOrdinal) result.cycle = some r ∧
        CycleReport pr l3 p unit owner t r := by
    have replay := (walkLaw.replay _ _ _ _ found).1
    obtain ⟨r, owner, eq, diagnostic, _⟩ :=
      reportLaw.selected pr l3 p unit bound fn6 decls clean m t result start found replay
    obtain ⟨u, stem, ne, cycle⟩ := replay.2
    exact ⟨r, owner, eq, u, result.stem, result.cycle, stem, ne, cycle, diagnostic⟩
  constructor
  · intro m file d hn decl get t cyc
    have start : LayoutReports.Start p.nominals inv m t := ⟨file, d, decl, hn, get, rfl⟩
    rcases walkLaw.exhaustive inv .belowRoot t cyc with ⟨result, found⟩ | ⟨b, blocked⟩
    · obtain ⟨r, owner, eq, valid⟩ := selected m t result start found
      exact .inl ⟨r, (reportLaw.issued pr l3 p inv p.nominals p.unitOrdinal m r).mpr ⟨t, result, start, found, eq⟩,
        owner, valid⟩
    · have reason := walkLaw.excluded _ _ _ _ blocked
      exact .inr ⟨fun regular => no_block fields regular reason, b, blocked, reason⟩
  · intro m _ r hr
    obtain ⟨t, result, start, found, eq⟩ := (reportLaw.issued pr l3 p inv p.nominals p.unitOrdinal m r).mp hr
    obtain ⟨s, owner, he, valid⟩ := selected m t result start found
    rw [eq] at he
    cases he
    obtain ⟨file, d, decl, hn, get, rfl⟩ := start
    exact ⟨file, d, decl, owner, hn, get, valid⟩

/-- #1558 supplies the projection facts. Agreement uses neither field
retention nor well-formedness, and compares only relative site order. -/
theorem layoutFaultsAgree (walks : LayoutSearch.Agreement) (reports : LayoutReports.Agreement)
    {a b : Inventory} {left right : LayoutReports.Source} {xs ys : List Ty}
    {relevant : DeclId → Prop} (look : Lookups a b relevant) (starts : xs = ys)
    (scope : ∀ t ∈ xs, Includes a relevant t)
    (steps : ∀ t ∈ xs, ∀ u, Reach (layoutStepTys a) t u → layoutFieldSteps a u = layoutFieldSteps b u)
    (sites : LayoutReports.CorrespondOn left right a xs) :
    LayoutReports.faults left a xs = LayoutReports.faults right b ys := by
  refine reports.reports left right a b xs ys starts ?_ sites
  intro t ht
  refine walks.search_eq a b t ?_ .belowRoot
  intro u path
  apply walks.order a b u (steps t ht u path)
  rintro i ts cs fs rfl
  have inside := scope t ht i ts cs fs path
  exact ⟨look.same i inside, walks.fields a b relevant look i inside⟩

end Kernel
