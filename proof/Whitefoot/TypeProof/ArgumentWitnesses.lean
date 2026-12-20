import Whitefoot.TypeProof.ArgumentParameters
import Whitefoot.TypeProof.ArgumentRawForms
import Whitefoot.TypeProof.ArgumentReferents
import Whitefoot.TypeProof.ArgumentRows

/-! # Complete expansions of checked written arguments

The same list induction supplies the public existence statement,
the children of parameter heads and the paths to raw callbacks.
Only the last application uses the checks on expanded argument kinds. -/

namespace Kernel
namespace L3.ArgumentExpansion

open Modules (TyW Site)
open SourceRecord (arguments)

variable {sc : NameScope} {pt : Point} {w : TyW} {s : Site}

/-- Apply the binding induction using the TYPE-8 reports of each supplier. -/
theorem readers (cycles : BindingCycleChecks) (reports : ApplicationReportChecks)
    (encoding : ArgumentEncoding) (project : BodyProjection) (columns : TypeColumns) :
    OnArgumentScopes fun sc => ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p → Readers sc := by
  intro pr l3 p m home _ f d mem pass records
  obtain ⟨u, unit, hm⟩ : ∃ u, Modules.boundUnit p = .ok u ∧ m ∈ u.modules := by
    unfold Modules.Program.unitModules at home
    split at home
    · exact ⟨_, by assumption, home⟩
    · contradiction
  obtain ⟨file, hf, row⟩ := List.mem_flatMap.mp mem
  obtain ⟨decl, hd, eq⟩ := List.mem_map.mp row
  obtain ⟨ef, ed⟩ := Prod.mk.inj eq
  subst f d
  let sc := NameScope.of pr l3 p m file decl
  have h : Checked u sc := checked reports pass records unit hm hf hd
  have placements : ∀ {u sc}, Checked u sc → RawPlacements sc :=
    fun check => (clean check.ok).raw_placements
  have done := suppliers (u := u) cycles reports encoding project columns
    (fun _ ok => placements ok) pass records
  have members := h.member_results reports pass records project (fun r _ => done r)
  have lists : ∀ {pt s ws}, Actuals sc.d pt s ws → ∃ xs, Tracked sc pt s ws xs := by
    intro pt s ws role
    exact h.ordered reports pass records encoding columns members (placements h) done role
  have enter {pt s w} (src : Slice sc.d pt s w) : CanEnter sc pt s w := by
    obtain ⟨pre, rest, raw⟩ := src.raw
    have written : Selection.Written sc.d w := by
      intro t ht
      exact Selection.written_raw raw t
        (List.mem_append_right _ (List.mem_append_left _ ht))
    exact h.can_enter reports pass records written (fun _ _ r _ _ => done r)
  refine ⟨h.shape, h.names, h.initializers, clean h.ok, encoding, ?_, ?_, lists, ?_⟩
  · intro pt s w src complete
    exact h.item reports pass records encoding columns members (placements h) src complete (enter src)
  · intro pt s q src
    exact h.zeroName encoding columns src (enter src)
  · intro e he
    obtain ⟨_, args⟩ := lists (.binding (.inr ⟨e, he, rfl, rfl⟩))
    exact ⟨(h.selected reports pass records members (.entry e he)).names,
      h.entry reports pass records members he args.read⟩

private theorem generic_below (clean : Clean sc) {g : Modules.Generic}
    (mem : g ∈ ConstForms.formals sc.d) (full : arguments 1 g.ty = true) :
    Below sc sc.d.site g.ty := by
  rintro t _ ⟨ws, tail, _, v, hv, path⟩
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
  cases eq : g.ty with
  | nil => simp [eq, arguments] at full
  | cons tok rest =>
    rw [eq, List.tail_cons, List.flatten_append, List.flatten_cons] at tail
    exact (ConstForms.no_run clean mem (pre := tok :: before.flatten) (after := after.flatten)
      (by rw [eq, tail, List.cons_append, List.cons_append, List.append_assoc]) (by simp) path).elim

/-- Choose the check at the occurrence, including the separate binder
check for a qualifier and the two different forms of literal suffix. -/
theorem Readers.row (r : Readers sc) (columns : TypeColumns)
    (mem : (pt, w, s) ∈ expansionItems sc.d) : Referent sc pt s w := by
  cases written_row r.shape mem with
  | header h =>
    have shape := (header_row r.shape h).2
    exact r.typeRow columns (Slice.of_type mem (header_at h)) shape
      (fun _ read path => r.clean.header_arguments h read path)
  | generic g hg =>
    have pos := generic_at (d := sc.d) (row := (none, g.ty, sc.d.site))
      (List.mem_map.mpr ⟨g, hg, rfl⟩)
    obtain ⟨hm, kind⟩ := List.mem_filter.mp hg
    have hd := r.shape
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at hd
    have full := argument_of_type
      (Resolution.generic_const_ok (SourceRecord.generic_ok hd.1 hm) (eq_of_beq kind))
    exact r.typeRow columns (Slice.of_type mem pos) (.inl full) (generic_below r.clean hg full)
  | actual role hw =>
    have full := role.complete r.shape _ hw
    rcases r.item (role.slice hw) full with ⟨_, tr⟩ | ⟨_, _, _, _, _, _, _, read, _, bad⟩
    · exact tr.referent full
    · exact (bad.unplaced (role.placed r.clean hw read)).elim
  | qualifier e he hw =>
    have hd := r.shape
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at hd
    obtain ⟨_, _, _, _, _, _, _, entries, _⟩ := hd
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp entries e he)).2
    have inside := List.mem_append_left e.targs hw
    have full := List.all_eq_true.mp ok _ inside
    obtain ⟨_, name⟩ := (r.entry e he).1 _ hw
    obtain ⟨_, tr⟩ := (r.item (entry_slice he inside) full).binder name
    exact tr.referent full
  | @keyword pt kw s src known =>
    have full : arguments 1 [.prim kw] = true := by simp [arguments, known]
    rcases r.item src full with ⟨_, tr⟩ | ⟨_, _, _, _, eq, _⟩
    · exact tr.referent full
    · cases eq
  | identity src =>
    obtain ⟨_, tr⟩ := r.zeroName src
    exact tr.name_referent

theorem Readers.witnesses (r : Readers sc) (columns : TypeColumns) : ExpansionWitnesses sc := by
  refine ⟨?_, fun _ _ app => r.binding app, fun _ hc => r.initializer hc⟩
  intro pt s w source
  rcases source with mem | ⟨rfl, e, he, rfl, rfl⟩
  · obtain ⟨xs, tr, element⟩ := r.row columns mem
    exact ⟨xs, tr.read, element⟩
  · obtain ⟨a, read, _⟩ := (r.entry e he).2
    exact ⟨[a], read, fun _ ok =>
      (elabTy_fnArg_ne_ok sc none e.site e.fn e.targs.length e.qualifier.length
        (e.qualifier ++ e.targs).flatten _ ok).elim⟩

theorem Readers.callbacks (r : Readers sc) (columns : TypeColumns) : Correspondence sc := by
  apply correspondence
  intro pt w s mem
  obtain ⟨xs, tr, _⟩ := r.row columns mem
  exact ⟨xs, tr⟩

end L3.ArgumentExpansion

open L3.ArgumentExpansion

/-- Binding acyclicity and the reports supply the checks. The three
projections are applied to derivations built by the induction. -/
theorem argumentExpansionExists_of (cycles : BindingCycleChecks)
    (reports : ApplicationReportChecks) (encoding : ArgumentEncoding)
    (project : BodyProjection) (columns : TypeColumns) : ArgumentExpansionExists := by
  intro pr l3 p m hm clean f d hd pass records
  exact (readers cycles reports encoding project columns pr l3 p m hm clean f d hd
    pass records).witnesses columns

/-- No field or const-application theorem is needed to read the
children hidden by an atomic type parameter. -/
theorem parameterHeadExpansions_of (cycles : BindingCycleChecks)
    (reports : ApplicationReportChecks) (encoding : ArgumentEncoding)
    (project : BodyProjection) (columns : TypeColumns) : ParameterHeadExpansions :=
  parameters_of_readers (moduleResolutionSources_of_inventory inventoryConditionsGiveOnce)
    (readers cycles reports encoding project columns)

/-- Track the raw token in the original record. The scope check is
applied to the enclosing argument at the parent site. -/
theorem rawExchangeSources_of (ea : ExpandedArguments) (verdicts : ModuleVerdictSources)
    (project : BodyProjection) (columns : TypeColumns) : RawExchangeSources := by
  have cycles : BindingCycleChecks := fun pr l3 p m hm ok => (ea.1 pr l3 p m hm ok).1
  have reports : ApplicationReportChecks := fun pr l3 p m hm ok f d hd =>
    ((ea.1 pr l3 p m hm ok).2 f d hd).reports
  intro pr l3 sel p u passed m hm f d hd
  let sc := NameScope.of pr l3 p m f d
  have pass := (verdicts pr l3 sel p u passed).1.arguments
  have ok := (pass m hm).1
  have app := (ea.1 pr l3 p m hm ok).2 f d hd
  have encoding := ea.2.2.2.2.2
  have r := readers cycles reports encoding project columns pr l3 p m hm ok f d hd
    pass passed.source.shape
  have valid := passed.source.genericParams (sc := sc) hd
  exact (r.callbacks columns).exchanges encoding (app.kinds pass).uses
    (passed.source.useBindings (sc := sc) valid)

end Kernel
