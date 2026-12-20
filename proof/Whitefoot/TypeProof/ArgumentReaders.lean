import Whitefoot.TypeProof.ArgumentRawForms

/-! # Readers available after the binding induction

The induction only supplies declarations reached by binding edges.
Once it is closed, a token anywhere in the current declaration can
use its supplier, including inside a type omitted by an atomic head. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (Site TyW WTok)

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path}
    {ws : List TyW}

/-- The single-item reader preserves raw occurrence information. The
whole-list reader also discharges the outer TYPE-8 check. -/
structure Readers (sc : NameScope) : Prop where
  shape : SourceRecord.shape sc.d = true
  names : ArgumentNamesResolved sc
  initializers : InitializersResolved sc
  clean : Clean sc
  encoding : ArgumentEncoding
  item : ∀ {pt s w}, Slice sc.d pt s w → SourceRecord.arguments 1 w = true → ItemResult sc pt s w
  zeroName : ∀ {pt s q}, Slice sc.d pt s [.name q 0] → ∃ xs, Tracked sc pt s [[.name q 0]] xs
  ordered : ∀ {pt s ws}, Actuals sc.d pt s ws → ∃ xs, Tracked sc pt s ws xs
  entry : ∀ e ∈ sc.d.entries, (∀ w ∈ e.qualifier, ∃ n, itemName w = some n) ∧
    ∃ a, Expands sc none e.site [entryItem e] [a] ∧ a.kind = .fn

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

theorem Readers.children (r : Readers sc)
    (src : Slice sc.d pt s (.name q ws.length :: ws.flatten))
    (each : ∀ w ∈ ws, SourceRecord.arguments 1 w = true) : Children sc pt s ws :=
  fun w hw => r.item (src.child hw) (each w hw)

/-- A binding application uses its argument site, while an initializer
keeps its own call site. Both read the actual stored list. -/
theorem Readers.binding (r : Readers sc) (app : sc.d.bindsTo = some (q, ws)) :
    ∃ dst xs, BindingResult sc q ws dst xs := by
  obtain ⟨dst, target⟩ := r.names.1 q ws app
  obtain ⟨xs, args⟩ := r.ordered (.binding (.inl ⟨rfl, q, app⟩))
  exact ⟨dst, xs, target, expansion_at args.read _⟩

theorem Readers.initializer (r : Readers sc) {c : Modules.CallW} (hc : c ∈ sc.d.initializerCalls) :
    ∃ id xs, InitializerResult sc c id xs := by
  obtain ⟨id, variant, found⟩ := r.initializers c hc
  obtain ⟨xs, args⟩ := r.ordered (.initializer c hc)
  exact ⟨id, xs, ⟨variant, found⟩, args.read⟩

end Kernel.L3.ArgumentExpansion
