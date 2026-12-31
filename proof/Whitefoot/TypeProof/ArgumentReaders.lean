module

public import Whitefoot.TypeProof.ArgumentItems

/-! # Readers available after the binding induction

The induction only supplies declarations reached by binding edges.
Once it is closed, a token anywhere in the current declaration can
use its supplier, including inside a type omitted by an atomic head. -/

@[expose] public section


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
