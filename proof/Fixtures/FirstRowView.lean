import Whitefoot.SafetyProof.FirstRowView

/-! # A member's first row in the names of the activation that reached it [PAR-1] -/

namespace Kernel.FirstRowView

open DescribeProof StateProof

/-- A member whose strand has copies of cells reads the source's own row up to
any cut before one of those cells. -/
example {own : ActId} {w : MemberAt} {s t : Store} {prm : RowParams} {src : Source} {info : PosLookup}
    {pt : SourcePt} {R : StrandReach} {row : Row SourcePt} {events : List RowEvent}
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    (follows : RowsAlong.ReaderFollows prm)
    (path : RowPrefix R (w.row own (sourceRowOf prm src info pt own)) s row t events)
    (apart : ApartFromCopies R (w.row own (sourceRowOf prm src info pt own)) s events) :
    ∃ seen u, RowPrefix { R with redirect := [] } (sourceRowOf prm src info pt w.base)
        (s.renamed (w.exchange own)) seen u (events.map (RowEvent.renamed (w.exchange own))) ∧
      ∀ p, u.get? (p.renamed (w.exchange own)) = (t.get? p).map (Held.renamed (w.exchange own)) := by
  have along : RowsAlong.Follows (w.inBase own) (sourceRowOf prm src info pt own)
      (sourceRowOf prm src info pt w.base) :=
    RowsAlong.sourceRow_along (w.inBase_own own) follows (w.inBase_rootMap own) pt
  obtain ⟨seen, u, there, pair⟩ := (viewedRows (R := { R with redirect := [] }) acts held along rfl).atPrefix
    (path.unredirected apart)
  exact ⟨seen, u, there, pair.seen.get⟩

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {fn : SourceFn} {W : EdgeSource (R.setting src)}
  {Q : Type} {start : Row Q} {initial : Store} {reach : StrandReach}
  {Valid : List RowEvent → State (R.setting src) → ArrivalAt (R.setting src) → Prop}

/-- Operands are evaluated along the edge at the one store the row has. -/
example (T : EdgeTyping R src f fn W) (plain : reach.redirect = [])
    (V : ViewArrivals W f.readAct reach start initial Valid) {st : State (R.setting src)}
    {a : ArrivalAt (R.setting src)} {p : Place} {k : Held → Row Q} {acc : List RowEvent}
    (row : (viewWalking T plain V).Stands (.read p k) acc st a) :
    RowPrefix reach start initial (.read p k) a.store acc := row.1

end Kernel.FirstRowView
