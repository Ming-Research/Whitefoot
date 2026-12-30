import Whitefoot.DescribeProof.HeldReferences.NumberFlow
import Whitefoot.StateProof.Edges

/-! # A surviving length across a write

The binding's validity protects the path to the map and the keys.
The write must also miss the table itself. Entry writes can change
the map without touching its table.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof Kernel.WaysKept

variable {σ : StateSetting} {s t : Store} {p q : Place} {ks : List Place}
  {y : Option Held} {kind : WriteKind} {st : State σ} {v : SValuation} {x : String} {ty : σ.Ty}

theorem heads_of_event {h : Held} (put : s.put p y = some t)
    (gone : y = none → kind = .consumed) (kept : h.endedBy (kind.event p) = false) :
    HeadsKept s t h := by
  have spares := spares_of_event gone kept
  intro z d above reason
  apply RowKept.Edit.head (.inr ⟨y, put⟩)
  intro over
  have covers := covers_through over above
  rcases reason with ⟨mem, ne⟩ | mem
  · have eq := spares.held h rfl z mem covers
    exact ne (covers_antisymm above (eq ▸ over))
  · have support := (Bool.or_eq_false_iff.mp kept).2
    have off : p.covers z = false := by
      cases kind <;> exact any_none (f := rangePathEnds _) support mem
    cases off.symm.trans covers

theorem table_of_put {w : EntriesWord} (put : s.put p y = some t)
    (off : p.overlaps (w.map.below [Layout.lengths]) = false) :
    TablesKept s t w.held := by
  intro u same a here inside
  obtain rfl := MapPaths.held_inj same
  rw [ownedAt_put put off]
  unfold Place.below
  rw [ownedAt_suffix, here, Option.bind_some]
  exact MapPaths.inMap_iff.mp inside

/-- For a nonempty path the same placement of the root as in settled_put
suffices. There is no placement obligation for the scalar itself. -/
theorem SelectsLength.put {w : EntriesWord} (sel : SelectsLength st v s x w.place w.keys ty)
    (laws : StateLaws σ) {A : Place → σ.Ty → Prop} (al : Aligned σ s A)
    {tp : σ.Ty} (led : Reached σ s A p tp) (edit : s.put p y = some t)
    (gone : y = none → kind = .consumed) (kept : w.held.endedBy (kind.event p) = false)
    (off : p.overlaps (w.map.below [Layout.lengths]) = false)
    (base : ∀ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] →
      tg.path ≠ [] → ∀ r ver u g, v.place tg.root = some r → st.rootVer tg.root = some ver →
      st.tyOf ver = some u → parentIn (evalAll σ v st) (st.projectionOf tg.root) r = some g →
      ∀ z ∈ g.typedPlaces u, z.1.covers w.place = true → Placed σ s A z) :
    SelectsLength st v t x w.place w.keys ty ∧ ReferentThere σ t ty w.held := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  have spares := spares_of_event gone kept
  have now := length_kept laws (q := w.place) (ks := w.keys) (tg := tg)
    (heads_of_event edit gone kept) (table_of_put edit off) (by
      intro r ver u g hp hr _ ht hb m walk over
      refine source_kept laws al led edit walk (fun ne z hz above =>
        base tg one ne r ver u g hp hr ht hb z hz (covers_through above over))
        (spared_above (spares.held _ rfl w.place List.mem_cons_self) over) ?_
      intro empty
      apply Bool.eq_false_iff.mpr
      intro covers
      have no := spares.out empty _ rfl w.place (.inr List.mem_cons_self)
      cases no.symm.trans (covers_through covers over)) length other hit
  exact ⟨⟨tg, one, length, other, now.1⟩, now.2⟩

end Kernel.DescribeProof.HeldReferences
