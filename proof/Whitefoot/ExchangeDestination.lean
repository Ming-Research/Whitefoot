module

public import Whitefoot.RowActsStatements.Writes

/-! # The right place at the cut between the two edits [OP-11, REF-2] -/

@[expose] public section

namespace Kernel.ExchangeOrigin

variable {σ : StateSetting} {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}

theorem Destination.of_place {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {r : PlaceAt} {ref : String} {q : Place} (via : r.through = some ref) (place : r.Is st a v q) :
    Destination st a v ref r.path q :=
  ⟨(place.2 ref via).1, (place.2 ref via).2.2.write⟩

/-- With current validity we recover the full indirect part of the
ordinary place judgment. The ordinary rule still needs that validity. -/
theorem Destination.ordinary {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {r : PlaceAt} {ref : String} {q : Place} (via : r.through = some ref)
    (d : Destination st a v ref r.path q) :
    ({r with root := none} : PlaceAt).Is st a v q ↔
      referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref := by
  constructor
  · exact fun h => (h.2 ref via).2
  · intro stands
    refine ⟨fun _ bad => (nomatch bad), fun x hx => ?_⟩
    obtain rfl : ref = x := Option.some.inj (via.symm.trans hx)
    exact ⟨d.address, stands⟩

/-- The saved value and the address have to agree in the same valuation
and state that supply storage for the selected root. -/
theorem Resolved.written {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (d : Resolved st a v s.ref s.right.path s.q)
    (saved : contentIn (evalAll σ v st) (st.canon (s.name ++ " operand 0")) = some (.owned s.x)) :
    WrittenAt st v a s.q (some (.owned s.x)) s.last :=
  ⟨d.destination.address, saved.symm, rfl⟩

/-- Pair the witness supplying this intermediate valuation with the
destination resolved under it. The caller need not supply a second
proof of the validity that the two reads captured. -/
theorem Pending.destination (p : Pending s mid out) {z : SValuation} (hz : out z)
    (resolve : ∀ v, p.afterRight v → CoversUnder σ s.read s.atReads v → Captured s v →
      ∀ batch : List (String × Option Held), (∀ n ∈ s.read.nodes, batch.lookup n.name = none) →
        ActTaken σ s.read (v.supply batch) s.atReads mid s.put →
        ActOutput s.read s.put (v.supply batch) z →
        Destination s.written mid z s.ref s.right.path s.q)
    (saved : contentIn (evalAll σ z s.written) (s.written.canon (s.name ++ " operand 0")) = some (.owned s.x)) :
    WrittenAt s.written z mid s.q (some (.owned s.x)) s.last ∧
      WriteResolves σ s.written z mid s.ref ∧
      ∃ v, p.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ referenceValid s.read s.atReads v s.ref = true := by
  obtain ⟨v, batch, input, cover, captured, fresh, step, output⟩ := p.before hz
  have d := resolve v input cover captured batch fresh step output
  exact ⟨⟨d.address, saved.symm, rfl⟩, d.resolves, v, input, cover, captured.valid⟩

theorem Destination.write_stands {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (d : Destination st a v s.ref s.right.path s.q)
    (typed : ValueTyped st v (s.name ++ " operand 0")) :
    WriteStands st v a s.last ↔ referenceValid st a v s.ref = true ∧ TemporaryResolves σ st v a s.ref := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2.1⟩
  · rintro ⟨valid, resolves⟩
    refine ⟨?_, valid, resolves, ?_⟩
    · intro bad
      cases bad
    intro x same
    cases same
    exact typed

end Kernel.ExchangeOrigin
