module

public import Whitefoot.RowActsStatements.Writes

/-! # The right place at the cut between the two edits [OP-11, REF-2] -/

@[expose] public section

namespace Kernel.ExchangeOrigin

variable {σ : StateSetting} {s : Site σ} {mid : ArrivalAt σ} {out : SValuation → Prop}

/-- A right place must still resolve to the captured physical location.
In particular, any temporary must still resolve in the current store.
This check by itself never grants permission for a write. -/
structure Destination (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref : String) (path : SPath) (q : Place) : Prop where
  address : ∃ t, (st.targetsOf st.nodes.length ref).filter
    (RefTarget.selected v (evalAll σ v st)) = [t] ∧ throughPlace σ st v a.store ref t path = some q
  resolves : TemporaryResolves σ st v a ref

theorem Destination.of_place {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {r : PlaceAt} {ref : String} {q : Place} (via : r.through = some ref) (place : r.Is st a v q) :
    Destination st a v ref r.path q :=
  ⟨(place.2 ref via).1, (place.2 ref via).2.2⟩

/-- With current validity we recover the full indirect part of the
ordinary place judgment. The ordinary rule still needs that validity. -/
theorem Destination.ordinary {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {r : PlaceAt} {ref : String} {q : Place} (via : r.through = some ref)
    (d : Destination st a v ref r.path q) :
    ({r with root := none} : PlaceAt).Is st a v q ↔ referenceValid st a v ref = true := by
  constructor
  · exact fun h => (h.2 ref via).2.1
  · intro valid
    refine ⟨fun _ bad => (nomatch bad), fun x hx => ?_⟩
    obtain rfl : ref = x := Option.some.inj (via.symm.trans hx)
    exact ⟨d.address, valid, d.resolves⟩

/-- Pair the witness supplying this intermediate valuation with the
destination resolved under it. The caller need not supply a second
proof of the validity that the two reads captured. -/
theorem Pending.destination (p : Pending s mid out) {z : SValuation} (hz : out z)
    (resolve : ∀ v, p.afterRight v → CoversUnder σ s.read s.atReads v → Captured s v →
      ∀ batch : List (String × Option Held), (∀ n ∈ s.read.nodes, batch.lookup n.name = none) →
        ActTaken σ s.read (v.supply batch) s.atReads mid s.put →
        ActOutput s.read s.put (v.supply batch) z →
        Destination p.cut.st mid z s.ref s.right.path s.q)
    (saved : contentIn (evalAll σ z p.cut.st) (p.cut.st.canon (s.name ++ " operand 0")) = some (.owned s.x)) :
    WrittenAt p.cut.st z mid s.q (some (.owned s.x)) s.last ∧
      TemporaryResolves σ p.cut.st z mid s.ref ∧
      ∃ v, p.afterRight v ∧ CoversUnder σ s.read s.atReads v ∧ referenceValid s.read s.atReads v s.ref = true := by
  obtain ⟨v, batch, input, cover, captured, fresh, step, output⟩ := p.before hz
  have d := resolve v input cover captured batch fresh step output
  exact ⟨⟨d.address, saved.symm, rfl⟩, d.resolves, v, input, cover, captured.valid⟩

theorem Destination.write_stands {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (d : Destination st a v s.ref s.right.path s.q)
    (typed : ValueTyped st v (s.name ++ " operand 0")) :
    WriteStands st v a s.last ↔ referenceValid st a v s.ref = true := by
  constructor
  · exact fun h => h.2.1
  · intro valid
    refine ⟨?_, valid, d.resolves, ?_⟩
    · intro bad
      cases bad
    intro x same
    cases same
    exact typed

end Kernel.ExchangeOrigin
