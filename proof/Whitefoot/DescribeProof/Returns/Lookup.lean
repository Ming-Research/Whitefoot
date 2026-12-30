import Whitefoot.DescribeProof.Returns.AfterReads
import Whitefoot.StateProof.CallSpared

/-!
# The compared parameter path at an observed length
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.UnderRow StateProof.TypedPath StateProof.CallWrites

variable {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {tc : TypeCells T} {val : Valuation} {self : Boundary T K} {o : OverlapAt T} {s : Store} {act : ActId}
  {rt : Root → Option T} {S : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {t u : T} {h : Held} {x : Sel}

/-- When a different parameter writes over this lookup, only a change
of length requires the part that accounts for the crossing. The stores
being compared may differ from the store where the path stands. -/
theorem formal_lookup_agreement (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, Placed self o val s act z e) {p : Place}
    (writable : CallWritable tc rt a.store p) {y : String} (ne : y ≠ d.parameter)
    (source : Placed self o val s act y p)
    {part : ObservedPart} {z : Place}
    (member : part ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h))
    (physical : placeOf h part.path = some z) {i : Int} {bit : Bool} (lookup : part.lookup = some (i, bit))
    (over : p.covers z = true) (rooted : ∀ c l, o.resolve c = some l → l.known.root = c.root)
    {b : Store} (windows : RowWindowsApartOn self o val s act)
    (apart : CoversApart (fun _ => True) self o val s act)
    (words : ∀ w, p = w.below [Layout.len] → ∃ n m,
      wordAt a.store w Layout.len = some n ∧ wordAt b w Layout.len = some m)
    (crossed : ∀ w n m, p = w.below [Layout.len] →
      wordAt a.store w Layout.len = some n → wordAt b w Layout.len = some m → n ≠ m →
      ∀ v xs r rest, o.CoverAt self v d.parameter (xs ++ r :: rest) →
      (⟨.refParam d.parameter, xs⟩ : RPlace T).Stands o.tc val s act (.one w) →
      PlacesSeen.LookupPosition o.tc val r i →
      ∃ ys base op head cap, o.CoverAt self true y (ys ++ [.part base op]) ∧
        (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w) ∧
        r.baseTy? = some base ∧ o.tc.segmented base = false ∧
        descriptor s w = some (n, head, cap) ∧ wordAt s w Layout.len = some n ∧ n ≤ cap ∧
        (n < m → op = .next ∨ op = .free) ∧ (m < n → op.holdsLast = true)) :
    LookupAgreement a.store b p i := by
  subst cells
  obtain ⟨w, v, xs, r, rest, word, cx, left, path, pos⟩ :=
    formal_lookup_cover lawful rfl wrote F whole below since writable ne source member physical lookup over rooted
  obtain ⟨n, m, old, now⟩ := words w word
  rw [word]
  apply length_agreement old now
  by_cases same : n = m
  · rw [admission_at_length old, admission_at_length now, same]
  obtain ⟨ys, base, op, head, cap, cy, right, tyEq, storage, desc, len, fit, grow, shrink⟩ :=
    crossed w n m word old now same v xs r rest cx left pos
  exact lookup_kept cx cy (Ne.symm ne) left right path pos tyEq storage desc len fit old now
    (fun up => ⟨windows, grow up⟩) (fun down => ⟨apart, shrink down⟩)

end Kernel.DescribeProof.Returns
