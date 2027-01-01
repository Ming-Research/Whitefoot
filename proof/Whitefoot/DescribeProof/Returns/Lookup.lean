module

public import Whitefoot.DescribeProof.Returns.AfterReads
public import Whitefoot.StateProof.CallSpared

/-!
# The compared parameter path at an observed length
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.UnderRow StateProof.TypedPath StateProof.CallWrites

variable {σ : StateSetting} {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {tc : TypeCells T} {val : Valuation} {self : Boundary T K} {o : OverlapAt T} {s : Store} {act : ActId}
  {rt : Root → Option T} {S : State σ} {a : ArrivalAt σ} {d : FormalReads} {ty : σ.Ty} {t u : T} {h : Held} {x : Sel}

/-- Split the original compared path at the observation. Only its
prefix needs to stand, even when the observed offset is outside the window. -/
theorem formal_lookup_cover (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, StateProof.UnderRow.Placed self o val s act z e) {p : Place}
    (writable : CallWritable tc rt a.store p) {y : String} (ne : y ≠ d.parameter)
    (source : StateProof.UnderRow.Placed self o val s act y p)
    {part : ObservedPart} {z : Place}
    (member : part ∈ observed S d (a.inputs d) a.entry ty (captureContents a.store h))
    (physical : placeOf h part.path = some z) {i : Int} {bit : Bool} (lookup : part.lookup = some (i, bit))
    (over : p.covers z = true) (rooted : ∀ c l, o.resolve c = some l → l.known.root = c.root)
    : ∃ (w : Place) (v : Bool) (xs : List (StepR T)) (r : StepR T) (rest : List (StepR T)),
      p = w.below [Layout.len] ∧ o.CoverAt self v d.parameter (xs ++ r :: rest) ∧
      (⟨.refParam d.parameter, xs⟩ : RPlace T).Stands tc val s act (.one w) ∧
      RegionReads.FromTyped tc u x (xs ++ r :: rest) ∧ PlacesSeen.LookupPosition tc val r i := by
  have phys := (physical_placeOf h part).trans physical
  rcases formal_call_observation lawful cells wrote F whole below since writable ne source member phys with
    spared | ⟨w, ts, k, r, _, j, flag, v, code, word, mem, res, path, left, step, _, seen, pos⟩
  · exact absurd over (by rw [spared.1]; decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans lookup))
  obtain ⟨inside, atStep⟩ := List.getElem?_eq_some_iff.mp step
  have splitPath : ts.take k ++ r :: ts.drop (k + 1) = ts := by
    rw [← atStep, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
  refine ⟨w, v, ts.take k, r, ts.drop (k + 1), word, ?_, left, ?_, pos⟩
  · rw [splitPath]
    exact ⟨code, mem, (rooted code _ res).symm, res⟩
  · rw [splitPath]
    exact path

/-- When a different parameter writes over this lookup, only a change
of length requires the part that accounts for the crossing. The stores
being compared may differ from the store where the path stands. -/
theorem formal_lookup_agreement (lawful : LawfulCells tc) (cells : o.tc = tc) {D : List Place}
    (wrote : Wrote tc rt s D a.store) (F : FormalAt σ tc rt val self o s act S a d ty t u h x)
    (whole : RowApartOn (fun _ => True) self o val s act) (below : RowRangesApartOn self o val s act)
    (since : ∀ e ∈ D, ∃ z, StateProof.UnderRow.Placed self o val s act z e) {p : Place}
    (writable : CallWritable tc rt a.store p) (unfrozen : p.root.isFrozen = false) {y : String} (ne : y ≠ d.parameter)
    (source : StateProof.UnderRow.Placed self o val s act y p)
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
      ∀ (v : Bool) (xs : List (StepR T)) (r : StepR T) (rest : List (StepR T)),
      o.CoverAt self v d.parameter (xs ++ r :: rest) →
      (⟨.refParam d.parameter, xs⟩ : RPlace T).Stands o.tc val s act (.one w) →
      PlacesSeen.LookupPosition o.tc val r i →
      ∃ (ys : List (StepR T)) (base : T) (op : WinPart) (head cap : Nat), o.CoverAt self true y (ys ++ [.part base op]) ∧
        (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w) ∧
        r.baseTy? = some base ∧ o.tc.segmented base = false ∧
        descriptor s w = some (n, head, cap) ∧ wordAt s w Layout.len = some n ∧ n ≤ cap ∧
        (n < m → op = .next ∨ op = .free) ∧ (m < n → op.holdsLast = true)) :
    LookupAgreement a.store b p i := by
  subst cells
  obtain ⟨w, v, xs, r, rest, word, cx, left, path, pos⟩ :=
    formal_lookup_cover (o := o) lawful rfl wrote F whole below since writable ne source member physical lookup over rooted
  obtain ⟨n, m, old, now⟩ := words w word
  rw [word]
  apply length_agreement old now
  by_cases same : n = m
  · rw [admission_at_length old, admission_at_length now, same]
  obtain ⟨ys, base, op, head, cap, cy, right, tyEq, storage, desc, len, fit, grow, shrink⟩ :=
    crossed w n m word old now same v xs r rest cx left pos
  exact lookup_kept cx cy (Ne.symm ne) (by rw [word] at unfrozen; exact unfrozen) left right path pos tyEq storage
    desc len fit old now
    (fun up => ⟨windows, grow up⟩) (fun down => ⟨apart, shrink down⟩)

end Kernel.DescribeProof.Returns
