module

public import Whitefoot.DeclaredInvariants
public import Whitefoot.CarriedStatements

/-!
# The statements over the positions that carry invariants (part L11)

Each statement is a closed `Prop`; the proofs are in
`DeclaredInvariantProofs.lean`. They say what the limit's verdict decides,
that it judges every type REL-3's type invariant row reads an invariant from
at a function's boundary, and that a position, a path and a declaration's
place tell the carried invariants there apart.
-/

@[expose] public section


namespace Kernel

/-- INV-2's verdict over a list of positions: it rejects nothing exactly where
each position's type is within the carrying limit, and otherwise names the
first position whose type is over it, that type's refused item (`CarryExcess`)
and the number of distinct steps on a way to the item's invariant. -/
def CarryLimitRejectionDecides : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (at_ : List (String × base.Ty)),
    SameTypes base → Closed base inp → (∀ q ∈ at_, q.2 ∈ inp.instances) →
      (carryLimitRejection inp at_ = none ↔ ∀ q ∈ at_, WithinCarryLimit base inp q.2) ∧
        ∀ r, carryLimitRejection inp at_ = some r →
          ∃ before after, at_ = before ++ (r.position, r.carrying) :: after ∧
            (∀ q ∈ before, WithinCarryLimit base inp q.2) ∧
            CarryExcess base inp r.carrying r.refusal.item ∧
            Ways base inp r.carrying r.refusal.item.owner r.refusal.ways

/-- Every carried invariant that REL-3's type invariant row reads at a
function's boundary is carried by a type `boundaryTypes` gives there, so the
limit's verdict over those types covers each list the row reads. -/
def BoundaryTypesCarry : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (ctx : PlaceCtx inp.setting) (x : String)
    (c : Lifted base.Ty) (k : PlaceKind),
    (x, c, k) ∈ invariantPositions inp.setting ctx →
      ∃ T : base.Ty, (x, T) ∈ boundaryTypes inp.setting ctx ∧ c ∈ carried base inp T

/-- DIAG-2's identity of a carried obligation at a function's boundary: two
entries of REL-3's type invariant row with one parameter or result, one kind,
one path, given by its steps' places, and one place among their declaring
type's invariants are one entry. The parameters and the results have distinct
names, and a reference's own type carries nothing: what it carries is its
referent's. -/
def CarriedPositionsDistinct : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (ctx : PlaceCtx inp.setting),
    (ctx.params.map (·.1)).Nodup → (ctx.results.map (·.1)).Nodup →
    (∀ x ∈ ctx.params.map (·.1), x ∉ ctx.results.map (·.1)) →
    (∀ q ∈ ctx.params, ∀ U, inp.setting.referent q.2 = some U → carried base inp q.2 = []) →
    ∀ p ∈ invariantPositions inp.setting ctx, ∀ q ∈ invariantPositions inp.setting ctx,
      p.1 = q.1 → p.2.2 = q.2.2 → Lifted.places p.2.1 = Lifted.places q.2.1 →
        Lifted.rank p.2.1 = Lifted.rank q.2.1 → p = q

end Kernel
