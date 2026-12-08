import Whitefoot.Carried

/-!
# The statements of part L11

Each statement is a closed `Prop` listed in `theorems.txt`; the proofs are in
`CarriedProofs.lean`.
-/

namespace Kernel

/-- Over a program whose instances are closed under owned-part steps, the
computed list is exactly INV-2's carried set, each member once: the bound on
the levels never cuts a path. -/
def CarriedEnumerates : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    Closed base inp → T ∈ inp.instances →
      (∀ c, c ∈ carried base inp T ↔ Carries base inp T c) ∧ (carried base inp T).Nodup

/-- The computed list is in the carried set's order. -/
def CarriedOrdered : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    (carried base inp T).Pairwise carriedBefore

/-- Where `present` lists exactly the subscripts whose slot holds a part, a
carried invariant holds over a read of a value at every tuple of its
subscripts' values exactly when it holds at the tuples the walk visits. -/
def LiftMeansParts : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (f : RelFrame inp.setting) (t : Term)
    (T : base.Ty) (c : Lifted base.Ty),
    SlotsPresent base inp → c ∈ carried base inp T →
    (∃ cur e, readAt inp.setting f false t = some (cur, T, e)) →
    (Lifted.holds inp.setting f t c ↔ walkHolds inp.setting inp.present f t c)

/-- A value holds every invariant its type carries when the part it holds at
one path and one tuple of that path's subscripts holds every invariant the
part's type carries, and every other carried instance, at a path that does
not extend that one or at a tuple that does not extend that tuple, holds.
The frame is the one after a value is stored at that part, so a payload
selection on the path is read from the new outer value. -/
def StoredPartKeepsCarried : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (f : RelFrame inp.setting) (t : Term)
    (T U : base.Ty) (p : List (Nat × PartStep base.Ty)) (tys : List base.Ty) (s : List Int),
    PathReaches base inp T p tys U → s.length = subscriptsOf p →
    Term.definedIn inp.setting (f.bindAll ((pathNames t p).zip s))
        (pathTerm t (pathNames t p) (p.map (·.2))) = true →
    (∀ c' ∈ carried base inp U,
      Lifted.holds inp.setting (f.bindAll ((pathNames t p).zip s))
        (pathTerm t (pathNames t p) (p.map (·.2))) c') →
    (∀ c ∈ carried base inp T, ∀ subs : List Int, subs.length = c.subscripts →
      ¬ ((p.map (·.1)).IsPrefix c.places ∧ s.IsPrefix subs) →
      Lifted.holdsAt inp.setting f t c subs) →
    ∀ c ∈ carried base inp T, Lifted.holds inp.setting f t c

/-- The steps `stepsOf` gives an L3 type reach the types its Parts cell
gives, in order. -/
def StepsOfAreOwnedParts : Prop :=
  ∀ (inv : Inventory) (t : Ty), (stepsOf inv t).map PartStep.ty = ownedStepTys inv t

end Kernel
