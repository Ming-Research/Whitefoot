module

public import Whitefoot.DescribeStatements.Common
public import Whitefoot.CallProof.RangeElements
public import Whitefoot.StateProof.TypedPath

/-! # The interpretation of a supplied declaration at a calling row -/

@[expose] public section


namespace Kernel.DescribeProof.EntryArguments

open StateProof CallProof

variable {σ : StateSetting}

/-- Use the reference actually evaluated for this parameter, before the
new activation has any bindings. -/
def targetOf (args : List (RootEntry σ.toRelSetting)) (name : String) : Option Sel :=
  (args.find? fun e => e.name == name).bind fun e => e.held.sel?

/-- What the caller evaluated for each reference parameter. The lookup
uses the actual names even when the site named a formal. -/
def Captures (sig : EntrySig σ) (s : Store) (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ x ty, (x, ty, true) ∈ sig.params → ∀ t, σ.referent ty = some t →
    ∃ e y q, params.find? (fun a => a.name == x) = some e ∧ e.ty = ty ∧
      captureTyped σ t (sig.ranges.lookup x) s q e.held = true ∧ e.held.sel? = some y

/-- How chapter 7 types the places of the evaluated operands. -/
def OperandTypes {T K : Type} [DecidableEq T] (sig : EntrySig σ) (tyOf : T → σ.Ty) (actual : Boundary T K)
    (o : OverlapAt T) (rt : Root → Option T) (s : Store) (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ x ty, (x, ty, true) ∈ sig.params → ∀ p ∈ actual.params, p.name = x →
      ∀ e y q, params.find? (fun a => a.name == x) = some e → e.ty = ty →
        captureTyped σ (tyOf p.type) (sig.ranges.lookup x) s q e.held = true → e.held.sel? = some y →
      ∃ u,
        (if (sig.ranges.lookup x).isSome then o.tc.elem p.type = some u else p.type = u) ∧
        (∀ b es ks, e.held = .range b es ks → o.tc.entryView p.type = none → b.keyed = false) ∧
        (∀ z ∈ y.places, ∀ c b v, z.covers c = true → RowEdit.addressTy o.tc s rt c = some b →
          ownedAt s c = some v → ∃ n, fitsF o.tc n b v [] = true) ∧
        ∀ z ∈ y.places, TypedPath.Comes o.tc rt s s z u

variable {T P K : Type} [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K]

/-- Resolution of the parameter-relative paths after substitution at
one call. The starts of the paths are the operands evaluated there. -/
structure DirectPaths (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (site : CallSite) (actual : Boundary T K) (o : OverlapAt T) (v : Valuation)
    (ch : String → CodePath) (targets : String → Option Sel) : Prop where
  cells : o.tc = (r.states fn i).tc
  chosenArg : ∀ x paths, actual.argument site.args x = some (.ref paths) → ch x ∈ paths
  operand : ∀ x u, targets x = some u → ∃ paths l y, actual.argument site.args x = some (.ref paths) ∧
    (r.states fn i).resolve (ch x) = some l ∧
    LocStands (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) l y ∧ u.IsPrefix y
  rooted : ∀ c x ts, o.resolve c = some (.path ⟨.refParam x, ts⟩) → c.root = .refParam x
  suffix : ∀ w c q x ts l, ComparedAs actual site.args ch w c q → c.root = .refParam x →
    o.resolve c = some (.path ⟨.refParam x, ts⟩) → (r.states fn i).resolve (ch x) = some l →
    ∃ us, SameFrom l.endsMany ts us ∧ SamePositions v (r.val m fr) ts us ∧
      (r.states fn i).resolve q = some (l.extend us) ∧
      ∀ k, ∃ n, (r.states fn i).resolve (q.upTo n) = some (l.extend (us.take k))

/-- Reading one vector of operands. Only the argument paths themselves
must stand. For a declared suffix we ask for resolution, including its
cuts, and agreement on positions. The selection of each effect from
the captured contents is proved in `EntryArguments`. -/
def Interpreted (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (site : CallSite) (actual : Boundary T K) (sig : EntrySig σ) (tyOf : T → σ.Ty)
    (o : OverlapAt T) (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∃ rt v ch, RegionReads.EntryPositionsRead σ actual o v sig params m.store ∧
    OperandTypes sig tyOf actual o rt m.store params ∧
    DirectPaths r m fr fn i site actual o v ch (targetOf (σ := σ) params)

end Kernel.DescribeProof.EntryArguments
