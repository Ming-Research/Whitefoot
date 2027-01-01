module

public import Whitefoot.OwnProofs.Interface

/-!
# Inputs to the event induction

The proofs shared by a complete row and a prefix need comparison answers,
separation and binding agreement on arrival. They can use the facts at
strict predecessors, but the current row has yet to establish state fit.
-/

@[expose] public section


namespace Kernel

open SeqRun

structure RowInput (C P Ty : Type) [Code C P] [DecidableEq Ty] extends RowRun C P Ty where
  contents : ∀ {row : Row P} {s : Store} {es : List RowEvent}, RowPrefix st.reach start m.store row s es →
    FrozenFits R.tc (R.rootTy st.frames s) s
  answers : R.AnswersAt m
  outside : R.outsideState m
  alike : rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
    (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true
  past : ∀ u, R.StrictlyBefore m u → R.Reached u
  apart : ∀ (x : String) (t : Ty) (mode : BindMode) (v : Held) (q : Place) (o : ObjId), (x, t, mode) ∈ b.params →
    m.store.root? (.binding f.act (entryName x)) = some v →
    (mode = .ref ∧ (q ∈ v.targets.getD [] ∨ v.basePlace = some q)) ∨ q ∈ v.selectors → q.root = .state o →
    b.stateApart f.act m.store o = true
  agrees : frameAgrees R.lent R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] input = true
  shared : ∃ G, frameShared R.tc (R.val m f) m.store (R.rootTy st.frames m.store) b f.act G input

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

@[reducible] def RowContext.toInput (d : RowContext C P Ty) : RowInput C P Ty where
  toRowRun := d.toRowRun
  contents := d.contents
  answers := d.reached.known.answers
  outside := d.reached.known.outsideState
  alike := d.reached.known.namesAlike _ _ _ _ _ d.running d.point
  past := by
    rintro u ⟨hu, v, src, step, rest⟩
    exact d.reached.passed hu step rest
  apart := d.apart
  agrees := d.agrees
  shared := d.shared

instance : Coe (RowContext C P Ty) (RowInput C P Ty) := ⟨RowContext.toInput⟩
instance : Coe (RowInput C P Ty) (RowRun C P Ty) := ⟨RowInput.toRowRun⟩

theorem RowInput.shares (d : RowInput C P Ty) :
    ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true :=
  d.shared.imp fun _ h => h.1

def RowInput.presentAt (d : RowInput C P Ty) (x : RowAccess d.toRowRun) : Prop :=
  ∀ (name : String) (ts : List Place) (support : RefSupport) (held : Held),
    name ∈ d.node.evs.flatMap Ev.boundRefs →
    .refBind (.binding d.f.act name) ts support ∈ x.added →
    held.targets = some ts → held.support = support →
    ts.all x.before.borrowedThere = true ∧
    (∀ q ∈ support.selectors, q.root ≠ .binding d.f.act name) ∧
    ((ts.all (outsideAct d.f.act) && support.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
      heldFits d.R.lent d.R.tc x.before (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl name)
        d.b name held = true)

end Kernel
