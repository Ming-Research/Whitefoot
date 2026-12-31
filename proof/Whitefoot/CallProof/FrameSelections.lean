module

public import Whitefoot.CallProof.FrameNames
public import Whitefoot.OwnProofs.NamedSelections

/-! # A frame's names matter only at the root of a path [REF-1]

The exchange of names changes the whole store. The selection of a path
is nevertheless the ordinary one in the physical store, read in the
activation that owns its root (`FrameNames.owner`). So a statement about
one path can use that activation and leave the store alone. Only a
comparison of two paths with different owners needs the exchange.
-/

@[expose] public section


namespace Kernel.CallProof.FrameNames

variable {T : Type}

/-- The same contents with no record of activations. Selections do not
read that record, so a law asking for it applies to every store. -/
def bare (s : Store) : Store := { s with acts := [] }

theorem step_bare (tc : TypeCells T) (v : Valuation) (s : Store) (u : Sel) (a : StepR T) :
    selStep tc v (bare s) u a = selStep tc v s u a := by
  cases u <;> cases a <;> rfl

theorem rootSel_bare (s : Store) (a : ActId) (x : SRoot) : rootSel (bare s) a x = rootSel s a x := by
  cases x <;> rfl

theorem steps_bare (tc : TypeCells T) (v : Valuation) (s : Store) :
    (fun (acc : Option Sel) (a : StepR T) => acc.bind fun x => selStep tc v (bare s) x a) =
      fun acc a => acc.bind fun x => selStep tc v s x a := by
  funext acc a
  cases acc with
  | none => rfl
  | some u => exact step_bare tc v s u a

variable (N : FrameNames)

theorem named_bare (s : Store) :
    NamedAs N.exchange (fun _ => True) (bare s) (bare (N.store s)) where
  root r := s.root?_renamed N.inj r
  live r := by
    cases r with
    | binding a x =>
      obtain ⟨b, eq⟩ := (swapOwner_rootMap N.act N.home).binding a x
      exact (congrArg (bare (N.store s)).rootExists eq).trans rfl
    | _ => rfl
  held _ _ _ := trivial

theorem store_twice (s : Store) : N.store (N.store s) = s := by
  have same : (s.roots.map fun x => (N.exchange x.1, x.2.renamed N.exchange)).map
      (fun x => (N.exchange x.1, x.2.renamed N.exchange)) = s.roots.map id := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => Prod.ext (N.twice x.1) (N.held_twice x.2)
  exact congrArg (fun r => { s with roots := r }) (same.trans (List.map_id _))

theorem optional_twice (u : Option Sel) : (u.map N.selection).map N.selection = u := by
  cases u with
  | none => rfl
  | some u => exact congrArg some (N.selection_twice u)

/-- The activation in which the physical store holds a path's root. -/
def owner (x : SRoot) : ActId := MemberSelections.rootAct N.home N.act x

theorem exchange_owned (x : String) : N.exchange (.binding (N.home x) x) = .binding N.act x := by
  rw [← N.binding, N.twice]

variable [DecidableEq T]

/-- The frame's selection of a location is the physical one at its
root's owner. A summary starts at the target its loop head recorded,
so it reads no root at all. -/
theorem select_store (tc : TypeCells T) (v : Valuation) (s : Store) (tg : Nat × String → Option Sel)
    (l : Loc T) : N.select tc v (N.store s) tg l = l.select tc v s (N.owner l.known.root) tg := by
  cases l with
  | path p =>
    have eq := MemberSelections.path (N.named_bare s) (swapOwner_rootMap N.act N.home) N.inj
      N.exchange_owned tc v p
    unfold concretize at eq
    rw [steps_bare, steps_bare, rootSel_bare, rootSel_bare] at eq
    exact (congrArg (Option.map N.selection) eq).trans (N.optional_twice _)
  | cover a t ss m =>
    have eq := MemberSelections.walk (left := selStep tc v (bare s)) (right := selStep tc v (bare (N.store s)))
      (MemberSelections.step (N.named_bare s) N.inj tc v) ss (tg t)
    rw [steps_bare, steps_bare] at eq
    exact (congrArg (Option.map N.selection) eq).trans (N.optional_twice _)

/-- The same for any store with frame names, a recalled one included. -/
theorem select_owner (tc : TypeCells T) (v : Valuation) (viewed : Store) (tg : Nat × String → Option Sel)
    (l : Loc T) : N.select tc v viewed tg l = l.select tc v (N.store viewed) (N.owner l.known.root) tg := by
  have eq := N.select_store tc v (N.store viewed) tg l
  rwa [N.store_twice] at eq

/-- Outside a member the owner of every root is the frame itself. -/
theorem owner_ordinary (g : Frame SourcePt) (plain : g.point.callAct? = none)
    (outside : g.point.inside = none) (x : SRoot) : (ofFrame g).owner x = g.act := by
  cases x <;> simp [owner, MemberSelections.rootAct, ofFrame, plain, outside, homeIn]

#print axioms select_store
#print axioms select_owner
#print axioms owner_ordinary

end Kernel.CallProof.FrameNames
