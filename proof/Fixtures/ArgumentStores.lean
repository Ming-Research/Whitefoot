import Whitefoot.DescribeProof.Expressions.CallTaken

/-!
# The destination when a call passes its arguments (#2154)

In `set x = f(r: &x);` the destination is also the referent. The row
has not removed it. A put that changes it satisfies the old condition,
which looked away from all destinations, but violates the store clause
of `ArgumentsGiven`. In contrast a move can leave the destination empty,
including when only one field is taken.
-/

namespace ArgumentStores

open Kernel Kernel.DescribeProof Kernel.DescribeProof.CallTaken

private def act : ActId := ([], 0)
private def x : Place := .binding act "x"
private def entry : SourcePt := { fn := "f", pos := [0] }
private def resume : SourcePt := { fn := "main", pos := [1] }
private def word (n : Int) : Held := .owned (.int 64 false n)
private def full : Store := { acts := [act], roots := [(x.root, word 7)] }
private def changed : Store := full.setRoot x.root (some (word 9))
private def borrowed : Control SourcePt := .call entry (boundArgs ["r"] [("r", .ref x)]) [x] resume

-- The old store clause with the actual destinations and no writes.
example : ∀ q : Place, (∀ e ∈ RowEvent.accesses [], e.kind = .write → e.place.overlaps q = false) →
    (∀ d ∈ [x], d.overlaps q = false) → changed.get? q = full.get? q := by
  intro q _ off
  have put : full.put x (some (word 9)) = some changed := rfl
  exact StateProof.get?_put_apart put (off x List.mem_cons_self)

private theorem rejected : ¬ ArgumentStoresAgree changed full [] borrowed := by
  intro agrees
  have eq := agrees.1 x (by
    intro d mem empty
    obtain rfl := List.mem_singleton.mp mem
    cases empty)
  exact (by decide +kernel : changed.get? x ≠ full.get? x) eq

-- Project the actual statement so weakening it would break the check.
example {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting src)} {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (bad : b.store = changed) :
    ¬ ArgumentsGiven R src m s f st acts info a inputs full [] borrowed b values := by
  intro given
  apply rejected
  rw [← bad]
  exact given.2.2.2.2.1

private def moved (p : Place) : Control SourcePt := .call entry [("old", word 7)] [p] resume
private def took (p : Place) : List RowEvent :=
  [.access { kind := .consume, place := p, updateTarget := true } (some (word 7))]

example : ArgumentStoresAgree full (full.setRoot x.root none) (took x) (moved x) :=
  agrees_of_take (SameOff.of_put (s := full) (q := x) rfl)

private def pair (fields : Parts) : Store :=
  { acts := [act], roots := [(x.root, .owned (.agg false 0 fields))] }
private def left : Parts := .full (.int 64 false 3) .nil
private def before : Store := pair (.full (.int 64 false 7) left)
private def after : Store := pair (.vacant left)
private def field : Place := x.below [0]

example : ArgumentStoresAgree before after (took field) (moved field) :=
  agrees_of_take (SameOff.of_put (s := before) (q := field) rfl)

-- A host result has one destination. The same distinction applies even
-- when the host writes through a reference to that destination.
example : ¬ ArgumentStoresAgree changed full [] (.host "f" [] false x [x] resume) := by
  intro agree
  exact (by decide +kernel : changed.get? x ≠ full.get? x) (agree.1 x (by
    intro d mem empty
    obtain rfl := List.mem_singleton.mp mem
    cases empty))

example : ArgumentStoresAgree before after (took field) (.host "f" [.int 64 false 7] false field [] resume) := by
  have same := SameOff.of_put (s := before) (s' := after) (q := field) rfl
  exact single_destination same

-- Losing the activation leaves every get? unchanged but prevents replay.
private def inactive : Store := { full with acts := [] }

example (p : Place) : inactive.get? p = full.get? p := rfl

example (waits : Bool) : ¬ ArgumentStoresAgree inactive full [] (.host "f" [] waits x [x] resume) := by
  intro agree
  exact (by decide +kernel : inactive.acts ≠ full.acts) agree.2.1

example {a b : Store} (waits : Bool)
    (agree : ArgumentStoresAgree a b (took field) (.host "f" [] waits field [x.below [1]] resume)) :
    (a.get? x).map Held.shape = (b.get? x).map Held.shape := by
  apply agree.2.2
  intro d mem _
  obtain rfl := List.mem_singleton.mp mem
  decide +kernel

example : after.get? (x.below [1]) = some (word 3) := rfl

-- The parent still has its tag and width after both children are taken.
private def sibling := x.below [1]
private def onlyFirst := pair (.full (.int 64 false 7) (.vacant .nil))
private def neither := pair (.vacant (.vacant .nil))

example : ArgumentStoresAgree onlyFirst neither
    (took field ++ [.access { kind := .consume, place := sibling } (some (word 3))]) (moved field) :=
  agrees_of_take ((SameOff.of_put (s := before) (s' := after) (q := field) rfl).put
    (p := sibling) (s' := onlyFirst) (t' := neither) rfl rfl rfl)

example {a b : Store} {events : List RowEvent}
    (agree : ArgumentStoresAgree a b events (moved field)) :
    a.acts = b.acts ∧ (a.get? x).map Held.shape = (b.get? x).map Held.shape := by
  refine ⟨agree.2.1, agree.2.2 x ?_⟩
  intro d mem _
  obtain rfl := List.mem_singleton.mp mem
  decide +kernel

-- A start cannot use the exception for an empty destination, even for
-- the binding of the handle or where an event consumed that binding.
example (dest : Option Place) :
    ¬ ArgumentStoresAgree full (full.setRoot x.root none) (took x) (.start entry [] dest resume none) := by
  intro eq
  have same := congrArg (fun t : Store => t.get? x) (show full = full.setRoot x.root none from eq)
  cases same

-- Only a consumption separates these stores. The operation can precede
-- such an access in its own row, while a start cannot.
example : ArgumentStoresAgree full (full.setRoot x.root none) (took x) (.goto resume) := by
  intro q apart
  have put : full.put x none = some (full.setRoot x.root none) := rfl
  exact (StateProof.get?_put_apart put (apart { kind := .consume, place := x, updateTarget := true }
    List.mem_cons_self rfl)).symm

-- [FN-10] A transfer passes the captured bindings without taking a
-- result destination. Even a consumption cannot mask a store mismatch.
private def transfer : Control SourcePt := .tail entry [("n", word 7)] []

example : transfer.passed = some [("n", word 7)] := rfl

example : transfer.passed ≠ some [("n", word 9)] := by
  intro eq
  have actual : transfer.passed = some [("n", word 7)] := rfl
  cases actual.symm.trans eq

example : ¬ ArgumentStoresAgree full (full.setRoot x.root none) (took x) transfer := by
  intro eq
  have same := congrArg (fun t : Store => t.get? x) (show full = full.setRoot x.root none from eq)
  cases same

end ArgumentStores
