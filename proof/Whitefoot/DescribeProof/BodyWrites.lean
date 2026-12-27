import Whitefoot.DescribeProof.AfterReturn
import Whitefoot.DescribeProof.BodyKept
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.DescribeProof.JoinWrite
import Whitefoot.OwnProofs.OwedRetire

/-!
# The caller's store after returning to bindings (part L8, #2187)

A result can overwrite a binding that the caller had left empty. Compare
stores outside the pending destinations, adding each back when written.
This works for a single declaration, the fields of a tuple and the slots
of a later row, including the case of no destinations.
-/

namespace Kernel.DescribeProof

open StrandLocal

variable {s : StrandId} {holding : List ObjId} {callee : ActId} {u v t : Store}

/-- Dropping the callee leaves the roots compared at its return. -/
theorem drop_kept (same : SameOn (KeptRoot s holding callee) u v) :
    SameOn (KeptRoot s holding callee) v (u.dropActivation callee) := by
  constructor
  · intro r hr
    exact (FrameStep.root?_drop_other u callee hr.2).trans (same.root r hr).symm
  · intro a x hx
    have ne : a ≠ callee := fun eq => hx.2 x (by rw [eq])
    rw [FrameStep.mem_drop, and_iff_left ne]
    exact (same.act a x hx).symm

private theorem emptied_acts : ∀ (ps : List Place) (u : Store), (u.emptied ps).acts = u.acts
  | [], _ => rfl
  | p :: ps, u => by
    change (((u.put p none).getD u).emptied ps).acts = _
    rw [emptied_acts ps]
    cases put : u.put p none with
    | none => rfl
    | some _ => exact FrameStep.put_acts put

/-- Write the components in their return order. -/
def putBindings (u : Store) (ds : List Place) (rs : List Owned) : Store :=
  (ds.zip rs).foldl (fun w x => w.setRoot x.1.root (some (.owned x.2))) u

private theorem bindings_agree {Z : Root → Prop} :
    ∀ (ds : List Place) (rs : List Owned) {u v t : Store},
    (∀ d ∈ ds, d.path = []) → (ds ≠ [] → rs.length = ds.length) →
    StepShares.Puts v (ds.zip (rs.map Held.owned)) t →
    (∀ r, Z r → (∀ d ∈ ds, r ≠ d.root) → v.root? r = u.root? r) →
    (∀ a x, Z (.binding a x) → (a ∈ v.acts ↔ a ∈ u.acts)) →
    SameOn Z (putBindings u ds rs) t
  | [], _, _, v, t, _, _, puts, same, acts => by
    change t = v at puts
    subst t
    exact ⟨fun r hr => same r hr (by simp), acts⟩
  | d :: ds, [], _, _, _, _, size, _, _, _ => by
    cases size (List.cons_ne_nil _ _)
  | d :: ds, x :: xs, u, v, t, whole, size, puts, same, acts => by
    obtain ⟨w, _, put, rest⟩ := puts
    have eq : v.setRoot d.root (some (.owned x)) = w := by
      change v.put d (some (.owned x)) = some w at put
      simpa only [Store.put, whole d List.mem_cons_self, Option.some.injEq] using put
    subst w
    refine bindings_agree ds xs (u := u.setRoot d.root (some (.owned x)))
      (fun p hp => whole p (List.mem_cons_of_mem _ hp))
      (fun _ => Nat.succ.inj (size (List.cons_ne_nil _ _))) rest ?_ acts
    intro r hr off
    by_cases e : r = d.root
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact same r hr (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact e
        · exact off p h)

/-- Emptying a destination before a return makes no difference to the
caller once the machine has written all the results. -/
theorem bindings_written {ds : List Place} {rs : List Owned} {empty : List Place}
    (whole : ∀ d ∈ ds, d.path = []) (sub : ∀ p ∈ empty, p ∈ ds)
    (same : SameOn (KeptRoot s holding callee) v (u.emptied empty))
    (size : ds ≠ [] → rs.length = ds.length)
    (puts : StepShares.Puts (v.dropActivation callee) (ds.zip (rs.map Held.owned)) t) :
    SameOn (KeptRoot s holding callee) (putBindings u ds rs) t := by
  have kept := drop_kept same
  refine bindings_agree ds rs whole size puts ?_ ?_
  · intro r hr off
    rw [kept.root r hr]
    exact emptied_apart (q := ⟨r, []⟩) empty u fun p hp => by
      exact ov_overlaps_of_root (off p (sub p hp)).symm
  · intro a x hx
    rw [kept.act a x hx, emptied_acts]

/-- On the caller's roots a body returning one value has the same effect
on validity as a join writing one value. The callee's scope ends first. -/
theorem body_write {P : Type} {M : Machine P} {o o' : StrandId} {p : Place} {before after : History}
    (trace : after = Creation.appendEvents (Creation.appendEvents before s o (activationEnd M callee))
      s o' [.access { kind := .write, place := p }]) :
    Arrivals.JoinWrite (KeptRoot s holding callee) before after p := by
  refine ⟨(activationEnd M callee).map (fun k => ⟨s, k, o, false⟩), [],
    ⟨s, .access { kind := .write, place := p }, o', false⟩, ?_, rfl, ?_, by simp⟩
  · rw [trace, Creation.append_cons, Creation.append_nil]
    simp [Creation.appendEvents]
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    obtain ⟨roots, rfl, own⟩ := OwedRetire.activationEnd_own hk
    refine ⟨fun _ _ _ eq => by cases eq, fun _ eq => by cases eq, ?_, fun _ eq => by cases eq⟩
    intro rs eq r hr kept
    cases eq
    obtain ⟨x, at_⟩ := own r hr
    exact kept.2 x at_

/-- A single destination receives the packed value itself. -/
theorem one_binding_written {d : Place} {rs : List Owned} {empty : List Place}
    (whole : d.path = []) (sub : ∀ p ∈ empty, p ∈ [d])
    (same : SameOn (KeptRoot s holding callee) v (u.emptied empty))
    (size : [d] ≠ [] → rs.length = [d].length)
    (puts : StepShares.Puts (v.dropActivation callee) ([d].zip (rs.map Held.owned)) t) :
    SameOn (KeptRoot s holding callee) (u.setRoot d.root (some (.owned (packResults rs)))) t := by
  have writes := bindings_written (ds := [d]) (rs := rs) (by simpa using whole) sub same size puts
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (size (List.cons_ne_nil _ _))
  exact writes

end Kernel.DescribeProof
