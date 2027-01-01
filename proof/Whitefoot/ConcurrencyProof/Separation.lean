module

public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.LaunchAccesses

/-!
# Block R1 of part L12's proofs (#830)

Proves `StartedStrandIsolated` and `PermissionSeparates`.

A started strand is isolated by the ordinary run's log (`Ordinary.logged`):
each access is at a place on its strand's side of each context boundary. The
step that ends an execution lies on no path to an unended machine, so its
events are taken apart (`Invariants.endEvents`).

Two members of a taken site are children of one launch
(`LaunchAccesses.sharedLaunch`), and no access below either, but for an
object's release, is under a cell of the launch outside the member's own
storage (`LaunchAccesses.accessFar`). So no pair of them is of accumulating
accesses of one cell, and the site's pair judgment keeps every other pair
apart (`JoinSiblingsApart.viewsApart`).
-/

@[expose] public section


namespace Kernel

open Invariants

/-- [WAIT-3]: every access to a binding is made below a started strand exactly
when the binding's activation is below it. -/
theorem startedStrandIsolated : StartedStrandIsolated := by
  intro C P _ c env m values reach rows x e a y n name _ context mem kind root
  cases ended : m.ended with
  | none =>
    exact Ordinary.logged (Ordinary.advancesLocal values rows ended) reach e mem a kind (y, n) name
      root x context
  | some v =>
    have done : m.ended ≠ none := by rw [ended]; exact Option.some_ne_none v
    obtain ⟨u, src, before, last, running⟩ := endedBy reach done
    have adv := Ordinary.advancesLocal values
      (MemberRestriction.localRows (.step _ _ _ _ last (.refl _)) rows) running
    have here : IsContext u x := by
      unfold IsContext Machine.strand? at context ⊢
      rw [← (endKeeps last running done).1]
      exact context
    rcases endEvents before last running done (Ordinary.stateAlong adv ⟨before, .refl _⟩) rows e mem
      with old | fresh
    · exact Ordinary.logged adv before e old a kind (y, n) name root x here
    · exact fresh a kind (y, n) name root x here

/-- [PAR-1], [PAR-2]: accesses of different members of a taken site conflict
only where one of them is the machine's release of an object. -/
theorem permissionSeparates : PermissionSeparates := by
  intro C P Q _ c env J V den m separation positions permitted reach covered sites names i j e e' he he' apart
    relI relJ plain
  obtain ⟨k, k', ⟨y, pre, mem⟩, ⟨y', pre', mem'⟩, taken, taken', origin, site, ne⟩ := apart
  obtain ⟨b, launch, starts, starts'⟩ :=
    LaunchAccesses.sharedLaunch reach mem mem' taken taken' origin site
  cases kind : e.kind with
  | access a =>
    cases kind' : e'.kind with
    | access d =>
      cases writing : a.writes || d.writes with
      | false =>
        obtain ⟨s, _, o, h⟩ := e
        obtain ⟨s', _, o', h'⟩ := e'
        cases kind
        cases kind'
        simp [conflict, he, he', writing]
      | true =>
        have far := LaunchAccesses.accessFar sites permitted names launch starts he kind pre relI
        have sep : d.place.overlaps a.place = false :=
          JoinSiblingsApart.viewsApart separation positions sites permitted launch starts starts' ne mem' mem
            (covered i e a y k he kind relI mem taken pre)
            (covered j e' d y' k' he' kind' relJ mem' taken' pre')
            (Bool.or_eq_true_iff.mp writing) (fun own cl hc both => far.resolve_left own cl hc both.1)
            (plain a kind)
        have sep' : a.overlaps d = false := by
          rw [← sep]
          simp only [Access.overlaps, Place.overlaps, Bool.or_comm]
        obtain ⟨s, _, o, h⟩ := e
        obtain ⟨s', _, o', h'⟩ := e'
        cases kind
        cases kind'
        simp [conflict, he, he', sep']
    | _ =>
      obtain ⟨s', _, o', h'⟩ := e'
      cases kind'
      simp only [conflict, he, he']
  | _ =>
    obtain ⟨s, _, o, h⟩ := e
    cases kind
    simp only [conflict, he]

end Kernel
