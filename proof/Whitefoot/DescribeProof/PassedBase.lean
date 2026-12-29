import Whitefoot.DescribeProof.Expressions.HoldersKept
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.PassedApart
import Whitefoot.OwnProofs.PlaceReads
import Whitefoot.OwnProofs.RowEstablished

/-!
# A call leaves the base of a range it passes (part L8, #2162)

A range without elements selects no place, so that its places are held says
nothing of its base. Chapter 7 gives the base its own argument. The range is
formed below a location of the binding the base lies in, whose owner is live
before the call. An ordinary call moves no owner of a reference it passes
(`notMoved`). An in-place update may take its target, which it compared with
the base of each range it passes (`CallWrites.target_apart`), so a target that
is the whole binding was not taken. The binding holds a value where the call
is made.
-/

namespace Kernel.DescribeProof

open CallAccess (callActuals)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The binding of the activation that the base of a passed range lies in holds
a value in the store the row leaves. -/
theorem base_present (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry bindings dests resume) {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {act : ActId} (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ cb.params) (passed : (entryName x, v) ∈ bindings) {b : RunBase}
    (hb : v.base = some b) {y : String} (root : b.toPlace.root = .binding d.f.act y) :
    d.store.root? (.binding d.f.act y) ≠ none := by
  intro none_
  have empty : d.store.get? (Place.binding d.f.act y) = none := (Store.get?_root _ _).trans none_
  obtain ⟨⟨_, bound⟩, call⟩ := d.checkedCall ctl last callee body
  have bind : EntryBindings cb d.store act bindings := ⟨fresh, bound.distinct, bound.names, bound.copies⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem param
  obtain ⟨v', hm, i, a, eq, actual, typed, arg, _⟩ := call.atParam bind hk
  subst eq
  obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies param
  obtain rfl : v = w := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup two))
  obtain rfl : v = v' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
  obtain ⟨ts, l, targets, loc, holds⟩ := arg.location
  obtain ⟨resolved, holds⟩ := argLocHolds_parts holds
  have outside := (Bool.and_eq_true_iff.mp (d.comparisonAt d.finalBoundary).1.held).1
  have under := EventCut.base_root outside resolved holds hb root
  have alive := (call.origin actual typed arg).live loc under fun g hg hv r mem root =>
    d.reached.targetsBeforeLast d.body d.atNode d.state g hg hv r mem y root
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have pass : Arg.ref a ∈ callActuals e := List.mem_of_getElem? actual
  obtain ⟨pairs, whole⟩ := lastCallChecks formed apart last callee
  have still := notMoved pairs whole pass loc under
  rcases Ev.callee_some callee with ⟨xs, names, rfl⟩ | ⟨p, xs, rfl⟩
  · have there := Occupancy.present_at_call d (StructuralRow.split_last last)
      (no_tail_of_ends (e := .call fa xs ws names false) rfl rfl (StateLanding.tail_ends d.toRowWhole) last) alive fun q hq => still q hq
    simp only [Store.holds, empty, Option.isSome_none] at there
    cases there
  · have args := (stepLeaves_parts d.stepChecks.2).callArgsMatch
    rw [ctl] at args
    obtain ⟨_, dest, single, _⟩ := callArgsMatch_update last args
    have alone : d.ctl.pendingDest = [dest] := by
      rw [ctl]
      exact single
    have live : y ∈ d.output.live := by
      rw [d.output_after, Creation.last_event last, List.foldl_append]
      exact localArgumentLive formed apart last callee pass loc under alive
    have own : d.b.isOwn y = true := by
      have after := (RowOwners.row_facts d.toRowRun).1.events (RowOwners.row_facts d.toRowRun).2
      rw [d.output_after] at live
      exact after.own y live
    obtain ⟨u, decl⟩ := PlaceReads.own_decl own
    have fit := d.fitParts.1
    simp only [liveFit, List.all_eq_true] at fit
    have fit := fit y live
    simp only [decl, alone, holdsFitExcept, empty, Bool.or_false, exemptUnder, List.contains_iff_mem, List.mem_filterMap,
      List.mem_singleton] at fit
    obtain ⟨_, same, cut⟩ := fit
    rw [same] at cut
    have here : dest = Place.binding d.f.act y := by
      obtain ⟨r, path⟩ := dest
      split at cut
      · next cover =>
        have at_ : r = (Place.binding d.f.act y).root := (ov_covers_iff.mp cover).1
        have nil : path = [] := by simpa [Place.binding] using cut
        rw [at_, nil]
        rfl
      · split at cut
        · next cover =>
          obtain ⟨at_, tail, whole⟩ := ov_covers_iff.mp cover
          have at_ : Root.binding d.f.act y = r := at_
          have nil : path = [] := (List.append_eq_nil_iff.mp (show path ++ tail = [] from whole)).1
          rw [← at_, nil]
          rfl
        · cases cut
    subst here
    have off := (CallWrites.target_apart d ctl last body fresh hk passed targets alone empty).2 b hb
    have cover : (Place.binding d.f.act y).covers b.toPlace = true :=
      ov_covers_iff.mpr ⟨root, b.toPlace.path, rfl⟩
    exact Bool.noConfusion (off.symm.trans cover)

end Kernel.DescribeProof
