module

public import Whitefoot.DescribeProof.Expressions.HoldersKept
public import Whitefoot.OwnProofs.ExitGuards
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.PassedApart
public import Whitefoot.OwnProofs.PlaceReads
public import Whitefoot.OwnProofs.RowEstablished
public import Whitefoot.StateCode

/-!
# A call leaves the bindings its references lie in (part L8, #2162, #2136)

A range without elements selects no place, so that its places are held says
nothing of its base. Chapter 7 gives the base its own argument. The range is
formed below a location of the binding the base lies in, whose owner is live
before the call. An ordinary call moves no owner of a reference it passes
(`notMoved`). An in-place update may take its target, which it compared with
the base of each range it passes (`CallWrites.argument_target_apart`), so a target that
is the whole binding was not taken. The binding holds a value where the call
is made. The same holds of a place the reference selects (`argument_present`).
None of this asks where the call goes, so it is said of a host call too
(`PassedHost.lean`).

A binding without a value therefore ends no reference the call passes: it holds
none of its places, its base or the key sets it depends on (`unrooted_spares`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open CallAccess (callActuals)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A binding without a value ends no reference that lies in it with no place it
selects and no base, and whose key sets have values. -/
theorem unrooted_spares {lent : ObjId → Bool} {store : Store} {u : Held} {act : ActId} {y : String}
    (away : ∀ q : Place, (q ∈ u.targets.getD [] ∨ ∃ b, u.base = some b ∧ b.toPlace = q) →
      q.root ≠ .binding act y)
    (selectors : selectorRootsLive lent store u = true) (none_ : store.root? (.binding act y) = none) :
    u.endedBy (.consume (Place.binding act y)) = false := by
  refine Bool.eq_false_iff.2 fun ends => ?_
  unfold Held.endedBy at ends
  rcases Bool.or_eq_true_iff.1 ends with ends | ends
  · obtain ⟨q, hq, cover⟩ := List.any_eq_true.1 ends
    have cover : (Place.binding act y).covers q = true := cover
    exact away q (.inl hq) (ov_covers_iff.1 cover).1
  · have ends : (u.base.toList.map (·.toPlace) ++ u.selectors).any
        (fun q => (Place.binding act y).covers q) = true := ends
    obtain ⟨q, hq, cover⟩ := List.any_eq_true.1 ends
    have root : q.root = .binding act y := (ov_covers_iff.1 cover).1
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact away _ (.inr ⟨b, Option.mem_toList.1 hb, rfl⟩) root
    · have live : selectorBacked (store.get? q) = true := List.all_eq_true.1
        (show (u.selectors.all fun q => selectorBacked (store.get? q)) = true from (Bool.and_eq_true_iff.mp selectors).1) q hq
      have empty : store.get? q = none := FrameStep.get?_of_root?_none (by rw [root]; exact none_)
      rw [empty] at live
      exact absurd (show false = true from live) Bool.false_ne_true

/-- A binding of the activation that a passed reference lies in, by a place it
selects or by the base of its range, holds a value in the store the row leaves,
where an update took no target at or above that place. -/
theorem argument_present (d : RowDone C P Ty) {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    {args : List (String × Held)} (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    {i : Nat} {a : RPlace Ty} {t : Ty} {v : Held} (actual : (callActuals e)[i]? = some (.ref a))
    (typed : TypedArgument d.context t a)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) a v)
    {y : String} {q : Place} (within : q ∈ v.targets.getD [] ∨ ∃ b, v.base = some b ∧ b.toPlace = q)
    (root : q.root = .binding d.f.act y)
    (taken : ∀ p g xs us, e = .update p g xs us → ∃ dest, d.ctl.pendingDest = [dest] ∧
      (d.store.get? dest = none → dest.covers q = false)) :
    d.store.root? (.binding d.f.act y) ≠ none := by
  intro none_
  have empty : d.store.get? (Place.binding d.f.act y) = none := (Store.get?_root _ _).trans none_
  obtain ⟨ts, l, targets, loc, holds⟩ := arg.location
  obtain ⟨resolved, holds⟩ := argLocHolds_parts holds
  have outside := (Bool.and_eq_true_iff.mp (d.comparisonAt d.finalBoundary).1.held).1
  have under : l.root = .binding y := by
    rcases within with mem | ⟨b, hb, rfl⟩
    · rw [targets] at mem
      exact RowHeldFit.local_root outside resolved holds mem root
    · exact EventCut.base_root outside resolved holds hb root
  have alive := (call.origin actual typed arg).live loc under fun g hg hv r mem root =>
    d.reached.targetsBeforeLast d.body d.atNode d.state g hg hv r mem y root
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have pass : Arg.ref a ∈ callActuals e := List.mem_of_getElem? actual
  obtain ⟨pairs, whole⟩ := lastCallChecks formed apart last callee
  have still := notMoved pairs whole pass loc under
  rcases Ev.callee_some callee with ⟨xs, names, rfl⟩ | ⟨p, xs, rfl⟩
  · have there := Occupancy.present_at_call d (StructuralRow.split_last last)
      (no_tail_of_ends (e := .call fa xs ws names false) rfl rfl (StateLanding.tail_ends d.toRowWhole) last)
      alive fun p hp => still p hp
    simp only [Store.holds, empty, Option.isSome_none] at there
    cases there
  · obtain ⟨dest, alone, off⟩ := taken p fa xs ws rfl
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
    have cover : (Place.binding d.f.act y).covers q = true := ov_covers_iff.mpr ⟨root, q.path, rfl⟩
    exact Bool.noConfusion ((off empty).symm.trans cover)

/-- The binding of the activation that the base of a passed range lies in holds
a value in the store the row leaves. -/
theorem base_present (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry bindings dests resume) {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {cb : Body Ty}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb)
    {act : ActId} (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) {x : String} {t : Ty} {v : Held}
    (param : (x, t, BindMode.ref) ∈ cb.params) (passed : (entryName x, v) ∈ bindings) {b : RunBase}
    (hb : v.base = some b) {y : String} (root : b.toPlace.root = .binding d.f.act y) :
    d.store.root? (.binding d.f.act y) ≠ none := by
  obtain ⟨⟨_, bound⟩, call⟩ := d.checkedCall ctl last callee body
  have bind : EntryBindings cb d.store act bindings := ⟨fresh, bound.distinct, bound.names, bound.copies⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem param
  obtain ⟨v', hm, i, a, eq, actual, typed, arg, _⟩ := call.atParam bind hk
  subst eq
  obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies param
  obtain rfl : v = w := Option.some.inj ((bind.lookup passed).symm.trans (bind.lookup two))
  obtain rfl : v = v' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
  obtain ⟨ts, _, targets, _, _⟩ := arg.location
  refine argument_present d last callee call actual typed arg (.inr ⟨b, hb, rfl⟩) root fun _ _ _ _ is => ?_
  subst is
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj callee)
  have args := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  rw [ctl] at args
  obtain ⟨_, dest, single, _⟩ := callArgsMatch_update last args
  have alone : d.ctl.pendingDest = [dest] := by
    rw [ctl]
    exact single
  exact ⟨dest, alone, fun gone =>
    (CallWrites.target_apart d ctl last body bind.fresh hk passed targets alone gone).2 b hb⟩

end Kernel.DescribeProof
