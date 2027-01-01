module

public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.PassedRows
public import Whitefoot.DescribeProof.GuardedStates
public import Whitefoot.StateProof.NamedClauses
public import Whitefoot.StateProof.CarriedOwed
public import Whitefoot.DescribeProof.SuppliedEntry
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.StateProof.ValueFrames

/-!
# The state handed back by a close (part L8, #2176)

Both a direct call and a started call return from a frame. Locate that
frame's entry on the execution, then use the prefix ending at the handback
to read the invariant of the unheld object [STATE-2].
-/

@[expose] public section


namespace Kernel.DescribeProof.ClosedStates

/-- At the return the payload still satisfies the invariants of its type.
The state need no longer be in the store. Only the constants are read there. -/
theorem handback (passes : RowsPassArguments) (apart : EntryArgumentsApart) (objects : ObjectStatesKept)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs) (ways : EveryDescribed KeepsWays)
    (references : ReferencesSelect) {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m n atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId} {under : Strand SourcePt}
    {k : Frame SourcePt} {rs : List Owned} (returns : FrameReturns R src prior s under n later k rs atEnd)
    {fn : String} {sig : EntrySig (R.setting src)} {ty state : (R.setting src).Ty}
    {written : List (R.setting src).Ty} (marked : (R.layout src).supplied k.point = some fn)
    (close : R.Closes src fn) (decl : R.declaration src fn = some (sig, ty, written))
    {vs : List String} {tag i : Nat} (variants : (R.setting src).variants ty = some vs)
    (tagged : (packResults rs).tag? = some tag) (index : indexIn "Some" vs = some tag)
    (field : (R.setting src).payloadField ty "Some" "value" = some (i, state)) :
    ∃ o v, (packResults rs).at? [i] = some v ∧
      InvariantsMet (R.setting src) (R.history src atEnd.trace) n.store (.state o) v state ∧
      ConstantsKept (R.setting src).toRelSetting n.store atEnd.store := by
  have so' := soFar_before so returns.before
  obtain ⟨live, st, found, _, owes, mode, rest, frames⟩ := returns.ready
  obtain rfl := Option.some.inj (found.symm.trans returns.running)
  have run : RunningFrom (R.code src) env (R.startOf src start) n s st k :=
    ⟨reaches_started.1 (newest_reached so'.execution), live, found, owes, mode, rest, frames⟩
  obtain ⟨m₀, before, s₀, st₀, f₀, fn', sig', ty', written', store₀, args, entered⟩ :=
    libraryEntered passes apart covered formed typed others rows ways references R w permits src env start received
      h free n later so' s st k run (h.placed.supplied _ (by rw [marked]; rfl))
  obtain rfl := Option.some.inj (marked.symm.trans entered.run.point)
  cases decl.symm.trans entered.run.declared
  obtain ⟨_, made, earlier, rfl, began⟩ := entered.began
  obtain ⟨store, events, row, endEq⟩ := returns.row
  obtain ⟨o, atClose, past, back⟩ := h.closes _ _ _ _ _ _ _ _ _ _ _ _ close entered.run
    made earlier later began so'.execution entered.stays.same store events rs row vs tag i state variants tagged index field
  obtain ⟨own, one, type⟩ := h.closeTypes _ _ _ _ _ _ _ _ _ _ _ _ close entered.run
    made earlier later began so'.execution entered.stays.same store events rs row vs tag i state variants tagged index field
    o atClose past back
  have here := soFar_before so (back.untilReturn.trans returns.before)
  have reach := newest_reached here.execution
  have all := objects covered formed typed others rows R w permits src env start received h free atClose past here
  obtain ⟨v, payload, held⟩ := back.value
  have running : atClose.ended = none := by
    cases ObjectsMade.reaches_between later n so'.execution back.untilReturn with
    | refl => exact live
    | step _ _ _ _ step _ => exact ReadyArrivalsProof.running_of_stepAt step
  -- The registry distinguishes this state from a word at the very prefix
  -- used by recorded_meets (#2310).
  have shared : HandleMoves.Shared atClose o :=
    (EndedStates.counted (h.runsAt free reach).toLandsAt running).registry.state .shared o (.owned v) held
  have meets := GuardedStates.recorded_meets (h.runsAt free reach).toLandsAt covered here all
    (List.suffix_refl _) one type shared
  have met := ((meets back.free).2 v held).2
  refine ⟨o, v, ?_, StateProof.invariantsMet_store ?_ met, ?_⟩
  · simpa [closedState?, variants, tagged, index, field] using payload
  · exact Others.constants_kept reach (newest_reached so'.execution)
  · rw [endEq, Machine.afterRow_store]
    exact fun x _ _ _ => (ConstantsKept.execRow_consts _ _ row x).symm

open RelSubst

variable {σ : RelSetting}

private theorem subst_over {F G : RelFrame σ} (same : Same F G) {m : List (String × Term)}
    {Ok : String → Prop} {c : Stated} (over : StatedOver Ok c)
    (names : ∀ y, Ok y → NRT F G y (img m y)) (holds : Holds σ F c) : Holds σ G (c.substMany m) := by
  refine holds_subst_on (TOk := NoEntry) same m names c ?_ holds
  cases c with
  | rel r => exact over.2
  | range cl => exact ⟨over.1, fun r hr => (over.2 r hr).2⟩

private theorem other {x y : String} (t : Term) (ne : y ≠ x) : img [(x, t)] y = .name y :=
  img_none (by simp [List.lookup, show (y == x) = false by simpa using ne])

private theorem single (e : RootEntry σ) (a b : Store) (trace : σ.History) :
    (RelFrame.lookup (σ := σ) { entry := a, now := b, history := trace, roots := [e] } e.name) = some e := by
  simp [RelFrame.lookup]

/-- Rename the invariant's binder, then read it through the routed field.
Only the binder changes its meaning at either substitution. -/
theorem routed {x result : String} {c : Stated} {r root : Root} {v w : Owned} {ty state : σ.Ty}
    {a b : Store} {trace : σ.History}
    (names : StatedOver (fun y => y = x ∨ y ≠ "closed state" ∧ y ≠ result) c)
    (part : stepPayload σ "Some" "value" (.held root (.owned w), ty, false) = some (.value v, state, false))
    (holds : Holds σ { entry := a, now := b, history := trace, roots := [⟨x, r, .owned v, state⟩] } c) :
    Holds σ { entry := a, now := b, history := trace, roots := [⟨result, root, .owned w, ty⟩] }
      ((c.substMany [(x, .name "closed state")]).substMany
        [("closed state", .payload (.name result) "Some" "value")]) := by
  let mid : RelFrame σ := { entry := a, now := b, history := trace, roots := [⟨"closed state", r, .owned v, state⟩] }
  have rename : img [(x, Term.name "closed state")] x = .name "closed state" := img_some (by simp [List.lookup])
  have renamed : Holds σ mid (c.substMany [(x, .name "closed state")]) := by
    refine subst_over (F := { entry := a, now := b, history := trace, roots := [⟨x, r, .owned v, state⟩] })
      (G := mid) (m := [(x, .name "closed state")]) ⟨rfl, rfl, rfl⟩ names ?_ holds
    intro y hy
    by_cases eq : y = x
    · rw [eq, rename]
      exact NamedClauses.nrt_root (r := r) (h := .owned v) (ty := state) rfl rfl
        (single ⟨x, r, .owned v, state⟩ a b trace) (single ⟨"closed state", r, .owned v, state⟩ a b trace)
    · rw [other _ eq]
      apply nrt_same
      · exact ⟨rfl, rfl, rfl⟩
      · rfl
      simp [mid, RelFrame.lookup, Ne.symm eq, Ne.symm (hy.resolve_left eq).1]
  have over : StatedOver (fun y => y = "closed state" ∨ y ≠ result) (c.substMany [(x, .name "closed state")]) := by
    refine CarriedOwed.statedOver_subst (fun y hy => ?_) c names
    by_cases eq : y = x
    · rw [eq, rename]
      exact ⟨trivial, fun z hz => Or.inl (List.mem_singleton.1 hz)⟩
    · rw [other _ eq]
      refine ⟨trivial, fun z hz => Or.inr ?_⟩
      rw [List.mem_singleton.1 hz]
      exact (hy.resolve_left eq).2
  refine subst_over (F := mid)
    (G := { entry := a, now := b, history := trace, roots := [⟨result, root, .owned w, ty⟩] })
    (m := [("closed state", .payload (.name result) "Some" "value")]) ⟨rfl, rfl, rfl⟩ over ?_ renamed
  intro y hy
  by_cases eq : y = "closed state"
  · have replace : img [("closed state", Term.payload (.name result) "Some" "value")] "closed state" =
        .payload (.name result) "Some" "value" := img_some (by simp [List.lookup])
    rw [eq, replace]
    exact nrt_payload (r := r) (w := v) (ty := state) (c := .value v)
      rfl (single ⟨"closed state", r, .owned v, state⟩ a b trace)
      rfl (single ⟨result, root, .owned w, ty⟩ a b trace) part rfl
  · rw [other _ eq]
    apply nrt_same
    · exact ⟨rfl, rfl, rfl⟩
    · rfl
    simp [mid, RelFrame.lookup, Ne.symm eq, Ne.symm (hy.resolve_left eq)]

theorem some_tag {f : RelFrame σ} {x : String} {r : Root} {w : Owned} {ty : σ.Ty}
    (unbound : f.bound = []) (found : f.lookup x = some ⟨x, r, .owned w, ty⟩)
    (selected : evalRel σ f (.isV (.name x) false "Some") = some true) :
    ∃ vs tag, σ.variants ty = some vs ∧ w.tag? = some tag ∧ indexIn "Some" vs = some tag := by
  rw [evalRel_isV _ _ _ _ rfl, readAt_root (by rw [unbound]; rfl) found] at selected
  change isVOf σ false "Some" (.held r (.owned w), ty, false) = some true at selected
  simp only [isVOf, Cursor.value?] at selected
  cases hv : σ.variants ty with
  | none => simp [hv] at selected
  | some vs =>
    cases hi : indexIn "Some" vs with
    | none => simp [hv, hi] at selected
    | some t =>
      cases ht : w.tag? with
      | none => simp [hv, hi, ht] at selected
      | some tag =>
        have eq : tag = t := by simpa [hv, hi, ht] using selected
        exact ⟨vs, tag, rfl, rfl, eq ▸ hi⟩

end Kernel.DescribeProof.ClosedStates

namespace Kernel

open DescribeProof DescribeProof.ClosedStates in
/-- A close owes the state invariant exactly on the Some route [STATE-2]. -/
theorem closedStatesHold : ClosedStatesHold := by
  intro objects _ covered formed typed others rows ways references _ R w permits src env start received h free m prior so
    s under n later k rs atEnd returns fn sig ty written marked close decl e mem
  obtain ⟨caller, offset, t, target, name, closes⟩ := close
  subst fn
  obtain ⟨_, _, _, _, declared, _, agrees⟩ := h.declarations caller offset t target
  cases decl.symm.trans declared
  unfold Prelude.closedInvariants at mem
  cases field : (R.setting src).payloadField ty "Some" "value" with
  | none => simp [field] at mem
  | some pair =>
    obtain ⟨i, state⟩ := pair
    simp only [field] at mem
    obtain ⟨c, carry, rfl⟩ := List.mem_map.1 mem
    intro selected
    let root := Root.binding k.act sig.contract.result
    let result : RootEntry (R.setting src).toRelSetting := ⟨sig.contract.result, root, .owned (packResults rs), ty⟩
    obtain ⟨vs, tag, variants, tagged, index⟩ := some_tag (r := root) (w := packResults rs) (ty := ty)
      (f := returnFrame (R.setting src) [] result n.store atEnd.store (R.history src atEnd.trace))
      (x := sig.contract.result) rfl (single result _ _ _) selected
    obtain ⟨o, v, payload, inv, constants⟩ := handback rowsPassArguments entryArgumentsApart objects
      covered formed typed others rows ways references h free so returns marked
      ⟨caller, offset, t, target, rfl, closes⟩ decl variants tagged index field
    refine routed (σ := (R.setting src).toRelSetting) (r := .state o) (root := root)
      (v := v) (w := packResults rs) (ty := ty) (state := state) (a := n.store) (b := atEnd.store)
      (trace := R.history src atEnd.trace) (agrees.closeNames closes i state field c carry) ?_ ?_
    · simp [stepPayload, Cursor.value?, Cursor.part, variants, index, tagged, field, payload]
    · let f : RelFrame (R.setting src).toRelSetting := {
        entry := n.store, now := n.store, history := R.history src atEnd.trace
        roots := [⟨((R.setting src).carriedClause c).1, .state o, .owned v, state⟩] }
      refine (StateProof.ValueFrames.holds_values (f := f) (g := { f with now := atEnd.store })
        ⟨rfl, rfl, fun _ _ _ _ => rfl, constants⟩ ?_ _).mp (inv c carry)
      intro en member
      exact ⟨v, by rw [List.mem_singleton.mp member]⟩

end Kernel
