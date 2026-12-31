import Fixtures.Calls
import Whitefoot.DescribeProof.HostComparison
import Whitefoot.DescribeProof.HostInputs
import Whitefoot.DescribeProof.HostStore
import Whitefoot.DescribeProof.HostParts
import Whitefoot.DescribeProof.BodyEdges
import Whitefoot.DescribeProof.HostOrder
import Fixtures.ReturnedWrites
import Fixtures.SuppliedCallEnds

/-!
# Where an update writes the result a host call gives

`HostCallsWriteBack` (`Whitefoot/EntryReturnStatements.lean`) says of an in-place
update by a host function what `CallsWriteBack` says of one by a function with a
body: the act after the call writes at the place the row located and its control
carries (`WritesBackAt`), and the result has the type there (`Act.WritesTyped`).
The programs here are run, and both are checked at the machine in which the
host has written through the call's arguments and the result is still to be
written (`HostWrote`). `ReturnedWrites.updateAt` decides the two.

- `updating`: calls that do not wait, of a field and of a whole binding.
- `field`, `element`, `reference`: a call that waits and writes beside its
  target: another field, another element of the target's window, and another
  field behind the reference the target is reached through.

Each is refused where the control carries another place, and for that alone.
-/

namespace HostWriteBack

open Kernel Fixture CallForms CallFormsTesting SuppliedCallStates ReturnedWrites

open Kernel.DescribeProof

-- An argument prefix can pass the syntactic check and still fail
-- NumberList. This example makes no claim that a host call reaches it.
private def entryOperand {σ : StateSetting} (ty : σ.Ty) : Act σ :=
  .entries "x" "length" "map" "set" ty (.name "count")

example {σ : StateSetting} (ty : σ.Ty) :
    Formed.ArgumentActs [entryOperand (σ := σ) ty] :=
  Formed.argument_one rfl

example {σ : StateSetting} (st : State σ) (ty : σ.Ty) (a : ArrivalAt σ)
    (inputs : SValuation → Prop) :
    ¬ HostCalls.HostNameStart st [entryOperand (σ := σ) ty] a inputs := by
  rintro ⟨made, kept, _⟩
  exact kept.2.1

-- With no trailing operands the saved update value still occupies
-- the first slot. The trailing walk cannot account for that slot.
example {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {up : TargetUpdate}
    {mk : SourcePt → List Passed → SourcePt} {resume : Option SourcePt}
    {initial store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (empty : up.rest = [])
    (ran : execRow r (targetUpdateRow mk prm src act scope fuel up resume) initial [] =
      .ok store events (.host fn args waits dest writes next)) :
    ∃ old bindings, passArgs up.target.params [old] = .ok bindings ∧ HostCalls.ownedInputs [old] = args := by
  obtain ⟨_, _, _, old, _, _, _, tail, bindings, _, _, pass, owned, _, walk, _⟩ :=
    HostCalls.target_update_inputs ran
  have count := HostCalls.argument_count walk
  rw [empty] at count
  have nil : tail = [] := List.length_eq_zero_iff.mp count
  subst tail
  exact ⟨old, bindings, pass, owned⟩

-- The event checks the references, while the control supplies the owned
-- argument. Changing just that argument preserves the event comparison.
example (p : Place) (a b : Owned) (different : a ≠ b) :
    let xs := [Held.owned a, Held.ref p [], Held.ref p []]
    let ys := [Held.owned b, Held.ref p [], Held.ref p []]
    (∀ (i : Nat) u, xs[i]? = some u → u.targets.isSome = true → ys[i]? = some u) ∧
      HostCalls.ownedInputs xs ≠ HostCalls.ownedInputs ys := by
  intro xs ys
  constructor
  · intro i u at_ ref
    cases i with
    | zero =>
      have eq : Held.owned a = u := Option.some.inj at_
      subst u
      cases ref
    | succ => exact at_
  · simp [HostCalls.ownedInputs, xs, ys, different]

example {xs ys checked : List Held}
    (flags : xs.map (·.targets.isSome) = ys.map (·.targets.isSome))
    (owned : HostCalls.ownedInputs xs = HostCalls.ownedInputs ys)
    (left : ∀ (i : Nat) u, xs[i]? = some u → u.targets.isSome = true → checked[i]? = some u)
    (right : ∀ (i : Nat) u, ys[i]? = some u → u.targets.isSome = true → checked[i]? = some u) :
    xs = ys :=
  HostCalls.same_host_inputs flags owned left right

-- The answer can stop after one of two writes. A reference still
-- present after that prefix must have been present before the call.
example {σ : StateSetting} {a : Store} {p q at_ : Place} {t u : σ.Ty} {value ref : Held}
    (fit : hostWritesFit σ [(p, t), (q, u)] [value] = true)
    (found : (hostWritten a [(p, value)]).get? at_ = some ref)
    (isRef : ref.targets.isNone = false) : a.get? at_ = some ref :=
  HostCalls.reference_before_answer _ _ fit found isRef

-- A mixture of plain references and empty ordinary ranges needs
-- neither temporary names nor a version induction for a formal root.
example {R : Reader} {w : Witness R} {src : SourceProgram} {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {st : State (R.setting src)} {pre : List (Act (R.setting src))} {inputs out : SValuation → Prop}
    {info : CallInfo (R.setting src)} {a1 : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (simple : let state := st.applyAll pre
      ∀ v, out v → CoversUnder (R.setting src) state a1 v →
      ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
      ∀ x, info.actualWrite state.canon (e.name, region) = some x →
      ∀ t, StateProof.CallWrites.chosenTargets state v x = [t] →
        HostCalls.PlainReference state x.1 t e.held ∨
          (heldPlaces e.held = [] ∧ state.formal? t.root = none)) :
    HostCalls.HostWriteInputs w src made earlier s g st pre inputs info a1 out params := by
  unfold HostCalls.HostWriteInputs
  intro state v hv cov e he region listed x actual t only indirect
  obtain ⟨empty, ordinary⟩ :=
    (simple v hv cov e he region listed x actual t only).resolve_left indirect
  refine ⟨fun nonempty => (nonempty empty).elim, ?_⟩
  intro d formal
  rw [ordinary] at formal
  cases formal

-- A plain ordinary reference may reach its place through ancestors.
-- A whole write selects exactly the saved place, even without locations.
example {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {info : CallInfo σ} {x : String × RowRegion} {t : RefTarget} {p q : Place}
    {ks : List Place} {ty : σ.Ty} {mode : Option RangeMode}
    (laws : StateLaws σ) (formed : info.formedIn st = true)
    (bare : ∀ w ∈ σ.rowWrites info.callee, w.2 = { path := [] })
    (mem : x ∈ callWrites σ info st.canon) (cover : CoversUnder σ st a v)
    (only : StateProof.CallWrites.chosenTargets st v x = [t])
    (target : targetAt σ st v a.store t (.ref q ks) ty = true)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.ref q ks))
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (typed : captureTyped σ ty mode a.store p (.ref q ks) = true)
    (ordinary : st.formal? t.root = none) (plain : t.capture = .plain)
    (empty : (st.writeSource (st.locationsOf t) t.root x.1).locs = []) :
    rowPlaces σ st v a.store x.1 t x.2 = some [q] := by
  apply HostCalls.resolve_whole laws formed bare mem cover only target held type typed
  intro _ _ _ other
  exact (other ⟨q, ks, rfl, ordinary, plain, empty⟩).elim

namespace HostEffects

open Probe.Calls

-- Two reference positions name the same location. An extra write
-- through the second position still needs its own event contribution.
private def matchesRow (extra : Bool) (offset : Nat) : Bool :=
  let effects := [ent .writes "out" []] ++ if extra then [ent .writes "other" []] else []
  let boundary := bnd [refP "out", refP "other"] effects
  let args := [CallArg.ref [loc "p"], CallArg.ref [loc "p"]]
  (overlapAt []).sameEffects {} offset (boundary.cut.substRow args)
    [(0, .writes, { root := .binding "p" })]

#guard matchesRow false 0
#guard !matchesRow true 0
#guard !matchesRow false 1

end HostEffects

namespace CallerField

private def basePlace := Place.binding ([], 0) "pair"
private def saved : Store :=
  { roots := [(.binding ([], 1) (entryName "pair"), .ref basePlace [])] }
private def fieldWrite (i : Nat) : RowEntry := ⟨.writes, ⟨"pair", [.field i]⟩⟩
private def hostWrite : RowEntry := ⟨.writes, ⟨"out", []⟩⟩

example : HostCalls.BareWrite [hostWrite] "out" :=
  ⟨hostWrite, List.mem_cons_self, rfl, rfl, rfl⟩

example : ¬ HostCalls.BareWrite [fieldWrite 1] "pair" := by
  rintro ⟨item, mem, _, _, empty⟩
  obtain rfl := List.mem_singleton.mp mem
  cases empty

example : ¬ HostCalls.BareWrite [hostWrite] "pair" := by
  rintro ⟨item, mem, _, name, _⟩
  obtain rfl := List.mem_singleton.mp mem
  exact (by decide : "out" ≠ "pair") name

-- The host writes the whole argument, but that argument is only the
-- second field of the caller's saved reference.
private def coveredBy (i : Nat) : Prop :=
  HostCalls.HostSelectedWrite [fieldWrite i] [hostWrite] saved ([], 1)
    "out" (.ref (basePlace.below [1]) []) (.refParam "pair")

example : coveredBy 1 := by
  intro item mem _ _ x root p hp
  obtain rfl := List.mem_singleton.mp mem
  cases root
  rw [heldRowPlaces_ref, List.mem_singleton] at hp
  subst p
  exact ⟨fieldWrite 1, List.mem_cons_self, rfl, rfl, basePlace.below [1],
    List.mem_cons_self, ov_covers_refl _⟩

example : ¬ coveredBy 0 := by
  intro covered
  obtain ⟨e, mem, _, _, z, selected, covers⟩ :=
    covered hostWrite List.mem_cons_self rfl rfl "pair" rfl (basePlace.below [1]) List.mem_cons_self
  obtain rfl := List.mem_singleton.mp mem
  change z ∈ [basePlace.below [0]] at selected
  obtain rfl := List.mem_singleton.mp selected
  exact Bool.false_ne_true covers

-- A field followed by a page is complete up to the field. A saved
-- prefix with the same field has no complete alternative.
example {σ : StateSetting} (st : State σ) (t : RefTarget) (loc : HeaderLoc) :
    HostCalls.FieldWrite st { t with path := [.field "data"], capture := .page "i" } { path := [] } ∧
    ¬ HostCalls.FieldWrite st { t with path := [.field "data"], capture := .saved loc } { path := [] } := by
  constructor
  · refine ⟨[.field "data", .page "i"], List.mem_cons_self, ?_⟩
    intro steps code
    obtain rfl : steps = [] := (Option.some.inj code).symm
    exact List.prefix_refl _
  · rintro ⟨known, mem, _⟩
    change (known, true) ∈ [([RStep.field "data"], false)] at mem
    cases List.mem_singleton.mp mem

end CallerField

-- A caller write covers a descendant of the saved place, even when
-- the version path is not yet known.
example {rows : List RowEntry} {e : RowEntry} {d : FormalReads} {h : Held}
    {z : Place} (entry : e ∈ rows) (write : e.cat = .writes)
    (param : e.path.param = d.parameter) (selected : z ∈ heldRowPlaces e.path (some h)) :
    ∃ path, ReferentVersions.BelowCut rows d h (z.below [1]) path :=
  HostCalls.cut_below_selected entry write param selected (ov_covers_below z [1])

-- One selected element supplies a row witness even if the root is dead.
example {rows : List RowEntry} {d : FormalReads} {h : Held} {q : Place}
    {root : String} {ks : List Place}
    (cuts : ∀ p ∈ heldPlaces (.ref q ks), ∃ path, ReferentVersions.BelowCut rows d h p path) :
    ReferentVersions.Tracked rows (fun _ => False) root d :=
  HostCalls.tracked_of_places (arg := .ref q ks) (by simp [heldPlaces]) cuts

-- A saved location still contributes one prefix. An empty prefix
-- here does not assert that the entire root is written.
example {σ : StateSetting} (st : State σ) (t : RefTarget) (loc : HeaderLoc) :
    st.targetSteps { t with path := [], capture := .saved loc } [] = [([], false)] := by
  rfl

-- Equal bounds retain a complete interval path even with no elements.
example {σ : StateSetting} (st : State σ) (t : RefTarget) (mode : RangeMode) (at_ : String) :
    st.targetSteps { t with path := [], capture := .interval mode at_ at_ none } [] =
      [([.range at_ at_], true)] := by
  rfl

-- The same bare host effect needs distinct treatment for an interval
-- and a saved prefix, even when both physical argument lists are empty.
example {σ : StateSetting} (st : State σ) (t : RefTarget) (mode : RangeMode)
    (at_ : String) (loc : HeaderLoc) :
    HostCalls.RootWrite st { t with path := [], capture := .interval mode at_ at_ none } { path := [] } ∧
    ¬ HostCalls.RootWrite st { t with path := [], capture := .saved loc } { path := [] } := by
  constructor
  · exact ⟨[.range at_ at_], true, List.mem_cons_self, by intro steps _; rfl⟩
  rintro ⟨known, whole, mem, force⟩
  change (known, whole) ∈ [(([] : List RStep), false)] at mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  exact Bool.false_ne_true (force [] rfl)

-- Keep the element ordinal when the original capture has repeated places.
example {rows : List RowEntry} {e : RowEntry} {d : FormalReads} (b : RunBase) (q : Place)
    (entry : e ∈ rows) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (whole : e.path.steps = []) :
    ReferentVersions.BelowCut rows d (.range b [q, q] []) (q.below [2]) [1, 2] :=
  HostCalls.below_whole entry write param whole rfl

-- With no elements the very same cut obligation can hold for an empty row.
example (d : FormalReads) (h : Held) (root : String) (b : RunBase) (ks : List Place) :
    (∀ p ∈ heldPlaces (.range b [] ks), ∃ path, ReferentVersions.BelowCut [] d h p path) ∧
      ¬ ReferentVersions.Tracked [] (fun _ => False) root d := by
  simp [heldPlaces, ReferentVersions.Tracked]

-- An empty range has a base but no element for which to demand a
-- location. Recorded locations are allowed, and the root must still exist.
example {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
    {info : CallInfo σ} {x : String × RowRegion} {t : RefTarget} {p : Place}
    {b : RunBase} {ks : List Place} {ty : σ.Ty} {mode : Option RangeMode}
    (laws : StateLaws σ) (formed : info.formedIn st = true)
    (bare : ∀ w ∈ σ.rowWrites info.callee, w.2 = { path := [] })
    (mem : x ∈ callWrites σ info st.canon) (cover : CoversUnder σ st a v)
    (only : StateProof.CallWrites.chosenTargets st v x = [t])
    (target : targetAt σ st v a.store t (.range b [] ks) ty = true)
    (held : contentIn (evalAll σ v st) (st.rangeSource t.root x.1).ref = some (.range b [] ks))
    (type : (st.tyOf (st.rangeSource t.root x.1).ref).bind σ.referent = some ty)
    (typed : captureTyped σ ty mode a.store p (.range b [] ks) = true)
    (ordinary : st.formal? t.root = none) :
    rowPlaces σ st v a.store x.1 t x.2 = some [] := by
  apply HostCalls.resolve_whole laws formed bare mem cover only target held type typed
  intro actual here whole _
  exact Returns.whole_ordinary laws cover whole ordinary target held typed here
    (fun _ _ mem => nomatch mem)
    (fun _ => HostCalls.within_empty (Returns.written_ordinary formed mem only) target held rfl)

-- Even a short reply lists every selected element. If every element of
-- each affected formal is covered, no residual observation can remain.
example {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
    {ws : List (String × Place)}
    (all : ∀ r ver, (r, ver) ∈ st.roots → ∀ d, st.formal? r = some d →
      (∃ z, (r, z) ∈ ws) → ∀ p c ty,
      StateProof.Iterations.FormalParts st d (evalAll σ v st) a.entry a.store r ver p c ty →
      ∀ u ∈ heldPlaces c, (r, u) ∈ ws) :
    Returns.PartialObservations st v a b ws := by
  intro r ver mem d formal hit p c ty parts _ _ part _ z physical off
  obtain ⟨u, held, above⟩ := StateProof.FollowsProof.physical_held physical
  exact (off u (all r ver mem d formal hit p c ty parts u held) above).elim

-- The control's saved address and next point must both come from the
-- statement, even when the call waits.
example {prm : RowParams} {src : Source} {f : SourceFn} {act : ActId} {pos : SPos} {stmt : Tree}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    (land : CallLanding.RowLands prm src f act pos stmt (.host fn args waits dest writes next)) :
    ∃ l, CallLanding.Landed prm src f pos stmt l ∧ l.Dests act pos stmt [dest] ∧
      l.next.map (CallLanding.pointOf f.name) = some next := land

example {prm : RowParams} {src : Source} {caller : String} {scope : List (String × String)}
    {es : List Tree} {i : Nat} {second : Bool} {act : ActId} {next resume : SourcePt}
    {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    (land : ListCalled prm src caller scope es i second act next (.host fn args waits dest writes resume)) :
    dest = listSlot act i ∧ resume = next := by
  obtain ⟨_, _, _, result⟩ := land
  exact result

private def u8 : Ty := .int 8 false
private def pairOwn : List (String × Decl) := [("Pair", record [("low", u8), ("high", u8)])]
private def pairDecl : List String := ["struct Pair {", "  low: u8;", "  high: u8;", "}", ""]

/-- The host gives 7 and writes 50 through its reference. -/
private def settled : Env := ends 0 57 [codeV 7] [.owned (codeV 50)]

def field : Prog where
  what := "a waiting update of a field"
  text := FirstCaseCorners.textOf (pairDecl ++ mainOf ["  let pair = Pair(low: 3_u8, high: 4_u8);",
    "  set pair.high = std::probe::settle(old: pair.high, into: &pair.low);",
    "  let s = pair.low +wrap pair.high;", exits "s"] " waits")
  env := settled
  own := pairOwn
  tys := [("pair", .owned (ownTy "Pair")), ("s", .owned u8)]

def element : Prog where
  what := "a waiting update of an element"
  text := FirstCaseCorners.textOf (mainOf ["  let v = slots_new::<u8, 2>();", "  place_back(window: &v, value: 3_u8);",
    "  place_back(window: &v, value: 4_u8);",
    "  set v[0_u64] = std::probe::settle(old: v[0_u64], into: &v[1_u64]);",
    "  let s = v[0_u64] +wrap v[1_u64];", exits "s"] " waits")
  picks := [("slots_new", [u8], [.lit 2]), ("place_back", [slots2, u8], []), ("place_back", [slots2, u8], [])]
  env := settled
  tys := [("v", .owned slots2), ("s", .owned u8)]

def reference : Prog where
  what := "a waiting update through a reference"
  text := FirstCaseCorners.textOf (pairDecl ++ mainOf ["  let pair = Pair(low: 3_u8, high: 4_u8);", "  let r = &pair;",
    "  set r^.high = std::probe::settle(old: r^.high, into: &r^.low);",
    "  let s = pair.low +wrap pair.high;", exits "s"] " waits")
  env := settled
  own := pairOwn
  tys := [("pair", .owned (ownTy "Pair")), ("r", .ref (.one (ownTy "Pair"))), ("s", .owned u8)]

def immediate : Prog := (forms.find? (·.what == "in-place updates by host functions")).getD { what := "", text := "" }

/-- The updates by host functions of the run of a linked program, with the place
of the control changed by `saved`. -/
def updates (p : Prog) (saved : Place → Place := id) : List Update :=
  p.linked.toList.flatMap fun l =>
    let F := p.facts l (p.sym l)
    let history := ArrivalMoments.recordedWith (σ := p.setting) ValidityDigest.step
    let ks := p.carried_ l F.sym (p.run l)
    updatesIn F history ks
      (fun m g => match rowOf l m [] g with
        | some (.ok _ _ (.host _ _ _ q _ _)) => some q
        | _ => none)
      (fun act later => do
        let made := (← ks[ks.length - later.length - 1]?).prev
        let g ← StatementInstances.atPoint made
        guard (g.act == act)
        let some (.ok store events (.host _ _ waits dest _ _)) := rowOf l made [] g | none
        let size := (made.afterRow [] store events).trace.size
        let call ← (SuppliedCallEnds.endsOf p l).find? fun c => c.kind.startsWith "host" && c.after.trace.size == size
        let [atEnd] := call.ends | none
        -- These single-strand runs have no intervening steps by other strands.
        -- Production ends before the resume marker and the destination write.
        let k := (made.counts g.origin).hostCalls
        let resume : List Event := if waits then [⟨[], .hostResume k, g.origin, false⟩] else []
        let write : Event := ⟨[], .access { kind := .write, place := dest }, g.origin, false⟩
        guard (call.moment.trace == (atEnd.trace ++ resume.toArray).push write)
        let .owned v := p.env.inputs.hostOutcome g.origin k | none
        return ([v], atEnd)) saved

private def held (pos : SPos) : Update := { pos, place := true, valid := true, typed := true, regions := true }

/-- The place beside the target: the first field, or the element the host writes. -/
private def low (q : Place) : Place := { q with path := [0] }

#eval report "updates by a host function that waits" [field, element, reference]
#eval StartedArguments.expect "updates by host functions that do not wait" (updates immediate) [held [2], held [3]]
#eval StartedArguments.expect "a waiting update of a field" (updates field) [held [1]]
#eval StartedArguments.expect "a waiting update of an element" (updates element) [held [3]]
#eval StartedArguments.expect "a waiting update through a reference" (updates reference) [held [2]]

-- The control carries another place, for the element the one the host writes:
-- only the place is refused.
#eval StartedArguments.expect "a result written beside the target"
  ([updates immediate low, updates field low, updates element Appending.nextSlot, updates reference low].map fun us =>
    us.map fun u => (u.place, u.valid, u.typed))
  [[(false, true, true), (false, true, true)], [(false, true, true)], [(false, true, true)], [(false, true, true)]]

/-! ## A host fills a range before it delivers its result -/

private def filling (values : List Held) : Prog :=
  { element with
    what := "a waiting write through a range"
    text := FirstCaseCorners.textOf (mainOf ["  let v = slots_new::<u8, 2>();",
      "  place_back(window: &v, value: 3_u8);", "  place_back(window: &v, value: 4_u8);",
      "  let s = std::probe::fill(dest: &v[0_u64..2_u64]);", exits "s"] " waits")
    env := ends 0 7 [codeV 7] values }

private def byte (n : Int) : Held := .owned (codeV n)

/-- Check the selected order, the contents before and after delivery, and
the result binding separately. A short answer leaves the second byte alone. -/
private def rangeResult (values : List Held) (claimed : Option (List Held) := none) :
    Option (Bool × List (Option Int) × List (Option Int) × Option Int) := do
  let p := filling values
  let l ← p.linked
  let call ← (SuppliedCallEnds.endsOf p l none claimed).find? (·.kind == "host, waiting")
  let [atEnd] := call.ends | none
  let base := Place.binding ([], 0) (binderName "v" [0])
  let cells := [base.below (Layout.slotPath 0), base.below (Layout.slotPath 1)]
  let params : List (RootEntry p.setting.toRelSetting) :=
    [⟨"dest", base.root, .range base.run cells [], MT.ref (.run false u8)⟩]
  let targets ← hostTargets? p.setting params ["dest"]
  let read := fun (store : Store) (q : Place) => match store.get? q with
    | some (.owned (.int 8 false n)) => some n
    | _ => none
  let dest := Place.binding ([], 0) (binderName "s" [3])
  -- The parameter writes have finished, but the new binding is not filled yet.
  guard (atEnd.store.get? dest).isNone
  return (targets.map Prod.fst == cells && hostWritesFit p.setting targets values,
    cells.map (read atEnd.store), cells.map (read call.moment.store),
    read call.moment.store dest)

#eval StartedArguments.expect "a full range write" (rangeResult [byte 10, byte 11])
  (some (true, [some 10, some 11], [some 10, some 11], some 7))
#eval StartedArguments.expect "a short range write" (rangeResult [byte 10])
  (some (true, [some 10, some 4], [some 10, some 4], some 7))
#eval StartedArguments.expect "an empty answer preserves the entire range" (rangeResult [])
  (some (true, [some 3, some 4], [some 3, some 4], some 7))
-- Keep the execution fixed and change only the claimed production event.
#eval StartedArguments.expect "the bytes in reverse order do not describe the call"
  (rangeResult [byte 10, byte 11] (some [byte 11, byte 10])) none
#eval StartedArguments.expect "the second element has the wrong type" (rangeResult [byte 10, .owned .unit])
  (some (false, [some 10, none], [some 10, none], some 7))

/-! ## Postconditions of the host signatures in appendix B

Eleven functions bound the next position on Ok. The same two bounds
apply to the named result of directory_next without a route. The two
other clauses bound the signed offset returned by local_offset_seconds.
The range requirements of the byte transfers can read a reference. Only
the postconditions have to survive a change of store. -/

private def bounds (route : Option Route) : List Ensures :=
  [⟨route, .rel (.cmp .le (.name "start") (.name "next"))⟩,
   ⟨route, .rel (.cmp .le (.name "next") (.name "end"))⟩]

private def nextRoute : Route :=
  { result := none, variant := "Ok", binds := [{ field := "value", bound := "next" }] }

private def offsetRoute : Route :=
  { result := none, variant := "Some", binds := [{ field := "value", bound := "offset" }] }

private def offsetBounds : List Ensures :=
  [⟨some offsetRoute, .rel (.cmp .lt (.lit 64 true (-86400)) (.name "offset"))⟩,
   ⟨some offsetRoute, .rel (.cmp .lt (.name "offset") (.lit 64 true 86400))⟩]

private def stablePosts (es : List Ensures) : Bool :=
  es.all fun e => (e.atResult "result").1.stable

#guard stablePosts (bounds (some nextRoute))
#guard stablePosts (bounds none)
#guard stablePosts offsetBounds

-- A synthetic clause with a dereference above a projection passes the
-- selection check, but fails hostStable after the variant substitution.
private def changed : Ensures :=
  ⟨some offsetRoute, .rel (.bare (.deref (.field (.name "offset") "ref")))⟩

#guard (changed.atResult "result").1.readUses.all (·.selection.isNone)
#guard !stablePosts [changed]

-- Use one setting with both kinds of call. The absence of a table
-- operation leaves the host write row intact.
#guard hostFns.all fun fn => ((placing 1).setting.rowOp fn.name).isNone
#guard ((placing 1).setting.rowOp "place_back#1") == some "place_back"
#guard !((placing 1).setting.rowWrites "std::time::now").isEmpty

end HostWriteBack
