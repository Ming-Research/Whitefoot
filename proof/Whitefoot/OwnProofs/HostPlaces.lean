module

public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.OpenStateShaped
public import Whitefoot.OwnProofs.RowDoneQualified
public import Whitefoot.OwnProofs.StackWrites
public import Whitefoot.OwnProofs.UpdateTarget
public import Whitefoot.OwnProofs.CallWaits

/-!
# The places a host call writes (#1876)

A host function has no body, so nothing binds what a host call passes in an
activation. What a call checks of its arguments and of the row of the function
it calls does not read those bindings, so it holds of a host call as it does of
an ordinary one (`HostCall`). From it come, for each place the host writes, the
entry that writes it, where the calling frame has the place from, and what the
references still valid after the call have at it (`HostCall.writes_from`), as
`RowDone.calledWrites` gives them of an ordinary callee's writes.

The last part gives what each of the three steps that write for a host call
leaves of the store: the call itself where it does not wait, the host's
production of the outcome, and the step that takes it (`Written`).
-/

@[expose] public section


namespace Kernel
namespace HostPlaces

open CallAccess (callActuals)
open HostCalls
open Strands (setL setStrand_strands)
open ControlSame (setStrand_store setCounts_store)

/-! ## What a host call checks -/

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {val : Valuation} {st store : Store} {act : ActId}
  {sa : AState Ty}

theorem argsMatch_length : ∀ (tys : List Ty) (as : List (Arg Ty)) (hs : List Held),
    argsMatch c val store act sa tys as hs = true → hs.length = as.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, ok => by simp [argsMatch] at ok
  | [], .own _ :: _, hs, ok => by cases hs <;> simp [argsMatch] at ok
  | [], .ref _ :: _, hs, ok => by cases hs <;> simp [argsMatch] at ok
  | _ :: _, [], hs, ok => by cases hs <;> simp [argsMatch] at ok
  | _ :: _, .own _ :: _, [], ok => by simp [argsMatch] at ok
  | _ :: _, .ref _ :: _, [], ok => by simp [argsMatch] at ok
  | _ :: tys, .own _ :: as, _ :: hs, ok => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    exact congrArg Nat.succ (argsMatch_length tys as hs ok.2)
  | _ :: tys, .ref _ :: as, _ :: hs, ok => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    exact congrArg Nat.succ (argsMatch_length tys as hs ok.2)

/-- The values a host call passes, `lead` before those of the written
arguments, meet what a call checks of its arguments. No activation binds them,
so they carry no name. -/
theorem checked {cb : Body Ty} {eargs : List (Arg Ty)} {lead : List Owned} {vs : List Held}
    (typed : argsTyped c.tc c.body cb eargs lead.length = true)
    (accepted : (eargs.foldl (checkActual c) (sa, [])).2 = [])
    (leading : ∀ (k : Nat) (v : Owned) (t : Ty), lead[k]? = some v → (cb.params.map (·.2.1))[k]? = some t →
      fitsTy c.tc t v = true)
    (matched : argsMatch c val store act sa ((cb.params.map (·.2.1)).drop lead.length) eargs vs = true) :
    CheckedCall c val st store act sa cb ((lead.map Held.owned ++ vs).map fun h => ("", h)) eargs lead.length ∧
      (lead.map Held.owned ++ vs).length = cb.params.length := by
  have len : (lead.map Held.owned ++ vs).length = cb.params.length := by
    have count := typed
    unfold argsTyped at count
    have count := beq_iff_eq.mp (Bool.and_eq_true_iff.mp count).1
    have same := argsMatch_length _ _ _ matched
    simp only [List.length_append, List.length_map]
    omega
  have values : ((((lead.map Held.owned ++ vs).map fun h => (("" : String), h)).take cb.params.length).map
      Prod.snd) = lead.map Held.owned ++ vs := by
    rw [List.take_of_length_le (by rw [List.length_map, len]; exact Nat.le_refl _), List.map_map]
    exact List.map_id _
  refine ⟨⟨typed, accepted, fun k lt t v ty held => ?_, ?_⟩, len⟩
  · rw [values, List.getElem?_append_left (by simpa using lt), List.getElem?_map] at held
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp held
    exact ⟨w, rfl, leading k w t hw ty⟩
  · rw [values, List.drop_left' (by simp)]
    exact matched

end

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A row that ends in a host call: the event it ends the node with, the host
function `cb`, the values `hs` it passes, what a call checks of them
(`CheckedCall`), and the places it names for the outcome and the values the
host gives [HOST-2, OP-12]. -/
structure HostCall (d : RowDone C P Ty) (dest : Place) (writes : List Place) where
  e : Ev Ty
  f : Nat
  ws : List (RPlace Ty)
  cb : Body Ty
  hs : List Held
  last : d.node.evs.getLast? = some e
  callee : e.callee = some (f, ws)
  body : d.R.prog[f]? = some cb
  called : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws)
  check : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
    (stateBeforeLast d.context d.input d.node.evs) cb (hs.map fun h => ("", h)) (callActuals e) (callOffset e)
  length : hs.length = cb.params.length
  control : ∃ name args waits n, d.ctl = .host name args waits dest writes n
  written : writes = (hostWriteTargets d.R.tc cb hs).map (·.1)
  holds : ∀ y ∈ hostWriteTargets d.R.tc cb hs, ∃ t v,
    y.2 = some t ∧ d.store.get? y.1 = some (.owned v) ∧ fitsTy d.R.tc t v = true
  apart : writes.Pairwise fun q r => q.overlaps r = false
  typed : hostWritesTyped d.R.tc cb d.store hs = true
  kind : (∃ eargs x, e = .call f eargs ws [x] false ∧ dest = Place.binding d.f.act x) ∨
    ∃ p eargs v, e = .update p f eargs ws ∧
      resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest) ∧
      updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
        (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] v = true ∧
      variantsProved (fun q => q.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true ∧
      ∃ x t m, cb.params[0]? = some (x, t, m) ∧ fitsTy d.R.tc t v = true
  passed : ∀ name args waits n, d.ctl = .host name args waits dest writes n →
    hostPassed d.context (d.R.val d.m d.f) d.store d.f.act e args = some hs

/-- An update's comparison names the place its target resolves to. -/
theorem update_place {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {st0 sa : AState Ty}
    {evs : List (Ev Ty)} {rows : List RowEvent} {p : RPlace Ty} {dest : Place} {v : Owned}
    (h : updateMatches c val store act st0 sa evs rows p [dest] v = true) :
    resolvePlace c.tc c.body val store act p = some (.one dest) := by
  unfold updateMatches at h
  split at h
  · rename_i q eq
    have same := (Bool.and_eq_true_iff.mp h).1
    simp only [beq_iff_eq, List.cons.injEq, and_true] at same
    rw [same]
    exact eq
  · cases h

/-- A reference with no target strictly inside a place, and no base at or below
it, selects nothing strictly inside it. -/
theorem inside_none {q : Place} {w : Held}
    (targets : ∀ p ∈ w.targets.getD [], q.covers p = true → ¬ q.path.length < p.path.length)
    (base : ∀ p, w.base = some p → q.covers p = false) : w.selectsInside q = false := by
  cases w with
  | owned => rfl
  | range o es ks => exact base o rfl
  | ref x ks =>
    cases cover : q.covers x with
    | false => simp [Held.selectsInside, cover]
    | true =>
      obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
      by_cases lt : q.path.length < x.path.length
      · exact (targets x (by simp [Held.targets]) cover lt).elim
      · have back : x.covers q = true := ov_covers_iff.mpr ⟨root.symm, by
          rw [pre.eq_of_length (Nat.le_antisymm pre.length_le (Nat.le_of_not_lt lt))]
          exact List.prefix_refl _⟩
        simp [Held.selectsInside, covers_antisymm back cover]

theorem inside_clear {q : Place} {w : Held}
    (targets : ∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false)
    (base : ∀ p, w.base = some p → q.covers p = false) : w.selectsInside q = false :=
  inside_none (fun p mem cover lt => by
    obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
    have no := targets p mem
    rw [RowEditClass.proper_of_prefix root.symm lt pre] at no
    cases no) base

/-- What the relation asks of a host call is what a call checks. -/
theorem host_call (d : RowDone C P Ty) {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P} (ctl : d.ctl = .host name args waits dest writes n) :
    Nonempty (HostCall d dest writes) := by
  have matched : controlMatches d.context d.fn d.R.prog d.R.nodeOf (d.R.val d.m d.f) d.input d.node.evs
      d.store d.f.act d.ctl = true := by
    have acts := d.toRowWhole.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    exact acts.2
  have passed := (stepLeaves_parts d.toRowWhole.stepChecks.2).callArgsMatch
  rw [ctl] at matched passed
  obtain ⟨_, control⟩ := controlMatches_host matched
  obtain ⟨e, f, ws, cb, eargs, lead, vs, last, callee, body, _, gives, all⟩ :=
    host_passes (c := d.context) matched passed
  obtain ⟨accept, _, _, types, _⟩ := d.reached.1
  have typed := typed_last_event types d.body d.atNode last
  have accepted := accepted_last_event accept d.toRowWhole.nodeAtNode last
  rcases all.kind with ⟨⟨ws', d', rfl⟩, rfl⟩ | ⟨p, ws', v, t, rfl, rfl, first, fit, hit, tags, x, u, own⟩
  · obtain rfl : ws' = ws := (Prod.mk.inj (Option.some.inj callee)).2
    simp only [evTyped, body, Bool.and_eq_true] at typed
    obtain ⟨check, len⟩ := checked (c := d.context) (st := d.m.store) (lead := []) typed.1.1
      (call_actuals accepted) (fun _ _ _ h => by cases h) all.matched
    refine ⟨⟨_, f, ws', cb, _, last, rfl, body, by simp [Ev.calledRow, body, callActuals, callOffset], check, len,
      ⟨_, _, _, _, ctl⟩, all.written, all.holds, all.apart, all.typed, .inl ?_, fun _ _ _ _ same => by
        rw [ctl] at same
        cases same
        exact gives⟩⟩
    rcases control with ⟨f', eargs', ws, y, last', _, place⟩ | ⟨_, _, _, _, last', _⟩
    · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := Ev.call.inj (Option.some.inj (last.symm.trans last'))
      exact ⟨_, y, rfl, place⟩
    · cases last.symm.trans last'
  · obtain rfl : ws' = ws := (Prod.mk.inj (Option.some.inj callee)).2
    have args : argsTyped d.R.tc d.b cb eargs 1 = true := by
      cases hp : d.b.placeTy d.R.tc p with
      | none => simp [evTyped, body, hp] at typed
      | some t =>
        simp only [evTyped, body, hp, Bool.and_eq_true] at typed
        exact typed.2
    obtain ⟨check, len⟩ := checked (c := d.context) (st := d.m.store) (lead := [v]) args
      (update_actuals accepted) (fun k w s hw hs => by
        cases k with
        | zero =>
          obtain rfl : v = w := Option.some.inj hw
          obtain rfl : t = s := Option.some.inj (first.symm.trans hs)
          exact fit
        | succ k => simp at hw) all.matched
    refine ⟨⟨_, f, ws', cb, _, last, rfl, body, by simp [Ev.calledRow, body, callActuals, callOffset], check, len,
      ⟨_, _, _, _, ctl⟩, all.written, all.holds, all.apart, all.typed, .inr ⟨p, eargs, v, rfl, update_place hit, hit,
        tags, x, u, _, own, ?_⟩, fun _ _ _ _ same => by
        rw [ctl] at same
        cases same
        exact gives⟩⟩
    have same : t = u := by simpa [own] using first.symm
    rw [← same]
    exact fit

/-- A call binds the name it gives its result, and leaves it live. -/
theorem call_live {c : Ctx Ty} {a : AState Ty} {fa : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    {name : String} : name ∈ (evStep c a (.call fa args ws [name] false)).1.live := by
  obtain ⟨u, eq⟩ : ∃ u, (evStep c a (.call fa args ws [name] false)).1 =
      (writeEffect c u (wholeOf name)).bind name := by
    show ∃ u, (callStep c a args ws [name]).1 = (writeEffect c u (wholeOf name)).bind name
    unfold callStep
    generalize args.foldl _ (a, ([] : List OwnRejection)) = z
    cases z
    exact ⟨_, rfl⟩
  rw [eq]
  simp only [AState.bind]
  split
  · rename_i yes
    simpa using yes
  · simp

namespace HostCall
variable {d : RowDone C P Ty} {dest : Place} {writes : List Place} (h : HostCall d dest writes)
include h

/-- The entry of the host function's row that writes a place, the argument it
goes through, and the type of the value it takes. -/
theorem entry {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    ∃ r i p v t, r ∈ h.cb.row ∧ r.cat = .writes ∧
      RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
        (stateBeforeLast d.context d.input d.node.evs) h.cb (callActuals h.e) (callOffset h.e) r i p v ∧
      y.1 ∈ heldRowPlaces r.path (some v) ∧
      h.cb.params[i + callOffset h.e]? = some (r.path.param, t, BindMode.ref) ∧
      h.hs[i + callOffset h.e]? = some v ∧ (v.base.isNone || (d.R.tc.rangeElem? t).isSome) = true ∧
      h.cb.params.findIdx? (·.1 == r.path.param) = some (i + callOffset h.e) ∧
      y.2 = (match v with
        | .range .. => (h.cb.placeTy d.R.tc r.path.place).bind d.R.tc.rangeElem?
        | _ => h.cb.placeTy d.R.tc r.path.place) := by
  obtain ⟨r, inRow, cat, k, v, index, held, place, type⟩ := write_target mem
  obtain ⟨_, formed, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  have inProg := List.mem_of_getElem? h.body
  obtain ⟨t, param⟩ := rowParameter rows inProg inRow
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp param
  obtain ⟨lt, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp index
  have distinct : (h.cb.params.map (·.1)).Nodup := (List.nodup_append.mp (boundNames_nodup names inProg)).1
  have same : k = j := by
    refine (List.Nodup.getElem?_inj (by simpa using lt) distinct).mp ?_
    rw [List.getElem?_map, List.getElem?_map, atJ, List.getElem?_eq_getElem lt]
    simpa using hit
  subst same
  have value : ((((h.hs.map fun h => (("" : String), h)).take h.cb.params.length).map Prod.snd))[k]? = some v := by
    rw [List.take_of_length_le (by rw [List.length_map, h.length]; exact Nat.le_refl _), List.map_map]
    exact (congrArg (·[k]?) (List.map_id h.hs)).trans held
  obtain ⟨i, p, rfl, actual, typed, selection, range⟩ := h.check.atIndex atJ value fun _ => by
    obtain ⟨x, target, _⟩ := heldRowPlaces_target place
    cases ts : v.targets with
    | none => simp [ts] at target
    | some => rfl
  exact ⟨r, i, p, v, t, inRow, cat, ⟨⟨t, atJ, typed⟩, actual, selection⟩, place, atJ, held, range, index, type⟩

/-- The state the row leaves is that of the event the host call ends. -/
theorem output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) h.e).1 := by
  rw [d.output_after, Creation.last_event h.last, List.foldl_append]
  unfold stateBeforeLast
  rw [List.dropLast_concat]
  rfl

/-- A state that a place the host call names is in is that of the object the
statement open at the call holds, or one the frame names. -/
theorem opened {q : Place} (mem : q ∈ dest :: writes) (o : ObjId) (root : q.root = .state o) :
    StateHeld.Opened d.R d.f ∨ StateHeld.Names d.m.trace d.f o := by
  obtain ⟨_, _, _, _, ctl⟩ := h.control
  obtain ⟨_, stack⟩ := d.running.2.2.2.2.2
  exact ((StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.ran).hosts _ _ _ _ _ _ ctl o
    ⟨q, mem, root⟩).imp_left And.right

theorem mem_writes {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) : y.1 ∈ writes := by
  rw [h.written]
  exact List.mem_map_of_mem mem

/-- A place the host writes has the type of the value it takes, and holds one
of that type before [HOST-2]. -/
theorem address {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    ∃ t w, y.2 = some t ∧ d.store.get? y.1 = some (.owned w) ∧ fitsTy d.R.tc t w = true ∧
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) y.1 = some t := by
  obtain ⟨t, w, type, value, fit⟩ := h.holds y mem
  refine ⟨t, w, type, value, fit, ?_⟩
  obtain ⟨r, i, p, v, T, inRow, cat, row, place, param, held, range, index, type'⟩ := h.entry mem
  obtain ⟨T', param', typed⟩ := row.param
  obtain rfl : T = T' := by simpa [param] using param'
  obtain ⟨_, _, _, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast h.last
  obtain ⟨z, sel, placed⟩ := h.check.argumentPlaced (d := d) h.last h.callee h.body cut good shared facts
    row.actual param typed row.selection
  -- the row writes through this parameter, so its argument selects no descriptor word
  have written : h.cb.writesParam r.path.param = true := List.any_eq_true.mpr ⟨r, inRow, by simp [cat]⟩
  have whole : RowEdit.selectionTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) T z = true := by
    obtain ⟨some_, slots⟩ := placed
    obtain ⟨from', _⟩ := d.calledWrites h.last h.callee h.body h.called h.check h.output inRow cat row place
      (h.opened (List.mem_cons_of_mem _ (h.mem_writes mem)))
    have nf : z.storage.root.isFrozen = false := by
      rw [← heldRowPlaces_root sel slots place]
      rcases from' with ⟨e, he, cat, w, hw, cover⟩ | ⟨x, root⟩ | ⟨o, root, _⟩
      · rw [KeySetCalls.entries_same d] at hw
        rw [ov_frozen_covers cover]
        exact d.toRowContext.entry_unfrozen he cat hw
      · rw [root]
        rfl
      · rw [root]
        rfl
    simpa [argPlaced, argSelection, written, nf] using some_
  have distinct := boundNames_nodup d.reached.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? h.body)
  have decl := StructuralRow.param_decl distinct (List.mem_of_getElem? param)
  have checked := List.all_eq_true.mp h.typed r inRow
  simp only [cat, show (RowCat.writes != .writes) = false from rfl, Bool.false_or, index, Option.bind_some,
    held] at checked
  rw [type'] at type
  cases v with
  | owned => cases sel
  | ref x ks =>
    obtain rfl : z = .one x := (Option.some.inj sel).symm
    have base : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) x = some T := by
      simpa [RowEdit.selectionTyped] using whole
    simp only [decl, Option.any_some, beq_iff_eq] at checked
    rw [heldRowPlaces_ref, List.mem_singleton] at place
    rw [place]
    exact RowHeldFit.addressTy_below base (checked.trans type)
  | range b es ks =>
    obtain rfl : z = .elems b es := (Option.some.inj sel).symm
    obtain ⟨_, e, _, _, elem, _, addresses⟩ := RowEdit.range_types whole
    rw [heldRowPlaces_range] at place
    split at place
    · rename_i none
      have steps : r.path.steps = [] := List.isEmpty_iff.mp none
      have param : h.cb.placeTy d.R.tc r.path.place = some T := by
        simp [Body.placeTy, RowPath.place, decl, steps, stepsTy]
      simp only [param, Option.bind_some, elem] at type
      rw [← Option.some.inj type]
      exact addresses _ place
    · cases place

/-- Each place the host writes comes from one the frame's own row writes, or
from the frame, in a binding that is live before the call and after it. One
whose type has parts comes from an entry of the frame's row whose type has, and
no reference still valid after the call selects a place strictly inside it or
depends on a key set at or below it. -/
theorem writes_from {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    (d.toRowRun.WrittenFrom d.b.row (StateHeld.Opened d.R d.f) y.1 ∧ ∀ x, y.1.root = .binding d.f.act x →
      x ∈ (stateBeforeLast d.context d.input d.node.evs).live ∧ x ∈ d.output.live) ∧
    ∀ t, y.2 = some t → d.R.tc.primitive t = false →
      d.toRowRun.WrittenFrom (d.b.structuralRow d.R.tc).row (StateHeld.Opened d.R d.f) y.1 ∧
        ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
          (∀ p ∈ w.targets.getD [], machineRel.properPrefix y.1 p = false) ∧
          (∀ p, w.base = some p → y.1.covers p = false) ∧ ∀ p ∈ w.selectors, y.1.covers p = false := by
  obtain ⟨r, i, p, v, T, inRow, cat, row, place, param, held, range, index, type'⟩ := h.entry mem
  obtain ⟨from', structural⟩ := d.calledWrites h.last h.callee h.body h.called h.check h.output inRow cat row place
    (h.opened (List.mem_cons_of_mem _ (h.mem_writes mem)))
  refine ⟨from', fun t type parts => structural (row.structural ?_ place ?_)⟩
  · exact boundNames_nodup d.reached.1.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? h.body)
  have checked := List.all_eq_true.mp h.typed r inRow
  simp only [cat, show (RowCat.writes != .writes) = false from rfl, Bool.false_or, index, Option.bind_some,
    held] at checked
  rw [type'] at type
  cases v with
  | range b es ks =>
    rw [heldRowPlaces_range] at place
    split at place
    · rename_i none
      simpa [none, show d.context.tc = d.R.tc from rfl] using checked
    · cases place
  | _ =>
    change ((h.cb.placeTy d.R.tc r.path.place)) = some t at type
    change (!((h.cb.placeTy d.R.tc r.path.place).map d.R.tc.primitive).getD false) = true
    simp [type, parts]

/-- No reference still valid after the call selects a place strictly inside one
the host writes. -/
theorem written_clear {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      w.selectsInside y.1 = false := by
  intro z hz valid w root
  obtain ⟨t, _, type, _, _, address⟩ := h.address mem
  cases prim : d.R.tc.primitive t with
  | true =>
    exact (d.qualifiedAfter z hz valid w root).elim
      (fun inside => WaitingKept.frozen_clear inside (RowEdit.ClosedTypes.outside (fun _ => rfl) address))
      (RowEditAccess.primitive_clear address prim)
  | false =>
    obtain ⟨targets, base, _⟩ := ((h.writes_from mem).2 t type prim).2 z hz valid w root
    exact inside_clear targets base

/-- A place the host writes covers no live key set a reference still valid
after the call depends on. -/
theorem written_keys {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      ∀ o ∈ w.selectors, selectorBacked (d.store.get? o) = true → y.1.covers o = false := by
  intro z hz valid w root o ho live
  obtain ⟨t, v, type, value, fit, _⟩ := h.address mem
  cases prim : d.R.tc.primitive t with
  | true =>
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨u, holds, work⟩ := UpdateReturn.selector_work live cover
    obtain rfl := Option.some.inj (value.symm.trans holds)
    have work : v.releaseWork = true := work
    rw [RowOwners.primitive_quiet (RowEdits.lawful d.toRowWhole) prim fit] at work
    cases work
  | false => exact (((h.writes_from mem).2 t type prim).2 z hz valid w root).2.2 o ho

/-- Each place the call names, the outcome's and the ones the host writes, is
under one an entry of the frame's row writes, in a binding of the frame that is
live after the call, or in the state of the statement the frame has open. -/
theorem source {q : Place} (mem : q ∈ dest :: writes) :
    UpdateReturn.Source d.b d.f.act d.output.live (StateHeld.Opened d.R d.f) d.m.store q := by
  rcases List.mem_cons.mp mem with same | written
  · rcases h.kind with ⟨eargs, x, ev, place⟩ | ⟨p, eargs, v, ev, _⟩
    · refine .inr (.inl ⟨x, congrArg Place.root (same.trans place), fun _ => ?_⟩)
      rw [h.output, ev]
      exact call_live
    · have last := h.last
      rw [ev] at last
      rw [h.output, ev]
      refine UpdateReturn.target_source d.toRowWhole last ?_
        (fun x w ts saved _ => (KeySetCalls.entries_same d x).symm.trans saved) (h.opened mem)
      obtain ⟨_, _, _, _, ctl⟩ := h.control
      rw [ctl, same]
      exact List.mem_singleton_self _
  · rw [h.written] at written
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp written
    obtain ⟨from', live⟩ := (h.writes_from hy).1
    rcases from' with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root⟩ | ⟨o, root, opened, _⟩
    · rw [KeySetCalls.entries_same d] at hz
      exact .inl ⟨e, he, cat, z, hz, cover⟩
    · exact .inr (.inl ⟨x, root, fun _ => (live x root).2⟩)
    · exact .inr (.inr ⟨o, root, opened⟩)

end HostCall

/-! ## The frames below the one that calls -/

section Below

variable (d : RowDone C P Ty) {callers : List (Frame P)} {live : List String} {q z : Place}

/-- A place the running frame may write is under one its row writes, or in a
root no frame below it names. -/
theorem source_apart (stack : d.st.frames = d.f :: callers)
    (src : UpdateReturn.Source d.b d.f.act live (StateHeld.Opened d.R d.f) d.m.store q) :
    WaitingWrites.Apart d.R d.m id d.f callers q := by
  have order := WaitingWrites.order_of d.reached d.running.2.1 d.running.2.2.1
  rw [stack] at order
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root, opened⟩
  · exact .inl (WaitingWrites.entry_writes (d := d) (view := id) ⟨e, he, writes, z, hz, cover⟩)
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨y, hy, _, le⟩ := foot
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le ((List.pairwise_cons.mp order.acts).1 y hy).2)
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨y, hy, below⟩ := foot
    exact (List.pairwise_cons.mp order.opened).1 y hy opened below

/-- A place the running frame may write overlaps no place in a root outside
the frame that every write of its row is apart from, if a frame below has the
state such a place is in open. -/
theorem source_off (stack : d.st.frames = d.f :: callers)
    (src : UpdateReturn.Source d.b d.f.act live (StateHeld.Opened d.R d.f) d.m.store q)
    (away : (WaitingKept.limits d).apart z) (plain : ∀ c, z.root ≠ .constant c)
    (own : ∀ y, z.root ≠ .binding d.f.act y)
    (low : ∀ o, z.root = .state o → ∃ x ∈ callers, StateHeld.Opened d.R x) : q.overlaps z = false := by
  by_cases same : q.root = z.root
  case neg => exact ov_overlaps_of_root same
  rcases src with entry | ⟨y, root, _⟩ | ⟨o, root, opened⟩
  · exact away.2 q entry fun c h => plain c (same.symm.trans h)
  · exact (own y (same.symm.trans root)).elim
  · obtain ⟨x, hx, other⟩ := low o (same.symm.trans root)
    have order := (WaitingWrites.order_of d.reached d.running.2.1 d.running.2.2.1).opened
    rw [stack] at order
    exact ((List.pairwise_cons.mp order).1 x hx opened other).elim

end Below

/-- What holds of each row that ends in a host call holds of the row of a
running frame that ends in one. -/
theorem with_control {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    {Q : SeqRun C P Ty → Machine P → Frame P → Strand P → Store → Prop}
    (use : ∀ d : RowDone C P Ty, d.st.frames = d.f :: callers → d.ctl = .host name args waits dest writes n →
      Q d.R d.m d.f d.st d.store)
    (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) :
    Q R m f st store := by
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := OpenStates.running_agrees run running stack
  obtain ⟨node, _, o, atNode, _, out⟩ :=
    ExitOthers.row_node reach running res point body
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store, events := evs
      ctl := .host name args waits dest writes n, reached := reach, running, point, body, atNode, state
      out, result := res, agrees, shared := SeqRun.shares_of_running run.share running point body state
      history := run }
  exact use d stack rfl

/-- `with_control`, with what the relation says of the call (`HostCall`). -/
theorem with_call {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {n : P}
    {Q : SeqRun C P Ty → Machine P → Frame P → Strand P → Store → Prop}
    (use : ∀ d : RowDone C P Ty, d.st.frames = d.f :: callers → HostCall d dest writes →
      Q d.R d.m d.f d.st d.store)
    (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) :
    Q R m f st store :=
  with_control (fun d stack ctl => (host_call d ctl).elim fun h => use d stack h) reach run running stack res

/-! ## The store after a step that writes for a host call -/

/-- Store `t` is `s` after writes at places of `ps`, none of them at a
constant. -/
inductive Written (ps : List Place) : Store → Store → Prop
  | refl (s : Store) : Written ps s s
  | put {s t u : Store} {q : Place} {v : Held} : q ∈ ps → (∀ c, q.root ≠ .constant c) →
      s.put q (some v) = some t → Written ps t u → Written ps s u

namespace Written
variable {ps : List Place} {s t u : Store} {q : Place}

theorem trans (first : Written ps s t) (second : Written ps t u) : Written ps s u := by
  induction first with
  | refl => exact second
  | put mem plain wrote _ ih => exact .put mem plain wrote (ih second)

/-- What a place apart from each written one holds stays. -/
theorem value (h : Written ps s t) (away : ∀ p ∈ ps, p.overlaps q = false) : t.get? q = s.get? q := by
  induction h with
  | refl => rfl
  | put mem _ wrote _ ih => exact ih.trans (StateProof.get?_put_apart wrote (away _ mem))

/-- A root of no written place stays. -/
theorem same {r : Root} (h : Written ps s t) (away : ∀ p ∈ ps, (∀ c, p.root ≠ .constant c) → p.root ≠ r) :
    RootKept.Same r s t := by
  induction h with
  | refl => exact .refl _ _
  | put mem plain wrote _ ih => exact (StoreSame.put_spare wrote (.other (away _ mem plain))).trans ih

/-- What the head of a value says of a place that no written place covers
stays. -/
theorem heads (h : Written ps s t) (away : ∀ p ∈ ps, (∀ c, p.root ≠ .constant c) → p.covers q = false)
    {Q : Option Held → Prop} (same : ∀ {a b}, RowKept.SameHead a b → Q a → Q b) (old : Q (s.get? q)) :
    Q (t.get? q) := by
  induction h with
  | refl => exact old
  | put mem plain wrote _ ih =>
    refine ih ?_
    have edit : RowKept.Edit _ _ _ := .inr ⟨_, wrote⟩
    exact same (edit.head (by rw [away _ mem plain]; exact Bool.false_ne_true)) old

omit [Code C P] [DecidableEq Ty] in
/-- A sibling write can change the owner without changing the address
type of a handle under it. Only proper ancestors must be protected. -/
theorem address {tc : TypeCells Ty} {rt rt' : Root → Option Ty} (h : Written ps s t)
    (safe : ∀ p ∈ ps, (∀ c, p.root ≠ .constant c) → RowKept.Protected p q)
    (decl : rt' q.root = rt q.root) :
    RowEdit.addressTy tc t rt' q = RowEdit.addressTy tc s rt q := by
  have fixed : RowEdit.addressTy tc t rt q = RowEdit.addressTy tc s rt q := by
    induction h with
    | refl => rfl
    | put mem plain wrote _ ih =>
      have edit : RowKept.Edit _ _ _ := .inr ⟨_, wrote⟩
      exact ih.trans (edit.address (safe _ mem plain) rfl)
  exact (RowOperands.addressTy_congr (q := q) (s := t) (u := t) rfl decl).trans fixed

/-- The writes begin and end no activation. -/
theorem acts (h : Written ps s t) : t.acts = s.acts := by
  induction h with
  | refl => rfl
  | put _ _ wrote _ ih => exact ih.trans (FrameStep.put_acts wrote)

end Written

section Steps

variable {m m₂ : Machine P} {s : StrandId} {st : Strand P} {ps : List Place}

omit [Code C P] [DecidableEq Ty] in
/-- A write the machine makes is at no constant. -/
theorem write_root {n n' : Machine P} {holding : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite n s holding p v = .ok n') : ∀ c, p.root ≠ .constant c := by
  intro c root
  simp only [lifecycleWrite] at h
  split at h
  · rename_i t defined put
    simp [Access.defined, Access.admitted, root] at defined
  · cases h

omit [Code C P] [DecidableEq Ty] in
theorem one_written {n n' : Machine P} {holding : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite n s holding p v = .ok n') (mem : p ∈ ps) : Written ps n.store n'.store :=
  .put mem (write_root h) (StoreSame.lifecycleWrite_put h) (.refl _)

omit [Code C P] [DecidableEq Ty] in
/-- The place the machine writes holds a value then. -/
theorem holds_written {n n' : Machine P} {holding : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite n s holding p v = .ok n') : n'.store.holds p = true := by
  unfold Store.holds
  rw [StateProof.get?_put_self (StoreSame.lifecycleWrite_put h)]
  rfl

omit [Code C P] [DecidableEq Ty] in
theorem pairs_written {holding : List ObjId} : ∀ (pairs : List (Place × Held)) {n n' : Machine P},
    writePairs n s holding pairs = .ok n' → (∀ pv ∈ pairs, pv.1 ∈ ps) → Written ps n.store n'.store
  | [], _, _, h, _ => by
    simp only [writePairs] at h
    cases h
    exact .refl _
  | (p, v) :: rest, n, n', h, mem => by
    cases h1 : lifecycleWrite n s holding p v with
    | error err => simp [writePairs, h1] at h
    | ok n1 =>
      simp only [writePairs, h1] at h
      exact (one_written h1 (mem (p, v) List.mem_cons_self)).trans
        (pairs_written rest h fun pv hpv => mem pv (List.mem_cons_of_mem _ hpv))

omit [Code C P] [DecidableEq Ty] in
/-- The places a host call has the host write are the ones it names. -/
theorem given_mem {dest : Place} {writes : List Place} {vs : List Held} (hred : st.redirect = []) :
    ∀ pv ∈ (writes.map st.reached).zip vs, pv.1 ∈ dest :: writes := by
  intro pv hpv
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip hpv).1
  rw [← eq, Strand.reached_nil hred]
  exact List.mem_cons_of_mem _ hq

omit [Code C P] [DecidableEq Ty] in
/-- A host call writes at the places it names, in its own step where it does
not wait. -/
theorem call_written {env : Env} {f : Frame P} {callers : List (Frame P)} {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {n : P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers (.host name args waits dest writes n) accs eff = .next m₂ e)
    (hred : st.redirect = []) : Written (dest :: writes) m.store m₂.store := by
  simp only [applyControl] at h
  cases waits with
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · cases h
    · cases h
      have same : ∀ {t : Store}, t = m.store → Written (dest :: writes) m.store t := fun eq => by
        rw [eq]
        exact .refl _
      exact same (by simp only [setStrand_store, Machine.emit_store, setCounts_store])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i m3 h1
      split at h
      · rename_i m4 h2
        cases h
        have first := pairs_written (ps := dest :: writes) _ h1 (given_mem hred)
        simp only [Machine.emit_store, setCounts_store] at first
        rw [setStrand_store]
        exact first.trans (one_written h2 (by
          rw [Strand.reached_nil hred]
          exact List.mem_cons_self))
      · cases h

omit [Code C P] [DecidableEq Ty] in
/-- The place a host call names for its outcome holds a value after its step,
where it does not wait. -/
theorem call_holds {env : Env} {f : Frame P} {callers : List (Frame P)} {name : String} {args : List Owned}
    {dest : Place} {writes : List Place} {n : P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers (.host name args false dest writes n) accs eff = .next m₂ e)
    (hred : st.redirect = []) : m₂.store.holds dest = true := by
  simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · rename_i m4 h2
      cases h
      rw [setStrand_store]
      have now := holds_written h2
      rw [Strand.reached_nil hred] at now
      exact now
    · cases h

omit [DecidableEq Ty] in
/-- The place a host call names for its outcome holds a value once its strand
has taken it. -/
theorem resume_holds {c : C} {env : Env} {e : List Effect} {k : Nat} {dest : Place} {writes : List Place}
    {next : P} {produced : Option Held} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .host k dest writes next produced) (hred : st.redirect = [])
    (h : stepStrand c env m s = .next m₂ e) : m₂.store.holds dest = true := by
  obtain ⟨v, m₁, _, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm h
  have now := holds_written hw
  rw [Strand.reached_nil hred] at now
  exact now

omit [DecidableEq Ty] in
/-- A strand that takes the outcome of its host call writes at the place the
call names for it. -/
theorem resume_written {c : C} {env : Env} {e : List Effect} {k : Nat} {dest : Place} {writes : List Place}
    {next : P} {produced : Option Held} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) (hp : st.pending = [])
    (hm : st.mode = .host k dest writes next produced) (hred : st.redirect = [])
    (h : stepStrand c env m s = .next m₂ e) : Written (dest :: writes) m.store m₂.store := by
  obtain ⟨v, m₁, _, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm h
  have wrote := one_written (ps := dest :: writes) hw (by
    rw [Strand.reached_nil hred]
    exact List.mem_cons_self)
  rw [Machine.emit_store] at wrote
  exact wrote

omit [DecidableEq Ty] in
/-- Its top frame then stands where the call goes on. -/
theorem resume_strands {c : C} {env : Env} {e : List Effect} {k : Nat} {dest : Place} {writes : List Place}
    {next : P} {produced : Option Held} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .host k dest writes next produced) (hfr : st.frames = g :: rest)
    (h : stepStrand c env m s = .next m₂ e) :
    m₂.strands = setL m.strands
      { st with steps := st.steps + 1, mode := .run, frames := { g with point := next } :: rest } := by
  obtain ⟨v, m₁, _, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm h
  rw [setStrand_strands, lifecycleWrite_strands hw, Machine.emit_strands]
  have goes : ∀ x : Strand P, x.frames = g :: rest →
      Strand.goto x next = { x with frames := { g with point := next } :: rest } := by
    intro x frames
    unfold Strand.goto
    rw [frames]
  exact congrArg (setL m.strands) (goes _ hfr)

omit [DecidableEq Ty] in
/-- The host's production of an outcome writes at the places the call lets the
host write. -/
theorem production_written {c : C} {env : Env} {k : Nat} {dest : Place} {writes : List Place} {next : P}
    (step : stepAt c env m (.host s) = some m₂) (hs : m.strand? s = some st)
    (hm : st.mode = .host k dest writes next none) (hred : st.redirect = []) :
    Written (dest :: writes) m.store m₂.store := by
  obtain ⟨st', k', dest', writes', next', n, _, hs', _, hm', hn, rfl⟩ := Strands.stepAt_host step
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  rw [hm] at hm'
  cases hm'
  obtain ⟨w, hp, rfl⟩ := HostCalls.produce_step hn
  have wrote := pairs_written (ps := dest :: writes) _ hp (given_mem hred)
  rw [Machine.emit_store] at wrote
  exact wrote

end Steps

end HostPlaces
end Kernel
