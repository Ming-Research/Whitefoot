import Whitefoot.OwnProofs.CallSteps
import Whitefoot.OwnProofs.HostCalls

/-!
# The places a host call writes (#1876)

A host function has no body, so nothing binds what a host call passes in an
activation. What a call checks of its arguments and of the row of the function
it calls does not read those bindings, so it holds of a host call as it does of
an ordinary one (`HostCall`). From it come, for each place the host writes, the
entry that writes it, where the calling frame has the place from, and what the
references still valid after the call have at it (`HostCall.writes_from`), as
`RowContext.calledWrites` gives them of an ordinary callee's writes.
-/

namespace Kernel
namespace HostPlaces

open CallAccess (callActuals)
open HostCalls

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
    (typed : argsTyped c.tc c.body cb eargs lead.length = true) (kept : argsKeepMeasures sa eargs = true)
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
  refine ⟨⟨typed, kept, accepted, fun k lt t v ty held => ?_, ?_⟩, len⟩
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
structure HostCall (d : RowContext C P Ty) (dest : Place) (writes : List Place) where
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
  kind : (∃ eargs x, e = .call f eargs ws (some x) false ∧ dest = Place.binding d.f.act x) ∨
    ∃ p eargs v, e = .update p f eargs ws ∧
      resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest) ∧
      updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
        (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] v = true ∧
      variantsProved (fun q => q.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true ∧
      ∃ x t m, cb.params[0]? = some (x, t, m) ∧ fitsTy d.R.tc t v = true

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
theorem inside_clear {q : Place} {w : Held}
    (targets : ∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false)
    (base : ∀ p, w.base = some p → q.covers p = false) : w.selectsInside q = false := by
  cases w with
  | owned => rfl
  | range o es ks => exact base o rfl
  | ref x ks =>
    have no := targets x (by simp [Held.targets])
    cases cover : q.covers x with
    | false => simp [Held.selectsInside, cover]
    | true =>
      obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
      by_cases lt : q.path.length < x.path.length
      · rw [RowEditClass.proper_of_prefix root.symm lt pre] at no
        cases no
      · have back : x.covers q = true := ov_covers_iff.mpr ⟨root.symm, by
          rw [pre.eq_of_length (Nat.le_antisymm pre.length_le (Nat.le_of_not_lt lt))]
          exact List.prefix_refl _⟩
        simp [Held.selectsInside, covers_antisymm back cover]

/-- What the relation asks of a host call is what a call checks. -/
theorem host_call (d : RowContext C P Ty) {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {n : P} (ctl : d.ctl = .host name args waits dest writes n) :
    Nonempty (HostCall d dest writes) := by
  have matched : controlMatches d.context d.fn d.R.prog d.R.nodeOf (d.R.val d.m d.f) d.input d.node.evs
      d.store d.f.act d.ctl = true := by
    have acts := d.toRowRun.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    exact acts.2
  have passed := (stepLeaves_parts d.toRowRun.stepChecks.2).callArgsMatch
  rw [ctl] at matched passed
  obtain ⟨_, control⟩ := controlMatches_host matched
  obtain ⟨e, f, ws, cb, eargs, lead, vs, last, callee, body, _, _, all⟩ :=
    host_passes (c := d.context) matched passed
  obtain ⟨accept, _, _, types, _⟩ := d.reached.1
  have typed := typed_last_event types d.body d.atNode last
  have accepted := accepted_last_event accept d.toRowRun.nodeAtRow last
  have kept := d.argumentsKept last
  rcases all.kind with ⟨⟨ws', d', rfl⟩, rfl⟩ | ⟨p, ws', v, t, rfl, rfl, first, fit, hit, tags, x, u, own⟩
  · obtain rfl : ws' = ws := (Prod.mk.inj (Option.some.inj callee)).2
    simp only [evTyped, body, Bool.and_eq_true] at typed
    obtain ⟨check, len⟩ := checked (c := d.context) (st := d.m.store) (lead := []) typed.1.1 kept
      (call_actuals accepted) (fun _ _ _ h => by cases h) all.matched
    refine ⟨⟨_, f, ws', cb, _, last, rfl, body, by simp [Ev.calledRow, body, callActuals, callOffset], check, len,
      ⟨_, _, _, _, ctl⟩, all.written, all.holds, all.apart, all.typed, .inl ?_⟩⟩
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
    obtain ⟨check, len⟩ := checked (c := d.context) (st := d.m.store) (lead := [v]) args kept
      (update_actuals accepted) (fun k w s hw hs => by
        cases k with
        | zero =>
          obtain rfl : v = w := Option.some.inj hw
          obtain rfl : t = s := Option.some.inj (first.symm.trans hs)
          exact fit
        | succ k => simp at hw) all.matched
    refine ⟨⟨_, f, ws', cb, _, last, rfl, body, by simp [Ev.calledRow, body, callActuals, callOffset], check, len,
      ⟨_, _, _, _, ctl⟩, all.written, all.holds, all.apart, all.typed, .inr ⟨p, eargs, v, rfl, update_place hit, hit,
        tags, x, u, _, own, ?_⟩⟩⟩
    have same : t = u := by simpa [own] using first.symm
    rw [← same]
    exact fit

namespace HostCall
variable {d : RowContext C P Ty} {dest : Place} {writes : List Place} (h : HostCall d dest writes)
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
  exact ((StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.result).hosts _ _ _ _ _ _ ctl o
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
  obtain ⟨z, sel, whole⟩ := d.argumentTyped h.check h.last h.callee h.body row.actual param typed row.selection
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
  | true => exact RowEditAccess.primitive_clear address prim (d.qualifiedAfter z hz valid w root)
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
    rw [RowOwners.primitive_quiet (RowEdits.lawful d.toRowRun) prim fit] at work
    cases work
  | false => exact (((h.writes_from mem).2 t type prim).2 z hz valid w root).2.2 o ho

end HostCall

end HostPlaces
end Kernel
