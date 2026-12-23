import Whitefoot.OwnProofs.StepSharesCalls
import Whitefoot.OwnProofs.StartStore

/-!
# The start of a realized run

The implementation calls the entry as a caller does [PROG-3], so the machine
a run starts with holds what a call leaves: the store of `before` with the
arguments bound in the entry's activation (`StartStore.lean`). What the call
establishes (`EntryRealized`) then gives the frame invariants of the entry's
frame, at its function's first node, by the lemmas that give them of a
callee (`EntryBindings.agree`, `SharesKept.entry_shares`).
-/

namespace Kernel
namespace StartState

variable {C P Ty : Type} [Code C P]

variable [DecidableEq Ty] {R : Realized C P Ty}

omit [DecidableEq Ty] in
/-- The start gives a root outside the entry's activation the type it has
with no frame on the stack: its store holds no reference into a state. -/
theorem types {f : Frame P} (act : f.act = (Code.entryStart (P := P) R.code).act) {r : Root}
    (free : ∀ x, r ≠ .binding (Code.entryStart (P := P) R.code).act x) :
    R.rootTy [f] (Machine.start R.code : Machine P).store r =
      stackRootTy R.prog R.nodeOf [] (Machine.start R.code : Machine P).store r := by
  cases r with
  | binding a x =>
    have ne : (f.act == a) = false := by
      rw [beq_eq_false_iff_ne, act]
      intro eq
      exact free x (by rw [eq])
    simp [Realized.rootTy, stackRootTy, ne]
  | state o =>
    have no : ∀ b : Body Ty, b.atomicBinders.find? (fun x =>
        (Machine.start R.code : Machine P).store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)) = none := by
      intro b
      rw [List.find?_eq_none]
      intro x _ eq
      have eq := beq_iff_eq.mp eq
      exact Machine.start_admits (ov_root?_mem eq) rfl (.inl (List.mem_singleton_self _))
    simp only [Realized.rootTy, stackRootTy, List.findSome?_cons, List.findSome?_nil, no, Option.bind_none]
    cases (R.nodeOf f.point).bind fun (fn, _) => R.prog[fn]? <;> rfl
  | constant x => rfl
  | word o => rfl
  | frozen o => rfl

/-- The arguments are bound as a call binds them. -/
theorem bindings (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) {b : Body Ty}
    (body : R.prog[0]? = some b) :
    EntryBindings b (before (P := P) R.code) (Code.entryStart (P := P) R.code).act
      (Code.entryStart (P := P) R.code).args where
  fresh := before_fresh R.code
  distinct := boundNames_nodup h.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? body)
  names := ((realized h).args b body).names
  copies := ((realized h).args b body).copies
  noArgs := bound_not_arg h.2.2.2.2.2.2.2.2.1 (List.mem_of_getElem? body)

omit [DecidableEq Ty] in
private theorem before_ranges (c : C) : rangesWellFormed (before (P := P) c) = true := by
  refine List.all_eq_true.mpr ?_
  rintro ⟨r, v⟩ mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases eq
    rfl

end StartState

open StartState

theorem startAgrees : StartAgrees := by
  intro C P Ty code dec R reach
  have real := reach.1
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := real.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨rfl, ?_⟩
  intro _ s strand found
  have mem : strand ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨?_, trivial⟩
  obtain ⟨b, body, node⟩ := entry_body real
  have args := (realized real).args b body
  have values := args.values
  rw [store_eq R.code] at values
  have values := values.unbind fun x v arg q hq y => outside R.code arg hq y
  have made := (bindings real body).agree (rt' := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (before_unborn R.code) values
    (fun x t _ base es ks arg => by
      have out := outside R.code arg (q := base) (.inr (List.mem_append_left _ (by simp [Held.support, Held.base, RefSupport.places])))
      cases root : base.root with
      | binding a y =>
        have ne : a ≠ (Code.entryStart (P := P) R.code).act := fun eq => out y (by rw [root, eq])
        simp [outsideAct, root, ne]
      | _ => simp [outsideAct, root])
    (before_ranges R.code)
    (fun r free => by
      have same := types (R := R) (f := frame R.code) rfl free
      rw [store_eq R.code] at same ⊢
      exact same)
    (by have apart := args.apart; rw [store_eq R.code] at apart; exact apart)
    (prepared R.code) [] rfl (R.val (Machine.start R.code) (frame R.code))
  rw [← store_eq R.code, ← trace_eq R.code] at made
  exact reach.atEntry (f := frame R.code) (m' := Machine.start R.code) (frames := [frame R.code]) point body node made

theorem startShares : StartShares := by
  intro C P Ty code dec R reach live s strand found g hg
  have real := reach.1
  have point : R.nodeOf (Code.entry R.code) = some (0, 0) := real.2.2.2.2.2.2.2.2.2.2.1
  have agrees := (startAgrees C P Ty R reach).2 live s strand found
  have mem : strand ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp mem
  obtain rfl := List.mem_singleton.mp hg
  obtain ⟨fn, j, b, a, here, body, state, held⟩ := agrees.1
  have same : (0, 0) = (fn, j) := Option.some.inj (point.symm.trans here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  have node := StepShares.entry_node reach (running R) point body
  have args := (realized real).args b body
  have bound := bindings real body
  have ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at held
    exact held.1.2.2.2
  obtain ⟨a', G, state', shared⟩ := SharesKept.entry_shares (v := R.val (Machine.start R.code) (frame R.code))
    (rt := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (act := (frame R.code : Frame P).act) reach body node ranges (by
      intro x t param
      obtain ⟨v, one, two, _⟩ := entry_pair bound.names bound.copies param
      obtain ⟨z, sel, typed⟩ := args.selections x t param v one
      refine ⟨v, z, ?_, ?_, sel, ?_⟩
      · rw [store_eq R.code]
        exact bound.lookup one
      · rw [store_eq R.code]
        exact bound.lookup two
      · obtain ⟨ts, targets⟩ := SharesKept.sel_targets sel
        have free : ∀ x, RowShares.selRoot z ≠ .binding (Code.entryStart (P := P) R.code).act x := by
          intro y
          cases v with
          | owned => cases sel
          | ref q =>
            obtain rfl := Option.some.inj sel
            exact outside R.code one (.inl (List.mem_singleton_self _)) y
          | range base es =>
            obtain rfl := Option.some.inj sel
            exact outside R.code one (.inr (List.mem_append_left _ (by simp [Held.support, Held.base, RefSupport.places]))) y
        exact (RowShares.selectionTyped_rt (types (R := R) (f := frame R.code) rfl free) t).trans typed)
    args.keys
  refine ⟨⟨0, 0, b, a', G, point, body, state', shared⟩, SharesKept.Idle.prepared fun i w root => ?_⟩
  rw [store_eq R.code] at root
  rw [bound.temporary i] at root
  cases root

end Kernel
