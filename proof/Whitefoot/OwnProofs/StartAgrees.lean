module

public import Whitefoot.OwnProofs.StepSharesCalls
public import Whitefoot.OwnProofs.StartStore

/-!
# The start of a realized run

The implementation calls the entry as a caller does [PROG-3], so the machine
a run starts with holds what a call leaves: the store of `before` with the
arguments bound in the entry's activation (`StartStore.lean`). What the call
establishes (`EntryRealized`) then gives the frame invariants of the entry's
frame, at its function's first node, by the lemmas that give them of a
callee (`EntryBindings.agree`, `SharesKept.entry_shares`).
-/

@[expose] public section


namespace Kernel
namespace StartState

variable {C P Ty : Type} [Code C P]

variable [DecidableEq Ty] {R : SeqRun C P Ty}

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
    simp [SeqRun.rootTy, stackRootTy, ne]
  | state o =>
    have no : ∀ b : Body Ty, b.atomicBinders.find? (fun x =>
        (Machine.start R.code : Machine P).store.root? (.binding f.act x) == some (.ref ⟨.state o, []⟩)) = none := by
      intro b
      rw [List.find?_eq_none]
      intro x _ eq
      have eq := beq_iff_eq.mp eq
      exact Machine.start_admits (ov_root?_mem eq) rfl (.inl (List.mem_singleton_self _))
    simp only [SeqRun.rootTy, stackRootTy, List.findSome?_cons, List.findSome?_nil, no, Option.bind_none]
    cases (R.nodeOf f.point).bind fun (fn, _) => R.prog[fn]? <;> rfl
  | constant x => rfl
  | word o => rfl
  | frozen o => rfl

/-- The arguments are bound as a call binds them. -/
theorem bindings (h : R.EntryChecks) {b : Body Ty}
    (body : R.prog[0]? = some b) :
    EntryBindings b (before (P := P) R.code) (Code.entryStart (P := P) R.code).act
      (Code.entryStart (P := P) R.code).args where
  fresh := before_fresh R.code
  distinct := boundNames_nodup h.names (List.mem_of_getElem? body)
  names := (h.arguments.args b body).names
  copies := (h.arguments.args b body).copies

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

/-- The external frame follows from the original retained handles and
the entry's argument checks. No argument needs a synthetic selector. -/
theorem external_frame {tc : TypeCells Ty} {b : Body Ty} {rt : Root → Option Ty} (c : C)
    (args : EntryArguments tc (Machine.start c : Machine P).store rt b
      (Code.entryStart c).act (Code.entryStart c).args
      (fun _ h => ∀ a ∈ h.selectors, selectorBacked ((Machine.start c : Machine P).store.get? a) = true))
    (kept : FrozenKept b (Code.entryStart c)) (val : Valuation) :
    EntryAnchors.InitialFrame tc val (Machine.start c : Machine P).store
      (Machine.start c : Machine P).trace rt b (Code.entryStart c) := by
  have distinct : b.boundNames.Nodup := by
    rw [← args.names]
    exact (Code.entryStart_formed (P := P) c).args
  have bound : EntryBindings b (before (P := P) c) (Code.entryStart c).act (Code.entryStart c).args :=
    ⟨before_fresh c, distinct, args.names, args.copies⟩
  have values := (EntryArguments.external (c := c) args kept).2
  have apart := args.apart
  rw [store_eq c] at apart
  rw [store_eq c, trace_eq c]
  refine bound.external_agree (before_unborn c) (fun _ _ arg _ part => outside c arg part)
    values ?_ (before_ranges c) apart (prepared c : Machine P) [] rfl val
  intro x t _ base es ks arg
  have away := outside c arg (q := base) (.inr (List.mem_append_left _ (by simp [Held.support, Held.base])))
  cases root : base.root with
  | binding a y =>
    have ne : a ≠ (Code.entryStart (P := P) c).act := fun eq => away y (by rw [root, eq])
    simp [outsideAct, root, ne]
  | _ => simp [outsideAct, root]

end StartState

open StartState

namespace SeqRun.EntryChecks

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

theorem of_realizes {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (h : R.RealizesOn on over) (start : R.At (Machine.start R.code))
    (here : on (Machine.start R.code)) : R.EntryChecks :=
  ⟨bodyChecks_of_realizes h, h.2.2.2.2.2.2.2.2.2.1, realized h, entryBody_of_realizes h start here⟩

theorem agrees (real : R.EntryChecks) : R.AllAgree (Machine.start R.code) := by
  have point := real.point
  refine ⟨rfl, ?_⟩
  intro _ s strand found
  have mem : strand ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨?_, trivial⟩
  obtain ⟨b, body, node⟩ := real.first
  have args := real.arguments.args b body
  have values := args.values
  rw [store_eq R.code] at values
  have values := values.unbind fun x v arg q hq y => outside R.code arg hq y
  have made := (bindings real body).agree (rt' := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (before_unborn R.code) values
    (fun x t _ base es ks arg => by
      have out := outside R.code arg (q := base) (.inr (List.mem_append_left _ (by simp [Held.support, Held.base])))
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
  exact real.toBodyChecks.atEntry (f := frame R.code) (m' := Machine.start R.code) (frames := [frame R.code]) point body node made

theorem shares (real : R.EntryChecks) : R.AllShare (Machine.start R.code) := by
  intro live s strand found g hg
  have point := real.point
  have agrees := real.agrees.2 live s strand found
  have mem : strand ∈ [({ id := [], frames := [frame R.code] } : Strand P)] := List.mem_of_find?_eq_some found
  obtain rfl := List.mem_singleton.mp mem
  obtain rfl := List.mem_singleton.mp hg
  obtain ⟨fn, j, b, a, here, body, state, held⟩ := agrees.1
  have same : (0, 0) = (fn, j) := Option.some.inj (point.symm.trans here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨_, hb, node⟩ := real.first
  rw [body] at hb
  cases hb
  have args := real.arguments.args b body
  have bound := bindings real body
  have ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at held
    exact held.1.2.2.2
  obtain ⟨a', G, state', shared⟩ := SharesKept.entry_shares (v := R.val (Machine.start R.code) (frame R.code))
    (rt := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (act := (frame R.code : Frame P).act) real.toBodyChecks body node ranges (by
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
            exact outside R.code one (.inr (List.mem_append_left _ (by simp [Held.support, Held.base]))) y
        exact (SharesKept.arg_moved (types (R := R) (f := frame R.code) rfl free) rfl).trans typed)
    args.keys
  exact ⟨0, 0, b, a', G, point, body, state', shared⟩

theorem initial (real : R.EntryChecks) (here : R.At (Machine.start R.code)) : R.AgreedRun (Machine.start R.code) :=
  .start (here := here) real.agrees real.shares

end SeqRun.EntryChecks

/-- Full realization supplies the static checks, each source and each edge. -/
theorem SeqRun.realization_iff {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    (start : R.At (Machine.start R.code)) :
    R.realizes ↔
      R.Static ∧ (∀ m, R.RealizesAt m) ∧ ∀ m src n, R.Carries m src n := by
  constructor
  · intro h
    have entry := SeqRun.EntryChecks.of_realizes h start trivial
    obtain ⟨_, _, apart, calls, tails, cover, writes, refs, _, _, _, rows, ⟨walks, values⟩, edges, cells⟩ := h
    exact ⟨⟨entry, apart, calls, tails, cover, writes, refs, cells⟩,
      fun m => ⟨rows m trivial, walks m trivial, values m trivial⟩, fun m src n => edges m n src trivial⟩
  · rintro ⟨checks, rows, edges⟩
    exact checks.realizes (fun m _ => rows m) fun m src n _ => edges m src n

theorem startAgrees : StartAgrees := fun _ _ _ _ _ _ reach =>
  (SeqRun.EntryChecks.of_realizes reach.1 reach.2.2.1 (Or.inr ⟨trivial, rfl⟩)).agrees

theorem startShares : StartShares := fun _ _ _ _ _ _ reach =>
  (SeqRun.EntryChecks.of_realizes reach.1 reach.2.2.1 (Or.inr ⟨trivial, rfl⟩)).shares

end Kernel
