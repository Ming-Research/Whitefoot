import Whitefoot.OwnProofs.StepSharesCalls

/-!
# The start of a realized run

The implementation calls the entry as a caller does [PROG-3], so the machine
a run starts with holds what a call leaves: the store of `before` with the
arguments bound in the entry's activation (`store_eq`), and the records of
those bindings at the end of the trace (`trace_eq`). What the call
establishes (`EntryRealized`) then gives the frame invariants of the entry's
frame, at its function's first node, by the lemmas that give them of a
callee (`EntryBindings.agree`, `SharesKept.entry_shares`).
-/

namespace Kernel
namespace StartState

variable {C P Ty : Type} [Code C P]

/-- The start's store before the arguments are bound. -/
def before (c : C) : Store where
  roots := (Code.entryStart c).caller.map (fun x => (Root.binding ([], 0) x.1, Held.owned x.2)) ++
    ((Code.entryStart c).objects.zipIdx.map (fun x => (x.1.kind.root ([], x.2), Held.owned x.1.value)) ++
      (Code.consts c).map (fun x => (.constant x.1, .owned x.2)))
  acts := if (Code.entryStart c).caller.isEmpty then [] else [([], 0)]

private theorem bind_fresh (act : ActId) : ∀ (args : List (String × Held)) (s : Store),
    (args.map (·.1)).Nodup → (∀ x v, x ∈ args.map (·.1) → (Root.binding act x, v) ∉ s.roots) →
    args.foldl (fun s (x : String × Held) => s.setRoot (.binding act x.1) (some x.2)) s =
      { s with roots := args.reverse.map (fun x => (Root.binding act x.1, x.2)) ++ s.roots }
  | [], _, _, _ => rfl
  | (x, v) :: args, s, nd, fresh => by
    rw [List.map_cons, List.nodup_cons] at nd
    have kept : s.roots.filter (·.1 != Root.binding act x) = s.roots := by
      rw [List.filter_eq_self]
      rintro ⟨r, w⟩ mem
      rw [bne_iff_ne]
      intro eq
      have eq : r = .binding act x := eq
      subst eq
      exact fresh x w List.mem_cons_self mem
    have set : s.setRoot (.binding act x) (some v) = { s with roots := (.binding act x, v) :: s.roots } := by
      simp only [Store.setRoot, kept]
    rw [List.foldl_cons]
    show args.foldl _ (s.setRoot (.binding act x) (some v)) = _
    rw [set, bind_fresh act args _ nd.2]
    · simp
    · intro y w hy mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact nd.1 hy
      · exact fresh y w (List.mem_cons_of_mem _ hy) mem

/-- No root of the store before the arguments are bound is of the entry's
activation. -/
theorem before_fresh (c : C) (x : String) (v : Held) :
    (Root.binding (Code.entryStart (P := P) c).act x, v) ∉ (before (P := P) c).roots := by
  intro mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have one := EntryStart.act_of_caller (List.mem_map.mpr ⟨y, hy, rfl⟩)
    have same := (Root.binding.inj (Prod.mk.inj eq).1).1
    rw [one] at same
    simp at same
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨y, _, eq⟩ := List.mem_map.mp mem
    exact ObjKind.root_ne_binding _ _ _ _ (Prod.mk.inj eq).1
  · obtain ⟨y, _, eq⟩ := List.mem_map.mp mem
    cases (Prod.mk.inj eq).1

theorem before_unborn (c : C) : (Code.entryStart (P := P) c).act ∉ (before (P := P) c).acts := by
  unfold before EntryStart.act
  cases (Code.entryStart (P := P) c).caller.isEmpty <;> simp

/-- The start's store is the caller's with the arguments bound, as a call
binds them. -/
theorem store_eq (c : C) (record : Bool := true) :
    (Machine.start c record : Machine P).store =
      bindArgs (before (P := P) c) (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args := by
  have bound := bind_fresh (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args
    ((before (P := P) c).beginActivation (Code.entryStart (P := P) c).act) (Code.entryStart_formed (P := P) c).args
    (fun x v _ => before_fresh c x v)
  refine Eq.trans ?_ bound.symm
  show (⟨(Code.entryStart (P := P) c).roots ++ _, (Code.entryStart (P := P) c).acts⟩ : Store) = _
  unfold EntryStart.roots EntryStart.acts EntryStart.act before Store.beginActivation
  cases (Code.entryStart (P := P) c).caller.isEmpty <;> simp

/-- The start with the trace of the preparation alone. -/
def prepared (c : C) : Machine P :=
  { (Machine.start c : Machine P) with
    trace := (((Code.entryStart (P := P) c).objects.zipIdx.flatMap (fun x =>
      .create ([], x.2) :: List.replicate (x.1.handles - 1) (.share ([], x.2)))).map
        fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray }

/-- The start's trace ends with the records a call makes of the arguments it
binds. -/
theorem trace_eq (c : C) :
    (Machine.start c : Machine P).trace = ((prepared c : Machine P).emit []
      (bindEvents (Code.entryStart (P := P) c).act (Code.entryStart (P := P) c).args)).trace := by
  have origin : (prepared c : Machine P).originOf [] = [] := by
    simp [prepared, Machine.originOf, Machine.strand?, Machine.start, Machine.startAt, Strand.origin]
  have record : (prepared c : Machine P).record = true := rfl
  rw [Machine.emit, if_pos record]
  show ((startEvents (Code.entryStart c)).map _).toArray = _
  simp only [origin, startEvents, List.map_append, prepared]
  simp

/-- A place an argument selects or depends on lies outside the entry's
activation. -/
theorem outside (c : C) {x : String} {v : Held} (arg : (x, v) ∈ (Code.entryStart (P := P) c).args) {q : Place}
    (hq : q ∈ v.targets.getD [] ∨ q ∈ v.support.places) (y : String) :
    q.root ≠ .binding (Code.entryStart (P := P) c).act y := by
  intro eq
  obtain ⟨zero, mem⟩ := EntryStart.admits_binding ((Code.entryStart_formed (P := P) c).refs _ arg q hq) eq
  rw [EntryStart.act_of_caller mem] at zero
  simp at zero

variable [DecidableEq Ty] {R : Realized C P Ty}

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

/-- What a realized run establishes of its entry's call. -/
theorem realized (h : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    EntryRealized (P := P) R.code R.tc R.prog R.nodeOf := h.2.2.2.2.2.2.2.2.2.2.2.1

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

/-- The entry's frame. -/
abbrev frame (c : C) : Frame P := { point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }

/-- The entry's frame runs its row at the start. -/
theorem running (R : Realized C P Ty) :
    RunningFrame R.code R.env (Machine.start R.code) [] { id := [], frames := [frame R.code] } (frame R.code) :=
  ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩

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
  obtain ⟨fn, j, here, step⟩ := realizes_at real (running R)
  have same : (0, 0) = (fn, j) := Option.some.inj (point.symm.trans here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨b, body, node⟩ : ∃ b, R.prog[0]? = some b ∧ 0 < b.nodes.length := by
    unfold stepRealizes stepRealizesAt at step
    split at step
    · cases step
    · rename_i c a node hat
      obtain ⟨b, hb, _, hnode, _⟩ := nodeAt?_some hat
      exact ⟨b, hb, (List.getElem?_eq_some_iff.mp hnode).1⟩
  have args := (realized real).args b body
  have values := args.values
  rw [store_eq R.code] at values
  have values := values.unbind fun x v arg q hq y => outside R.code arg hq y
  have made := (bindings real body).agree (rt' := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (before_unborn R.code) values
    (fun x t _ base es ks arg => by
      have out := outside R.code arg (q := base) (.inr (List.mem_append_left _ (by simp [Held.support])))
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
            exact outside R.code one (.inr (List.mem_append_left _ (by simp [Held.support]))) y
        exact (RowShares.selectionTyped_rt (types (R := R) (f := frame R.code) rfl free) t).trans typed)
    args.keys
  refine ⟨⟨0, 0, b, a', G, point, body, state', shared⟩, SharesKept.Idle.prepared fun i w root => ?_⟩
  rw [store_eq R.code] at root
  rw [bound.temporary i] at root
  cases root

end Kernel
