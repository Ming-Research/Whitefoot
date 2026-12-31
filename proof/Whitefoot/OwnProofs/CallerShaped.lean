module

public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.OpenStateShaped
public import Whitefoot.OwnProofs.StartStore

/-!
# The storage of the entry's caller (PROG-3)

A reference parameter of the entry may reach a binding of the entry's caller,
which no frame runs. Such a binding is written only through a reference: by a
row of the root context, by the return of a call whose result goes to a
place in it, and by the host for a call of the root context (`HostWaits.lean`).
So at every machine of an agreed run it holds a value of the
type its caller gave it, every part filled but the places the root context's
frames write on their return and the one the outcome of its host call goes to, and the frame a strand began with returns to
none (`callerFit`). `CallHistory.lean` reads from it that a slot of the
caller's storage the entry may write is in its storage's window.
-/

@[expose] public section


namespace Kernel
namespace ReturnPlaces

open ExitFacts BinderSet Pr Strands ControlSame Hold OpenStates
open SeqRun (CallerKept CallerFit)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The roots outside every frame -/

/-- A root in no frame's binding: an object's state, or a binding of the
entry's caller. -/
def Outer (R : SeqRun C P Ty) (r : Root) : Prop :=
  (∃ o, r = .state o) ∨ ∃ a x, r = .binding a x ∧ CallerAct R a

theorem outer_binding (reach : R.Reached m) {y : Strand P} (hy : y ∈ m.strands) {g : Frame P}
    (hg : g ∈ y.frames) {r : Root} (out : Outer R r) (x : String) : r ≠ .binding g.act x := by
  rintro rfl
  rcases out with ⟨_, eq⟩ | ⟨_, _, eq, outer⟩
  · cases eq
  · obtain ⟨rfl, _⟩ := Root.binding.inj eq
    exact StackOrder.callerAct_apart reach hy hg outer

section Controls

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- The control of a row, but for a host call, writes a binding of the entry's
caller only as a return to a place in it. -/
theorem control_caller (reach : R.Reached m) (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl
      accs eff = .next m₂ e)
    (own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, ∃ y, q = Place.binding f.act y)
    (noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n)
    {a : ActId} {x : String} (outer : CallerAct R a)
    (ret : ∀ r, ctl = .ret r → ∀ d ∈ f.dests, d.root ≠ .binding a x) :
    RootKept.Same (.binding a x) u m₂.store := by
  have away : ∀ y, Root.binding a x ≠ .binding f.act y :=
    outer_binding reach S.hmem (by rw [S.hfr]; exact List.mem_cons_self) (.inr ⟨a, x, rfl, outer⟩)
  have off : ∀ q ∈ ctl.pendingDest, ctl.sends = false → q.root ≠ .binding a x := by
    intro q hq other root
    obtain ⟨y, rfl⟩ := own other q hq
    exact away y root.symm
  have first := reach.2.2.1.inv.first
  rw [← S.hM1]
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o' hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume =>
    refine call_same hss fun y eq => ?_
    have number := congrArg Prod.snd ((Root.binding.inj eq).1.symm.trans outer.1)
    have pos := first f.origin
    rw [← S.hM1c] at pos
    exact Nat.ne_of_gt pos number
  | tail entry args rel =>
    refine ControlSame.tail_same hss fun y eq => ?_
    have number := congrArg Prod.snd ((Root.binding.inj eq).1.symm.trans outer.1)
    have pos := first f.origin
    rw [← S.hM1c] at pos
    exact Nat.ne_of_gt pos number
  | start entry args dest n walk =>
    refine start_same hss fun y eq => ?_
    have id := congrArg Prod.fst ((Root.binding.inj eq).1.symm.trans outer.1)
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) id
  | ret r => exact ret_same hss S.hred away fun d hd => .other (ret r rfl d hd)
  | input dest n => exact input_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
  | share o' dest n =>
    exact share_ctl_same hss S.hred (.other (off dest List.mem_cons_self rfl))
  | close handle dest n =>
    obtain ⟨y, place, _⟩ := S.rf.closes _ _ _ rfl
    exact close_ctl_same hss S.hred (.other fun root => away y (by rw [← root, place]; rfl))
  | create kind w v dest n =>
    exact create_ctl_same hss (by cases kind <;> intro same <;> cases same) S.hred
      (.other (off dest List.mem_cons_self rfl))
  | _ => exact False.elim S.rf.edge

end Controls

/-- A step a strand owes writes no binding of the entry's caller while the
strand has a frame, and none ever where the strand is a started one. -/
theorem pending_caller (reach : R.Reached m) (live : m.ended = none) {s : StrandId} {st : Strand P}
    {m₂ : Machine P} {e : List Effect} {p : Pending} {rest : List Pending} (hs : m.strand? s = some st)
    (hp : st.pending = p :: rest)
    (hss : pendingStep m { st with steps := st.steps + 1, pending := rest } p = .next m₂ e)
    {a : ActId} {x : String} (outer : CallerAct R a) (here : st.frames ≠ [] ∨ s ≠ []) :
    RootKept.Same (.binding a x) m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have origin := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
  have root : R.order.home [] = [] := reach.2.2.1.root
  have apart : ∀ a' : ActId, st.frames = [] → R.order.home a'.1 = s → ∀ y, Root.binding a x ≠ .binding a' y := by
    intro a' none_ id y eq
    rcases here with here | here
    · exact here none_
    · rw [← (Root.binding.inj eq).1, outer.1] at id
      exact here (id.symm.trans root)
  cases p with
  | release q walk =>
    cases hr : release walk m st.id q with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      show RootKept.Same (.binding a x) m.store m₃.store
      refine StoreSame.release_same hr (.other fun root => ?_)
      rcases origin with ⟨k, o', rfl⟩ | ⟨f, callers, frames, y, bound, _⟩ | ⟨a', none_, id, rfl, _⟩ |
        ⟨a', y, replaced, _, bound, _, _, _, last⟩
      · cases k <;> cases root
      · exact outer_binding reach mem (by rw [frames]; exact List.mem_cons_self) (.inr ⟨a, x, rfl, outer⟩) y
          (root.symm.trans bound)
      · exact apart a' none_ id _ root.symm
      · refine StackOrder.callerAct_not_replaced reach mem ?_ replaced
          ((Root.binding.inj (root.symm.trans bound)).1 ▸ outer)
        rw [hp]
        exact List.mem_cons_of_mem _ (List.mem_of_getLast? last)
  | endOfLife o recv =>
    have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
    cases hr : endOfLife m st.id o recv with
    | error err => simp [pendingStep, hr] at hss
    | ok res =>
      obtain ⟨m₃, pend⟩ := res
      simp only [pendingStep, hr] at hss
      cases hss
      show RootKept.Same (.binding a x) m.store m₃.store
      refine StoreSame.endOfLife_binding hr fun d to => ?_
      rcases due with none_ | ⟨f, callers, dest, sent, frames, _, y, _, _, _, _, _, place, _⟩
      · rw [none_] at to
        cases to
      rw [Option.some.inj (to.symm.trans sent), place]
      exact (outer_binding (g := f) (r := .binding a x) reach mem (by rw [frames]; exact List.mem_cons_self)
        (.inr ⟨a, x, rfl, outer⟩) y).symm
  | drop act =>
    simp only [pendingStep] at hss
    split at hss
    · cases hss
    · cases hss
      show RootKept.Same (.binding a x) m.store
        ((m.emit st.id (activationEnd m act)).dropActivation act).store
      rw [Machine.dropActivation_store, Machine.emit_store]
      refine RootKept.dropActivation_same _ _ ?_
      rcases origin.1 with none_ | replaced
      · exact apart act none_ origin.2.1
      · intro y eq
        refine StackOrder.callerAct_not_replaced reach mem ?_ replaced ((Root.binding.inj eq).1 ▸ outer)
        rw [hp]
        exact List.mem_cons_self

/-- A join writes the joined strands' results to bindings of the waiting frame,
so to no root outside every frame, and a strand it ends has no frame left. -/
theorem joining_outer (reach : R.Reached m) {s : StrandId} {st : Strand P} {m₂ : Machine P} {e : List Effect}
    {ids : List StrandId} {next : P} {g : Frame P} {rest : List (Frame P)} (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted R.env = false) (hp : st.pending = [])
    (hm : st.mode = .joining ids [] next) (hfr : st.frames = g :: rest)
    (hj : Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (h : stepStrand R.code R.env m s = .next m₂ e) {r : Root} (out : Outer R r) {y : Strand P}
    (hy : y ∈ m.strands) (here : y.frames ≠ []) (read : StrandLocal.Readable R.order.home y.id y.holding r) :
    RootKept.Same r m.store m₂.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have away := outer_binding reach mem (by rw [hfr]; exact List.mem_cons_self) out
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have red : st.redirect = [] := (shape.2.2 st mem).redirect
  obtain ⟨fn, j, b, node, hn1, hb, hnode, _, results, joined⟩ := hj
  refine joining_same hend hs hc hx hp hm red ?_ ?_ h
  · intro i hi x hx' hxi d hd
    refine .other fun root => ?_
    have hsa : strandAt m.strands i = some x := by
      rw [← hxi]
      exact strand?_of_nodup shape.1 hx'
    rcases results with ⟨_, none_⟩ | ⟨name, i0, z, _, hids, hz, hres⟩
    · have hn := none_ i hi
      rw [hsa] at hn
      simp [hd] at hn
    · obtain rfl : i = i0 := by
        rw [hids] at hi
        exact List.mem_singleton.mp hi
      obtain rfl := Option.some.inj (hsa.symm.trans hz)
      rw [hres] at hd
      rw [← Option.some.inj hd] at root
      exact away _ root.symm
  · rintro i hi n rfl
    have id : i = y.id := by
      obtain ⟨z, there, _⟩ := joined i hi
      obtain ⟨hz, named⟩ := strandAt_some there
      have own := reach.2.2.1.home hz
      rw [named] at own
      exact own.symm.trans read
    have waited : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false) = none :=
      joining_done hend hs hc hx hp hm h
    have one := List.find?_eq_none.mp waited i hi
    have found : m.strand? i = some y := by
      rw [id]
      exact strand?_of_nodup shape.1 hy
    simp only [found] at one
    cases done : y.completed
    · simp [done] at one
    · exact here ((shape.2.2 y hy).done done)

/-! ## The shape of the caller's storage -/

/-- No frame of a strand runs the caller's activation, so a stack gives a
binding of it the type the caller gave. -/
theorem caller_type (reach : R.Reached m) {st : Strand P} (mem : st ∈ m.strands) {gs : List (Frame P)}
    (sub : ∀ k ∈ gs, k ∈ st.frames) (lent : CallerAct R ([], 0)) (s : Store) (x : String) :
    R.rootTy gs s (callerRoot x) = R.nodeOf.callerTy (callerRoot x) := by
  have none_ : gs.find? (·.act == ([], 0)) = none := by
    rw [List.find?_eq_none]
    intro k hk same
    exact StackOrder.callerAct_apart reach mem (sub k hk) (by rw [beq_iff_eq.mp same]; exact lent)
  simp only [SeqRun.rootTy, stackRootTy, none_]

omit [Code C P] [DecidableEq Ty] in
theorem callerKept_nil (s : Store) {root : Prop} (holes : List Place) (started : ¬ root) :
    CallerKept R s root [] holes where
  bottom _ h := by cases h
  fit h := (h rfl).elim
  framed top := (started top).elim

omit [Code C P] [DecidableEq Ty] in
theorem callerKept_same {s s' : Store} {root : Prop} {frames : List (Frame P)} {holes : List Place}
    (same : frames ≠ [] → root → ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t →
      RootKept.Same (callerRoot x) s s') (h : CallerKept R s root frames holes) :
    CallerKept R s' root frames holes where
  bottom := h.bottom
  fit some_ top x t typed := fit_same (same some_ top x t typed) (h.fit some_ top x t typed)
  framed := h.framed

omit [Code C P] [DecidableEq Ty] in
/-- Another frame for the head, of the same saved places. -/
theorem callerKept_head {s : Store} {root : Prop} {f f' : Frame P} {callers : List (Frame P)} {holes : List Place}
    (dests : f'.dests = f.dests) (h : CallerKept R s root (f :: callers) holes) :
    CallerKept R s root (f' :: callers) holes where
  bottom k last := by
    cases callers with
    | nil =>
      obtain rfl := Option.some.inj last
      exact dests.trans (h.bottom f rfl)
    | cons g rest =>
      refine h.bottom k ?_
      rw [List.getLast?_cons_cons] at last ⊢
      exact last
  fit _ top x t typed := by
    have fit := h.fit (List.cons_ne_nil _ _) top x t typed
    simpa only [List.flatMap_cons, dests] using fit
  framed _ := List.cons_ne_nil _ _

omit [Code C P] [DecidableEq Ty] in
/-- Replacing a strand, and perhaps adding some, where no binding of the
caller another strand keeps is written, keeps the caller's storage if the
strand's own steps do. -/
theorem set_lent {st st' : Strand P} {m₂ : Machine P} {extra : List (Strand P)} (old : CallerFit R m)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id)
    (added : ∀ y ∈ extra, CallerKept R m₂.store (y.id = []) y.frames y.awaited)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m₂.store)
    (own : CallerKept R m₂.store (st.id = []) st'.frames st'.awaited) : CallerFit R m₂ := by
  intro y hy
  rw [hs] at hy
  rcases mem_setL hy with ⟨rfl, _⟩ | ⟨hy', ne⟩
  · rw [id]
    exact own
  · rcases List.mem_append.mp hy' with h | h
    · exact callerKept_same (others y h (by rw [← id]; exact ne)) (old y h)
    · exact added y h

omit [Code C P] [DecidableEq Ty] in
theorem set_lent_one {st st' : Strand P} {m₂ : Machine P} (old : CallerFit R m)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m₂.store)
    (own : CallerKept R m₂.store (st.id = []) st'.frames st'.awaited) : CallerFit R m₂ :=
  set_lent (extra := []) old (by rw [List.append_nil]; exact hs) id (fun _ h => by cases h) others own

omit [Code C P] [DecidableEq Ty] in
/-- The same of a strand that waits for no outcome of the host. -/
theorem set_kept {st st' : Strand P} {m₂ : Machine P} {extra : List (Strand P)} (old : CallerFit R m)
    (hs : m₂.strands = setL (m.strands ++ extra) st') (id : st'.id = st.id) (awaits : st'.awaited = [])
    (added : ∀ y ∈ extra, CallerKept R m₂.store (y.id = []) y.frames y.awaited)
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m₂.store)
    (own : CallerKept R m₂.store (st.id = []) st'.frames []) : CallerFit R m₂ :=
  set_lent old hs id added others (by rw [awaits]; exact own)

omit [Code C P] [DecidableEq Ty] in
theorem set_kept_one {st st' : Strand P} {m₂ : Machine P} (old : CallerFit R m)
    (hs : m₂.strands = setL m.strands st') (id : st'.id = st.id) (awaits : st'.awaited = [])
    (others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m₂.store)
    (own : CallerKept R m₂.store (st.id = []) st'.frames []) : CallerFit R m₂ :=
  set_kept (extra := []) old (by rw [List.append_nil]; exact hs) id awaits (fun _ h => by cases h) others own

section Rows

variable {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {evs : List RowEvent} {ctl : Control P} {M1 m₂ : Machine P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
  {env : Env} {accs : List Access} {eff e : List Effect}

/-- After a row of the root context each binding of the caller holds a value
of its type but at the places the row's control writes later and those the
frames write on their return. -/
theorem row_caller (reach : R.Reached m) (run : R.AgreedRun m)
    (old : CallerKept R m.store (st.id = []) st.frames [])
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u evs ctl) (top : st.id = []) (x : String) (t : Ty)
    (typed : R.nodeOf.callerTy (callerRoot x) = some t) :
    holdsFitExcept R.tc u t ⟨callerRoot x, []⟩ (ctl.pendingDest ++ st.frames.flatMap (·.dests)) = true := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have lent := StackOrder.callerAct_of_typed reach typed
  have here : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have away := outer_binding reach mem here (r := callerRoot x) (.inr ⟨_, x, rfl, lent⟩)
  have some_ : st.frames ≠ [] := List.ne_nil_of_mem here
  obtain ⟨younger, g, split⟩ : ∃ younger g, st.frames = younger ++ [g] := by
    rcases List.eq_nil_or_concat st.frames with none_ | ⟨younger, g, split⟩
    · exact (some_ none_).elim
    · exact ⟨younger, g, by simpa using split⟩
  have last : g.dests = [] := old.bottom g (by rw [split]; simp)
  have dests : st.frames.flatMap (·.dests) = younger.flatMap (·.dests) := by
    rw [split]
    simp [last]
  have before := old.fit some_ top x t typed
  rw [dests] at before ⊢
  refine row_root reach run running stack res split ?_ ?_ before
  · rintro d - - - at_
    exact {
      own := fun y => by rw [at_]; exact away y
      word := fun _ eq => nomatch eq
      statement := fun _ _ _ _ _ root => nomatch root
    }
  · rw [caller_type reach mem (fun _ hk => hk) lent]
    exact typed

/-- A row and its control keep the caller's storage, if a host call does. -/
theorem control_kept {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m) (old : CallerFit R m)
    (from_ : R.StepFrom m s st m') (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u evs ctl)
    (S : Hold.RowStep R m st f callers u ctl M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers ctl
      accs eff = .next m₂ e)
    (host : ∀ name args waits d ws n, ctl = .host name args waits d ws n → CallerFit R m₂) : CallerFit R m₂ := by
  by_cases calls : ∃ name args waits d ws n, ctl = .host name args waits d ws n
  · obtain ⟨name, args, waits, d, ws, n, eq⟩ := calls
    exact host name args waits d ws n eq
  have noHost : ∀ name args waits d ws n, ctl ≠ .host name args waits d ws n :=
    fun name args waits d ws n eq => calls ⟨name, args, waits, d, ws, n, eq⟩
  have prior := old st S.hmem
  rw [Strand.awaited_run S.hmode] at prior
  have filled := row_caller reach run prior running stack res
  have bottom := prior.bottom
  rw [stack] at filled bottom
  have own := dest_own (ctl := ctl) reach running res
  have here : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m₂.store := by
    intro y hy ne _ root x t typed
    have lent := StackOrder.callerAct_of_typed reach typed
    refine (row_other (r := callerRoot x) reach run running stack res hy ne (reach.2.2.1.root.trans root.symm)).trans
      (control_caller reach S hss own noHost lent ?_)
    intro _ _ d hd eq
    have read := ExitOthers.dests_readable stateRootsHeld reach running.2.1 running.2.2.1 f here d hd
    rw [eq] at read
    have id : [] = s := reach.2.2.1.root.symm.trans read
    exact ne (root.trans (id.trans (ExitOthers.strand_id running.2.2.1).symm))
  -- a control that writes nothing on the way keeps what the row left
  have kept : (∀ r, ctl ≠ .ret r) → ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t →
      RootKept.Same (callerRoot x) u m₂.store := fun other x t typed =>
    control_caller reach S hss own noHost (StackOrder.callerAct_of_typed reach typed) fun r eq => (other r eq).elim
  have stays : (∀ r, ctl ≠ .ret r) → ctl.sends = false →
      CallerKept R m₂.store (st.id = []) (f :: callers) [] := by
    intro noRet noCall
    refine ⟨bottom, fun _ top x t typed => fit_same (kept noRet x t typed) ?_, fun _ => List.cons_ne_nil _ _⟩
    refine fit_drop (E := ctl.pendingDest) (fun q hq root => ?_) (filled top x t typed)
    obtain ⟨y, rfl⟩ := own noCall q hq
    exact outer_binding reach S.hmem here (.inr ⟨_, x, rfl, StackOrder.callerAct_of_typed reach typed⟩) y root.symm
  cases ctl with
  | goto n =>
    have h2 := goto_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | scopeExit es rs n =>
    have h2 := scopeExit_out hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | create kind w v dest n =>
    have h2 := ctlCreate_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | close handle dest n =>
    obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | share o dest n =>
    have h2 := ctlShare_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | join n =>
    have h2 := join_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl rfl others
      (callerKept_head (f := f) (f' := { f with children := [] }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | joinOne dest n =>
    obtain ⟨i, _, _, _, _, h2⟩ := joinOne_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl rfl others
      (callerKept_head (f := f) (f' := { f with children := f.children.filter (· != i) }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | atomicBegin o hd n =>
    obtain ⟨_, h2⟩ := ctlAtomicBegin_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl rfl others
      (stays (fun _ h => nomatch h) rfl)
  | atomicEnd n =>
    obtain ⟨_, h2⟩ := ctlAtomicEnd_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | start entry args dest n walk =>
    obtain ⟨started, h2, id, frames, _⟩ := start_strands hss
    rw [S.hM1s] at h2
    refine set_kept (st := st) (extra := [started]) old h2 rfl (Strand.awaited_run S.hmode) (fun y hy => ?_) others
      (callerKept_head (f := f) (f' := { f with point := n, children := f.children ++ [started.id] }) rfl
        (stays (fun _ h => nomatch h) rfl))
    rw [List.mem_singleton.mp hy, frames]
    refine ⟨fun k last => ?_, fun _ root => ?_, fun _ => List.cons_ne_nil _ _⟩
    · obtain rfl := Option.some.inj last
      rfl
    · rw [id] at root
      exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) root).elim
  | call entry args dests resume =>
    have h2 := call_strands hss
    rw [S.hM1s] at h2
    refine set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ⟨fun k last => ?_, fun _ top x t typed => ?_, fun _ => List.cons_ne_nil _ _⟩
    · rw [List.getLast?_cons_cons] at last
      cases callers with
      | nil =>
        obtain rfl := Option.some.inj last
        exact bottom f rfl
      | cons g rest =>
        refine bottom k ?_
        rw [List.getLast?_cons_cons] at last ⊢
        exact last
    · exact fit_same (kept (fun _ h => nomatch h) x t typed)
        (by simpa only [Control.pendingDest, List.flatMap_cons, List.nil_append] using filled top x t typed)
  | tail entry args rel =>
    have h2 := tail_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f)
        (f' := { point := entry, act := (f.origin, (M1.counts f.origin).acts), dests := f.dests, origin := f.origin })
        rfl (stays (fun _ h => nomatch h) rfl))
  | ret r =>
    cases callers with
    | nil =>
      -- the root context's last return leaves its strand as it is
      have root : st.id = [] → m₂.strands = M1.strands := by
        intro top
        simp only [applyControl, top, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hss
        split at hss
        · cases hss
        · cases hss
          exact Machine.emit_strands _ _ _
      have left : m₂.strands = M1.strands → CallerFit R m₂ := by
        intro h2
        rw [S.hM1s] at h2
        intro y hy
        rw [h2] at hy
        by_cases same : y.id = st.id
        · rw [strand_eq_of_id reach hy S.hmem same, stack, Strand.awaited_run S.hmode]
          have none_ : f.dests = [] := bottom f rfl
          refine ⟨bottom, fun _ top x t typed => fit_same ?_
            (by simpa only [Control.pendingDest, List.nil_append] using filled top x t typed),
            fun _ => List.cons_ne_nil _ _⟩
          exact control_caller reach S hss own noHost (StackOrder.callerAct_of_typed reach typed)
            fun _ _ d hd => by rw [none_] at hd; cases hd
        · exact callerKept_same (others y hy same) (old y hy)
      by_cases top : st.id = []
      · exact left (root top)
      rcases ret_strands hss with h2 | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, eq, _⟩
      · exact left h2
      · rw [S.hM1s] at h2
        exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others (callerKept_nil _ _ top)
      · rw [S.hM1s] at h2
        exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others (callerKept_nil _ _ top)
      · cases eq
    | cons g rest =>
      obtain ⟨y, wrote, eq, _⟩ := applyControl_ret_cons hss
      have h2 := congrArg Machine.strands eq
      rw [setStrand_strands, writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        S.hM1s] at h2
      refine set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others ⟨fun k last => ?_, fun _ top x t typed => ?_, fun _ => List.cons_ne_nil _ _⟩
      · refine bottom k ?_
        rw [List.getLast?_cons_cons]
        exact last
      · have lent := StackOrder.callerAct_of_typed reach typed
        refine return_root reach run from_ running stack res S hss
          (outer_binding reach S.hmem here (.inr ⟨_, x, rfl, lent⟩)) (fun _ h => nomatch h) ?_ ?_
        · rw [caller_type reach S.hmem (gs := g :: rest) (fun k hk => by rw [stack]; exact List.mem_cons_of_mem _ hk) lent]
          exact typed
        · simpa only [Control.pendingDest, List.nil_append, List.flatMap_cons] using filled top x t typed
  | input dest n =>
    have h2 := ctlInput_strands hss
    rw [S.hM1s] at h2
    exact set_kept_one (st := st) old h2 rfl (Strand.awaited_run S.hmode) others
      (callerKept_head (f := f) (f' := { f with point := n }) rfl
        (stays (fun _ h => nomatch h) rfl))
  | host name args waits d ws n => exact (noHost name args waits d ws n rfl).elim
  | endExecution name args status dest =>
    have h2 := ctlEnd_strands hss
    rw [S.hM1s] at h2
    intro y hy
    rw [h2] at hy
    by_cases same : y.id = st.id
    · rw [strand_eq_of_id reach hy S.hmem same, stack, Strand.awaited_run S.hmode]
      exact stays (fun _ h => nomatch h) rfl
    · exact callerKept_same (others y hy same) (old y hy)
  | _ => exact False.elim S.rf.edge

end Rows

/-! ## Every machine of an agreed run -/

/-- A step of a strand keeps the caller's storage, if the step of a host call
and its resume do. -/
theorem step_kept (reach : R.Reached m) (run : R.AgreedRun m) (old : CallerFit R m) {s : StrandId}
    {m' m₂ : Machine P} {e : List Effect} (step : stepBy R.code R.env m s = some m')
    (goes : R.Goes m (.strand s) m')
    (after : R.Edge m (.strand s) m') (hss : stepStrand R.code R.env m s = .next m₂ e)
    (later : m₂.statementsLive)
    (call : ∀ st f callers store evs name args waits d ws n, R.StepFrom m s st m' →
      R.Running m s st f → st.frames = f :: callers →
      R.result m st f = .ok store evs (.host name args waits d ws n) → CallerFit R m₂)
    (resume : ∀ st, R.StepFrom m s st m' → st.pending = [] → st.atHost → CallerFit R m₂) : CallerFit R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem
  have still : ∀ {st' : Strand P}, m₂.strands = setL m.strands st' → st'.id = st.id → st'.awaited = st.awaited →
      (∀ y ∈ m.strands, y.frames ≠ [] → y.id = [] → ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t →
        RootKept.Same (callerRoot x) m.store m₂.store) →
      (CallerKept R m₂.store (st.id = []) st.frames st.awaited →
        CallerKept R m₂.store (st.id = []) st'.frames st.awaited) →
      CallerFit R m₂ := fun strands id awaits same own =>
    set_lent_one (st := st) old strands id (fun y hy _ => same y hy)
      (by rw [awaits]; exact own (callerKept_same (same st mem) (old st mem)))
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    obtain ⟨⟨st', strands, id, frames, _, mode, _⟩, _⟩ := pending_states reach hend hs hp hss later
    refine still strands id (Strand.awaited_mode mode) (fun y hy far root x t typed => ?_) (by rw [frames]; exact fun h => h)
    refine pending_caller reach hend hs hp hss (StackOrder.callerAct_of_typed reach typed) ?_
    by_cases eq : y.id = st.id
    · rw [← strand_eq_of_id reach hy mem eq]
      exact .inl far
    · exact .inr fun none_ => eq (by rw [root, ExitOthers.strand_id hs, none_])
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, d, ws, v, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have running : R.Running m s st f :=
          ⟨⟨reach.2.2.1, reach.2.2.1.still step hs hp hmode hfr⟩, hend, hs, hp, hmode, callers, hfr⟩
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, pendingWindows, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
          have S : Hold.RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨mem, hfr, hmode, shape.redirect, hp, rf,
              fun a x hpr => row_roots reach (hold_inv reach) running res rf hfr hpr, hM1s, hM1t, hM1c⟩
          have from_ : R.StepFrom m s st m' := ⟨reach, run.agree, hs, step, run.share, run, after, goes⟩
          refine control_kept reach run old from_ running hfr res S hss ?_
          rintro name args waits d ws n rfl
          exact call st f callers store evs name args waits d ws n from_ running hfr res
    · obtain ⟨st', strands, id, _, _, runs, frames, _⟩ := joining_out hend hs hcomp hexh hp hmode hfr hss
      have idle : st.awaited = [] := by simp [Strand.awaited, hmode]
      refine still strands id ((Strand.awaited_run runs).trans idle.symm) (fun y hy far root x t typed => ?_) fun own => ?_
      · exact joining_outer reach hend hs hcomp hexh hp hmode hfr hjoin hss
          (.inr ⟨_, x, rfl, StackOrder.callerAct_of_typed reach typed⟩) hy far (reach.2.2.1.root.trans root.symm)
      · rw [hfr] at own
        rw [frames]
        exact callerKept_head (f := g) (f' := { g with point := next }) rfl own
    · have store := StackOrder.atomic_store hend hs hcomp hexh hp hmode hss
      obtain ⟨st', strands, id, _, cases_⟩ := atomic_out hend hs hcomp hexh hp hmode hfr hss
      have idle : st.awaited = [] := by simp [Strand.awaited, hmode]
      have awaits : st'.awaited = st.awaited := by
        rw [idle]
        rcases cases_ with ⟨_, _, _, waits, _⟩ | ⟨_, runs, _⟩
        · simp [Strand.awaited, waits]
        · exact Strand.awaited_run runs
      refine still strands id awaits (fun _ _ _ _ _ _ _ => .of_eq store) fun own => ?_
      rcases cases_ with ⟨_, frames, _⟩ | ⟨_, _, frames, _⟩
      · rw [frames]
        exact own
      · rw [hfr] at own
        rw [frames]
        exact callerKept_head (f := g) (f' := { g with point := next }) rfl own
    · exact resume st ⟨reach, run.agree, hs, step, run.share, run, after, goes⟩ hp ⟨_, _, _, _, _, hmode⟩

/-- The caller's storage at the start holds the values the caller gave it,
each of its type. -/
theorem start_kept (reach : R.Reached m) : CallerFit R (Machine.start R.code) := by
  intro y hy
  rw [List.mem_singleton.mp (show y ∈ [_] from hy)]
  refine ⟨fun k last => ?_, fun _ _ x t typed => ?_, fun _ => List.cons_ne_nil _ _⟩
  · obtain rfl := Option.some.inj last
    rfl
  · have real := StartState.realized reach.1
    have given : R.nodeOf.caller x = some t := by simpa [NodeMap.callerTy, callerRoot] using typed
    obtain ⟨v, held⟩ := real.typed x t given
    obtain ⟨t', given', fits⟩ := real.caller x v held
    obtain rfl := Option.some.inj (given.symm.trans given')
    have get : (Machine.start R.code : Machine P).store.get? ⟨callerRoot x, []⟩ = some (.owned v) :=
      Machine.start_root?_of_holds (.caller held)
    have none_ : exemptUnder ⟨callerRoot x, []⟩ [] = [] := rfl
    show holdsFitExcept R.tc _ t ⟨callerRoot x, []⟩ [] = true
    unfold holdsFitExcept
    simp only [none_, get, show ([] : List Path).contains [] = false from rfl, Bool.false_or]
    exact fits

/-- At every machine of an agreed run each binding of the entry's caller
holds a value of its type, every part filled but the places the root
context's frames write on their return and the one the outcome of its host
call goes to. -/
theorem callerFit (reach : R.Reached m) (run : R.AgreedRun m) : CallerFit R m := by
  cases run with
  | start _ _ => exact start_kept reach
  | step _ _ _ _ _ fits => exact fits.2

/-- The activation of the entry's caller exists at every machine of an agreed
run: the root context keeps a frame, and no other strand runs its origin. -/
theorem caller_live (reach : R.Reached m) (run : R.AgreedRun m) {a : ActId} (lent : CallerAct R a) :
    a ∈ m.store.acts := by
  induction run with
  | start _ _ =>
    obtain ⟨rfl, _⟩ := lent
    show (([], 0) : ActId) ∈ (Code.entryStart (P := P) R.code).acts
    unfold EntryStart.acts
    cases (Code.entryStart (P := P) R.code).caller.isEmpty <;> simp
  | @step u v src before goes _ _ _ ih =>
    have here := reaches_of_agreed before
    have was := reach.before here goes
    have old := ih was
    have root : R.order.home [] = [] := here.root
    have framed : ∀ y ∈ u.strands, y.id = [] → y.frames ≠ [] := fun y mem => (callerFit was before y mem).framed
    cases here.steps goes with
    | shift sh =>
      rcases sh.acts a old with there | ⟨eq, gone⟩
      · exact there
      · have none_ : sh.f.origin = [] := congrArg Prod.fst (eq.symm.trans lent.1)
        have home := gone.home
        rw [none_, root] at home
        exact (gone.member (none_.trans home)).elim
    | honest step =>
      by_cases host : src = .terminate
      · subst host
        obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
        rw [store]
        exact old
      obtain ⟨x, y, found, moved⟩ := (StrandOrigins.moved here.inv here.everyone step).resolve_left host
      have mem : x ∈ u.strands := List.mem_of_find?_eq_some found
      rcases moved.dropped a old with there | held | ⟨i, z, eq, there, done⟩
      · exact there
      · rcases List.mem_append.mp held with held | held
        · obtain ⟨g, hg, same⟩ := List.mem_map.mp held
          exact (StackOrder.callerAct_apart was mem hg (same ▸ lent)).elim
        · obtain ⟨first, last, queue⟩ := List.append_of_mem (StrandOrigins.mem_dropsOf held)
          have due := ExitHistory.due_at was found first.length (.drop a) last (by rw [queue]; simp)
          have own : R.order.home a.1 = x.id := due.2.1
          rw [lent.1] at own
          rcases due.1 with gone | replaced
          · exact (framed x mem (own.symm.trans root) gone).elim
          · exact (StackOrder.callerAct_not_replaced was mem (StrandOrigins.mem_dropsOf held) replaced lent).elim
      · have named : z.id = i := StepWalk.found_id there
        have none_ : i = [] := congrArg Prod.fst (eq.symm.trans lent.1)
        have mem := List.mem_of_find?_eq_some there
        exact (framed z mem (named.trans none_)
          (((reached_inv1 was.1 here).1.2.2 z mem).done done)).elim

omit [DecidableEq Ty] in
/-- A shift changes no binding of the entry's caller: the activation it may
begin or end is a member's. -/
theorem shift_caller (here : R.At m) {m' : Machine P} {s : StrandId} (sh : R.Shift m s m') (x : String) :
    RootKept.Same (callerRoot x) m.store m'.store := by
  refine sh.root fun t changes y eq => ?_
  · have none_ : t.1 = [] := congrArg Prod.fst (Root.binding.inj eq).1.symm
    rcases changes.2.2 with rfl | ⟨rfl, gone⟩
    · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) none_
    · have none_ : sh.f.origin = [] := none_
      have home := gone.home
      rw [none_, here.root] at home
      exact gone.member (none_.trans home)

omit [DecidableEq Ty] in
/-- A shift keeps the caller's storage. -/
theorem shift_kept (here : R.At m) (old : CallerFit R m) {m' : Machine P} {s : StrandId} (sh : R.Shift m s m') :
    CallerFit R m' := by
  have same := shift_caller here sh
  intro y hy
  rcases sh.mem hy with rfl | ⟨mem, _⟩
  · have kept := old sh.st (List.mem_of_find?_eq_some sh.found)
    rw [Strand.awaited_run sh.mode, sh.frames] at kept
    show CallerKept R m'.store (sh.st.id = []) ({ sh.f with point := sh.pt, origin := sh.origin } :: sh.rest)
      (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin).awaited
    rw [Strand.awaited_run (show (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin).mode = .run from sh.mode)]
    exact callerKept_same (fun _ _ x _ _ => same x)
      (callerKept_head (f := sh.f) (f' := { sh.f with point := sh.pt, origin := sh.origin }) rfl kept)
  · exact callerKept_same (fun _ _ x _ _ => same x) (old y mem)

/-- A step keeps the caller's storage, if the steps of a host call do: the
call, the host's production of its outcome and the resume. -/
theorem steps_kept (reach : R.Reached m) {m' : Machine P} {src : StepSource} (after : R.Edge m src m') (run : R.AgreedRun m)
    (goes : R.Goes m src m')
    (call : ∀ s st f callers store evs name args waits d ws n, R.StepFrom m s st m' →
      R.Running m s st f → st.frames = f :: callers →
      R.result m st f = .ok store evs (.host name args waits d ws n) → CallerFit R m')
    (resume : ∀ s st, R.StepFrom m s st m' → st.pending = [] → st.atHost → CallerFit R m')
    (produce : ∀ s, src = .host s → CallerFit R m') : CallerFit R m' := by
  have carry : ∀ {x y : Machine P}, y.strands = x.strands → y.store = x.store →
      CallerFit R x → CallerFit R y := by
    intro x y hs ht all z hz
    rw [hs] at hz
    rw [ht]
    exact all z hz
  cases reach.2.2.1.steps goes with
  | shift sh => exact shift_kept reach.2.2.1 (callerFit reach run) sh
  | honest step =>
  cases src with
  | strand s =>
    have taken : stepBy R.code R.env m s = some m' := step
    obtain ⟨u, e, hu⟩ := stepBy_next taken
    have eq : m' = commit u e := by
      have next := taken
      unfold stepBy at next
      simp only [hu] at next
      split at next
      · exact (Option.some.inj next).symm
      · cases next
    have back : CallerFit R m' → CallerFit R u := fun fit => by
      rw [eq] at fit
      exact carry (x := commit u e) rfl rfl fit
    have now := step_kept reach run (callerFit reach run) taken goes after hu
      (by rw [eq] at after; exact after.live)
      (fun st f callers store evs name args waits d ws n from_ running stack res =>
        back (call s st f callers store evs name args waits d ws n from_ running stack res))
      fun st from_ owes waits => back (resume s st from_ owes waits)
    rw [eq]
    exact carry (x := u) rfl rfl now
  | host s => exact produce s rfl
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, ht, _⟩ := stepAt_terminate step
    exact carry hs ht (callerFit reach run)

end ReturnPlaces
end Kernel
