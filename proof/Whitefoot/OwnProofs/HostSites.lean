module

public import Whitefoot.OwnProofs.CallerShaped
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.HostWrites
public import Whitefoot.OwnProofs.OpenStateRootTyped
public import Whitefoot.OwnProofs.SavedKeys
public import Whitefoot.OwnProofs.StepSharesReturns
public import Whitefoot.OwnProofs.UpdateReturn
public import Whitefoot.OwnProofs.RowAgrees
public import Whitefoot.OwnProofs.CallSteps

/-!
# The places a host call writes take their values where its row ends (#1876)

`HostWrites.lean` writes values one after the other into a stack of frames that
agrees with the machine but at the place of the outcome (`Level`), at places
that take them (`Lands`). This file gives both for the frames of a row that ends
in a host call, in the store the row leaves: the calling frame at the state its
node leaves (`level_row`), each place the host function's row lets the host
write (`lands_write`), and the place the outcome goes to (`lands_dest`). The
values the environment gives have the types of those places (`given`).

The calling frame names no reference strictly inside a place the host writes by
what the call checked (`HostCall.written_clear`). A frame that waits below names
none either: such a place is under one the calling frame's row writes, or in a
root no frame below it names (`source_apart`), and what a frame waits for keeps
its references from every place the frame above it writes.
-/

@[expose] public section


namespace Kernel
namespace HostSites

open HostPlaces HostWrites RowKept WaitingWrites WaitingKept

/-! ## Lists -/

theorem suffix_of {α : Type} : ∀ {xs : List α} {x g : α}, g ∈ xs → ∃ above rest, (above :: g :: rest) <:+ (x :: xs)
  | [], _, _, mem => by cases mem
  | y :: ys, x, g, mem => by
    rcases List.mem_cons.mp mem with same | mem
    · exact ⟨x, ys, by rw [same]; exact List.suffix_refl _⟩
    · obtain ⟨above, rest, suf⟩ := suffix_of (x := y) mem
      exact ⟨above, rest, suf.trans (List.suffix_cons x _)⟩

theorem low_of {α : Type} {x above g : α} {xs rest : List α} (suf : (above :: g :: rest) <:+ (x :: xs)) :
    (g :: rest) <:+ xs := by
  rcases List.suffix_cons_iff.mp suf with eq | suf
  · rw [(List.cons.inj eq).2]
    exact List.suffix_refl _
  · exact (List.suffix_cons above _).trans suf

theorem typed_pairs {Ty : Type} : ∀ (ts : List (Place × Option Ty)), (∀ y ∈ ts, ∃ t, y.2 = some t) →
    ∃ ps : List (Place × Ty), ts = ps.map fun p => (p.1, some p.2)
  | [], _ => ⟨[], rfl⟩
  | y :: ts, all => by
    obtain ⟨t, ty⟩ := all y List.mem_cons_self
    obtain ⟨ps, eq⟩ := typed_pairs ts fun x hx => all x (List.mem_cons_of_mem _ hx)
    refine ⟨(y.1, t) :: ps, ?_⟩
    rw [List.map_cons, ← eq, ← ty]

theorem gives_of {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} : ∀ (ps : List (Place × Ty)) (vs : List Held),
    (∀ x ∈ (ps.map fun p => (p.1, some p.2)).zip vs, ∃ t w, x.1.2 = some t ∧ x.2 = .owned w ∧ fitsTy tc t w = true) →
      Gives tc ps ((ps.map Prod.fst).zip vs)
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | (q, t) :: ps, v :: vs, all => by
    simp only [List.map_cons, List.zip_cons_cons] at all ⊢
    obtain ⟨t', w, type, value, fit⟩ := all _ List.mem_cons_self
    obtain rfl : t = t' := Option.some.inj type
    exact ⟨rfl, ⟨w, value, fit⟩, gives_of ps vs fun x hx => all x (List.mem_cons_of_mem _ hx)⟩

/-! ## What a frame's agreement rests on -/

section Facts
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

theorem facts_of (reach : R.Reached m) {fs : List (Frame P)}
    (order : fs.Pairwise fun f g => R.order.rank g.act < R.order.rank f.act)
    {g : Frame P} (here : g ∈ fs) {fn r : Nat} {b : Body Ty} {a : AState Ty} (point : R.nodeOf g.point = some (fn, r))
    (body : R.prog[fn]? = some b) {v : Valuation} {u : Store} {G : TargetMap}
    (own : ∀ x ∈ a.live, ∃ t, b.decl? x = some (t, .own))
    (paths : ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved)
    (names : ReferenceNames.Names u g.act b)
    (shared : targetsShared R.tc v u (R.rootTy fs u) b g.act G a = true)
    (keys : keysShared R.tc v u (R.rootTy fs u) b g.act G a) :
    UpdateReturn.Facts R.tc v u (R.rootTy fs u) b g.act a where
  own := own
  machine x special live := by
    obtain ⟨t, decl⟩ := own x live
    have no := Creation.declared_name reach.1.2.2.2.2.2.2.2.2.1 body decl
    rw [special] at no
    cases no
  declared x t decl := by
    have found := StackOrder.find_frame order g here
    simp [SeqRun.rootTy, stackRootTy, found, point, body, decl]
  resolved z hz l hl := (paths z hz l hl).1
  named x p ks held := (names x p.root ⟨_, [p], held, rfl, .inl (.inl ⟨p, List.mem_singleton_self _, rfl⟩)⟩).read
  binders := fun _ mem => .inl (Guards.binder_ref reach.1.2.2.2.1 body mem)
  stands z mem valid := by
    rcases RowShares.witness_of_shared shared mem valid with ⟨held, root, inside, ref⟩ | ⟨w, hw⟩
    · exact .inr ⟨G, held, root, inside, ref, (keys z mem valid held root).2 inside ref⟩
    · exact .inl ⟨w, hw.1⟩

end Facts

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The frames of a row, the running one at the state its node leaves. -/
abbrev rowFrames (d : RowDone C P Ty) (callers : List (Frame P)) : Frames P Ty where
  f := d.f
  callers := callers
  b := d.b
  a := d.output
  v := d.R.val d.m
  objects := d.st.holding
  types := d.R.StateNamed d.m
  top := d.st.id = []

variable {d : RowDone C P Ty} {callers : List (Frame P)} {dest q : Place} {writes : List Place}

/-! ## The node -/

theorem quiet (h : HostCall d dest writes) : d.node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  unfold Node.beginsAtomic at begins
  obtain ⟨e, he, is⟩ := List.any_eq_true.mp begins
  have last := h.last
  have callee := h.callee
  cases e with
  | atomicBegin x p guard =>
    rw [d.toRowRun.atomic_only he] at last
    have last : Ev.atomicBegin x p guard = h.e := by simpa using last
    rw [← last] at callee
    simp [Ev.callee] at callee
  | _ => simp at is

theorem formed (d : RowDone C P Ty) : nodeFormed d.context d.input d.node.evs = true :=
  Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode

theorem row_at (d : RowDone C P Ty) :
    SharesKept.At d.R d.m d.st d.f d.store d.events d.ctl d.fn d.j d.b d.node d.input d.output := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of d.reached d.running d.ran
  have point := at'.point
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have body := at'.body
  rw [d.body] at body
  obtain rfl := Option.some.inj body
  have node' := at'.atNode
  rw [d.atNode] at node'
  obtain rfl := Option.some.inj node'
  have state := at'.state
  rw [d.state] at state
  obtain rfl := Option.some.inj state
  have left := at'.left
  rw [d.out] at left
  obtain rfl := Option.some.inj left
  exact at'

theorem types (h : HostCall d dest writes) : d.R.rootTy d.st.frames d.store = startTy d.toRowContext.toInput :=
  RowShares.boundary_types d.toRowContext.toInput (quiet h) d.finalBoundary

theorem strand (d : RowDone C P Ty) : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1

theorem nodup (d : RowDone C P Ty) : (d.store.roots.map (·.1)).Nodup := SharesKept.roots_nodup d.reached d.ran

/-- The state in which the calling frame goes on, and what the edge to it keeps. -/
theorem onward (d : RowDone C P Ty) {n : P} (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node n) :
    ∃ k a, d.R.nodeOf n = some (d.fn, k) ∧ (k ∈ d.node.succ ∨ d.node.back = some k) ∧
      d.R.stateAt d.fn k = some a ∧ Joins.Transfer k (d.output.atHeader k (reboundAt d.b k)) a := by
  obtain ⟨k, next, takes⟩ := goes
  have edge := RowControl.edge_cases takes
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have inside := ExitHistory.edge_lt (R := d.R) d.reached.1.2.1 d.body d.atNode edge
  have state := Realized.stateAt_of (R := d.R) d.body (pass.atNode inside).before
  have left := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at left
  exact ⟨k, _, next, edge, state,
    Joins.edge_transfer pass d.reached.1.2.1 d.body d.atNode edge left (Realized.ins_of_stateAt d.body state)⟩

theorem goes (_h : HostCall d dest writes) {name : String} {args : List Owned} {waits : Bool} {n : P}
    (ctl : d.ctl = .host name args waits dest writes n) : Strands.EdgeTo d.R.nodeOf d.fn d.node n := by
  have edge := RowControl.control_edge d
  rw [ctl] at edge
  exact edge.2

/-- A binding live in a state is declared to own its value. -/
theorem state_own {R : SeqRun C P Ty} {m : Machine P} (reach : R.Reached m) {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) {x : String} (live : x ∈ a.live) :
    ∃ t, b.decl? x = some (t, .own) := by
  have ins := Realized.ins_of_stateAt body state
  have formed := Creation.formed_at reach.1.2.1 body ins
    (List.getElem?_eq_getElem (TargetIdentities.analysis_input ins).1)
  simp only [nodeFormed, Bool.and_eq_true] at formed
  have own : b.isOwn x = true := List.all_eq_true.mp formed.2 x live
  cases decl : b.decl? x with
  | none => simp [Body.isOwn, decl] at own
  | some pr =>
    obtain ⟨t, mode⟩ := pr
    cases mode with
    | ref => simp [Body.isOwn, decl] at own
    | own => exact ⟨t, rfl⟩

/-- So is one live where the row of a host call ends: it is live where the
call goes on. -/
theorem live_own (h : HostCall d dest writes) {x : String} (live : x ∈ d.output.live) :
    ∃ t, d.b.decl? x = some (t, .own) := by
  obtain ⟨_, _, _, _, ctl⟩ := h.control
  obtain ⟨k, a, _, _, state, tr⟩ := onward d (goes h ctl)
  exact state_own d.reached d.body state ((tr.live x).mp live)

section Stack
variable (stack : d.st.frames = d.f :: callers) (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
  (h : HostCall d dest writes)

include stack in
theorem stack_order : (d.f :: callers).Pairwise fun f g => d.R.order.rank g.act < d.R.order.rank f.act := by
  have order := (order_of d.reached d.running.2.1 d.running.2.2.1).acts
  rw [stack] at order
  exact order.imp And.right

include stack h in
theorem all_types : d.R.rootTy (d.f :: callers) d.store = startTy d.toRowContext.toInput := by
  rw [← stack]
  exact types h

include stack h in
theorem after : SharesKept.After d.R d.m d.st d.f callers d.store d.b d.node d.output :=
  SharesKept.after_row d.reached d.history d.running stack d.ran (row_at d) fun begins => by
    rw [quiet h] at begins
    cases begins

include stack below in
/-- A frame that waits below the calling one, at the state it resumes in. -/
theorem caller {above g : Frame P} {rest : List (Frame P)} (suf : (above :: g :: rest) <:+ (d.f :: callers))
    {fn r : Nat} {b : Body Ty} {a : AState Ty} (point : d.R.nodeOf g.point = some (fn, r))
    (body : d.R.prog[fn]? = some b) (state : d.R.stateAt fn r = some a) :
    Here d callers above g rest fn r b a ∧
      ∃ L, frameAgrees d.R.lent d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext.toInput) b g.act L [] a = true := by
  obtain ⟨_, _, _, _, here, _, agree⟩ := UpdateReturn.callers_here stack below (by rw [stack]; exact suf)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := UpdateReturn.same_node here point body state
  exact ⟨here, agree⟩

include stack in
theorem names_low {g : Frame P} (mem : g ∈ callers) {fn r : Nat} {b : Body Ty}
    (point : d.R.nodeOf g.point = some (fn, r)) (body : d.R.prog[fn]? = some b) :
    ReferenceNames.Names d.store g.act b := by
  obtain ⟨above, rest, suf⟩ := suffix_of (x := d.f) mem
  rw [← stack] at suf
  rintro x r ⟨held, ts, root, targets, _⟩
  rcases CallScope.row_reference d.reached d.running d.ran root targets with prior | ⟨⟨n, eq⟩, _⟩
  · exact reference_name d.reached d.running ((List.suffix_cons above _).trans suf) point body prior targets
  · exact (OpenStates.lower_act d.reached (strand d) stack mem (Root.binding.inj eq).1).elim

include stack in
theorem names_top : ReferenceNames.Names d.store d.f.act d.b := by
  refine ReferenceNames.ordinary_names d.toRowWhole ?_
  rintro x r ⟨held, ts, root, targets, _⟩
  exact reference_name d.reached d.running (rest := callers) (by rw [stack]; exact List.suffix_refl _) d.point
    d.body root targets

include below in
/-- A place a frame saves for its return is in no frozen value and has a type in the frames below it. -/
theorem saved_typed {above g : Frame P} {rest : List (Frame P)} (suf : (above :: g :: rest) <:+ (d.f :: callers))
    {p : Place} (hp : p ∈ above.dests) :
    p.root.isFrozen = false ∧ ∃ t, typedAt d.R.tc d.m.store (d.R.rootTy (g :: rest) d.m.store) t p = true := by
  obtain ⟨younger, eq⟩ := suf
  obtain ⟨_, _, t, _, _, _, position⟩ := OpenStates.pending_of_suspended callers [] d.f below younger above g rest
    eq.symm p hp
  exact ⟨pending_unfrozen position, t, (Bool.and_eq_true_iff.mp position).1⟩

include stack below h in
theorem rests_row : Rests d.R (rowFrames d callers) d.store := by
  have kept := after stack h
  have types' := all_types stack h
  have paths := SharesKept.output_paths d (d.output_after.trans (Joins.passEvents_fst _ _ _).symm)
  refine { ranges := kept.ranges, nd := nodup d, facts := ?_, names := ?_, shares := ?_, keeps := fun g hg => ?_
           roots := fun above g rest suf p hp => ?_, opened := fun g hg opened o ho t named => ?_
           lent := fun x t typed => ?_
           bottom := fun k last => (ReturnPlaces.callerFit d.reached d.history d.st (strand d)).bottom k (by
             rw [stack]
             exact last) }
  · rintro g b a (⟨rfl, rfl, rfl⟩ | ⟨mem, fn, r, point, body, state⟩)
    · obtain ⟨G, shared⟩ := kept.frame (quiet h)
      rw [stack] at shared
      exact facts_of d.reached (stack_order stack) List.mem_cons_self d.point d.body
        (fun _ live => live_own h live) paths (names_top stack) shared.1 shared.2.1
    · obtain ⟨above, rest, suf⟩ := suffix_of (x := d.f) mem
      obtain ⟨here, _⟩ := caller stack below suf point body state
      obtain ⟨fn', r', b', a', G, point', body', state', shared⟩ := kept.keeps g mem
      obtain ⟨rfl, rfl, rfl, rfl⟩ := UpdateReturn.same_node here point' body' state'
      rw [stack] at shared
      exact facts_of d.reached (stack_order stack) (List.mem_cons_of_mem _ mem) point body
        (fun _ live => here.live_own live)
        (state_paths d.reached body state) (names_low stack mem point body) shared.1 shared.2.1
  · rintro g b a (⟨rfl, rfl, rfl⟩ | ⟨mem, fn, r, point, body, state⟩)
    · exact names_top stack
    · exact names_low stack mem point body
  · obtain ⟨G, shared⟩ := kept.frame (quiet h)
    rw [stack] at shared
    exact ⟨G, shared⟩
  · have keeps := kept.keeps g hg
    rw [stack] at keeps
    exact keeps
  · obtain ⟨_, t, typed⟩ := saved_typed below suf hp
    have low := low_of suf
    show d.R.rootTy (d.f :: callers) d.store p.root = d.R.rootTy (g :: rest) d.store p.root
    rw [types', UpdateReturn.row_types stack fun x hx => low.subset hx]
    exact suffix_root d.reached (strand d) (by rw [stack]; exact low.trans (List.suffix_cons _ _)) typed
  · show d.R.rootTy (d.f :: callers) d.store (.state o) = some t
    have hg : g ∈ d.st.frames := by rw [stack]; exact hg
    obtain ⟨younger, older, split⟩ := List.append_of_mem hg
    rw [types']
    exact OpenStates.state_type d.reached (strand d) ((Hold.hold_inv d.reached).sh d.st (strand d))
      (fun _ hk => hk) hg split opened ho named
  · exact (ReturnPlaces.caller_type d.reached (strand d) (gs := d.f :: callers) (fun k hk => by rw [stack]; exact hk)
      (StackOrder.callerAct_of_typed d.reached typed) d.store x).trans typed

theorem pending (h : HostCall d dest writes) : d.ctl.pendingDest = [dest] := by
  obtain ⟨_, _, _, _, ctl⟩ := h.control
  rw [ctl]
  rfl

include stack h in
theorem top_row : frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) d.store (RowControl.rowMachine d).trace
    (d.R.rootTy (d.f :: callers) d.store) d.b d.f.act [dest] [] d.output = true := by
  have top := RowControl.after_row d rowEventsAgreeShared
  obtain ⟨_, _, _, _, ctl⟩ := h.control
  rw [ctl, stack] at top
  exact top

include stack below h in
theorem low_row : (d.R.valuedAt d.m).SuspendedAgree (RowControl.rowMachine d) (d.f :: callers) [dest] d.f callers := by
  have low := RowControl.waits_after_row d stack below
  rw [pending h, stack] at low
  exact low

include stack below h in
/-- Every frame agrees with the store and the trace the row leaves, but at the
place the outcome goes to. -/
theorem level_row : Level d.R (rowFrames d callers) (RowControl.rowMachine d) [dest] := by
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  have fits := OpenStates.row_fit d.reached d.history d.history.fits d.running stack d.ran
  rw [pending h, stack] at fits
  have kept := ReturnPlaces.callerFit d.reached d.history d.st (strand d)
  rw [Strand.awaited_run d.running.2.2.2.2.1] at kept
  refine { record := (Machine.afterRow_record _ _ _ _).trans (ExitHistory.recording d.reached)
           recorded := fun r w ts root targets => ?_, rests := by rw [store]; exact rests_row stack below h
           top := by rw [store]; exact top_row stack h
           low := low_row stack below h, fits := by rw [store]; exact fits
           lent := fun top x t typed => ?_ }
  · rw [store] at root
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran r w ts root targets
    exact ⟨i, last⟩
  · have fit := ReturnPlaces.row_caller d.reached d.history kept d.running stack d.ran top x t typed
    rw [pending h, stack] at fit
    rw [store]
    exact fit

/-! ## The place a value goes to -/

include stack below in
/-- No place the calling frame may write is a constant. -/
theorem fixed {live : List String}
    (src : UpdateReturn.Source d.b d.f.act live (StateHeld.Opened d.R d.f) d.m.store q) :
    ∀ c, q.root ≠ .constant c := by
  intro c root
  rcases src with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root', _⟩ | ⟨o, root', _⟩
  · have whole := d.reached.stack d.running.2.1 d.running.2.2.1
    rw [stack] at whole
    exact writesNotConstant callers [] d.f _ below whole d.fn d.j d.b d.point d.body z
      (WriteSource.entry_place he cat hz) c ((ov_covers_iff.mp cover).1.symm.trans root)
  · rw [root] at root'
    cases root'
  · rw [root] at root'
    cases root'

theorem top_parts (d : RowDone C P Ty) :
    rowsApartHeld d.m.store d.b d.f.act = true ∧ heldWellFormed d.m.store d.f.act = true := by
  have agree := d.agrees
  unfold frameAgrees at agree
  simp only [Bool.and_eq_true] at agree
  exact ⟨agree.1.2.1.1, agree.1.2.2⟩

include stack in
/-- The calling frame bears a write at a place it may write. -/
theorem top_site {ty : Ty} (src : UpdateReturn.Source d.b d.f.act d.output.live (StateHeld.Opened d.R d.f) d.m.store q)
    (nf : q.root.isFrozen = false) (typed : typedAt d.R.tc d.store (d.R.rootTy (d.f :: callers) d.store) ty q = true)
    (clear : ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      w.selectsInside q = false)
    (keys : ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      ∀ o ∈ w.selectors, q.covers o = false) : UpdateReturn.Site d.store d.b d.f.act d.output q := by
  obtain ⟨apart, wf⟩ := top_parts d
  have suf : (d.f :: callers) <:+ d.st.frames := by rw [stack]; exact List.suffix_refl _
  refine { dead := ?_, entries := ?_, clear, keys }
  · intro x out root
    rcases src with ⟨e, _, _, z, hz, cover⟩ | ⟨x', root', live⟩ | ⟨o, root', _⟩
    · cases held : d.m.store.root? (.binding d.f.act (entryName e.path.param)) with
      | none =>
        rw [held, heldRowPlaces_none] at hz
        cases hz
      | some w =>
        rw [held] at hz
        obtain ⟨t, ht, rfl⟩ := heldRowPlaces_target hz
        exact ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 _ held t ht x
          ((ov_covers_iff.mp cover).1.symm.trans root)
    · obtain ⟨_, rfl⟩ := Root.binding.inj (root.symm.trans root')
      refine out (live ?_)
      obtain ⟨u, declared, _⟩ := typed_binding root typed
      rw [root] at declared
      have decl := StackOrder.own_declared (stack_order stack) List.mem_cons_self declared d.point d.body
      simp [Body.isOwn, decl]
    · rw [root] at root'
      cases root'
  · intro x row w root z hz
    have root := (KeySetCalls.entries_same d x).symm.trans root
    rcases src with ⟨e, he, cat, t, ht, cover⟩ | ⟨x', root', _⟩ | ⟨o, root', opened⟩
    · exact EntriesTyped.entry_protected apart wf row root hz he cat ht cover nf
    · exact EntriesTyped.protect_apart fun same =>
        ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 x root z hz x' (same.symm.trans root')
    · by_cases same : q.root = z.root
      · obtain ⟨ts, ht, mem⟩ := targets_mem hz
        obtain ⟨j, _, last, _⟩ := ExitHistory.recordedAt d.reached _ w ts root ht
        obtain ⟨u, hu, other⟩ := named_open d.reached d.running suf (o := o)
          (.inl ⟨x, j, ts, w.support, last, .inl (.inl ⟨z, mem, same.symm.trans root'⟩)⟩)
        have order := (order_of d.reached d.running.2.1 d.running.2.2.1).opened
        rw [stack] at order
        exact ((List.pairwise_cons.mp order).1 u hu opened other).elim
      · exact EntriesTyped.protect_apart same

/-- What each frame that waits below names after the row lies off place `q`. -/
def LowClear (d : RowDone C P Ty) (callers : List (Frame P)) (q : Place) : Prop :=
  ∀ {above g : Frame P} {rest : List (Frame P)} {fn r : Nat} {b : Body Ty} {a : AState Ty},
    Here d callers above g rest fn r b a → ∀ z ∈ a.holders, z.invalid = none →
      ∀ w, d.store.root? (.binding g.act z.name) = some w →
        w.selectsInside q = false ∧ ∀ o ∈ w.selectors, q.covers o = false

include stack below h in
/-- A place the calling frame may write takes a value of its type where no
frame still names a part of it. -/
theorem lands_of {ty : Ty} (src : UpdateReturn.Source d.b d.f.act d.output.live (StateHeld.Opened d.R d.f) d.m.store q)
    (position : pendingPosition d.R.tc d.store (d.R.rootTy (d.f :: callers) d.store) ty q = true)
    (clear : ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      w.selectsInside q = false)
    (keys : ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      ∀ o ∈ w.selectors, q.covers o = false)
    (low : LowClear d callers q) : Lands d.R (rowFrames d callers) d.store q ty := by
  have typed := (Bool.and_eq_true_iff.mp position).1
  have fixed := fixed stack below src
  have place : ∀ {above g : Frame P} {rest : List (Frame P)}, (above :: g :: rest) <:+ (d.f :: callers) →
      WaitingWrites.Apart d.R d.m id above (g :: rest) q := fun suf =>
    UpdateReturn.apart_below stack below (fun waits w hw => (waits.allows w hw).1) callers d.f
      (by rw [stack]; exact List.suffix_refl _) (HostPlaces.source_apart d stack src) suf
  refine { fixed, position, site := ?_, aside := fun above g rest suf p hp => ?_ }
  · rintro g b a (⟨rfl, rfl, rfl⟩ | ⟨mem, fn, r, point, body, state⟩)
    · exact top_site stack src (pending_unfrozen position) typed clear keys
    · obtain ⟨above, rest, suf⟩ := suffix_of (x := d.f) mem
      obtain ⟨here, L, agree⟩ := caller stack below suf point body state
      have parts : rowsApartHeld d.m.store b g.act = true ∧ heldWellFormed d.m.store g.act = true := by
        unfold frameAgrees at agree
        simp only [Bool.and_eq_true] at agree
        exact ⟨agree.1.2.1.1, agree.1.2.2⟩
      exact { dead := fun x out => dead_apart here.waits (place suf) out
              entries := fun x row w root z hz => entry_protects d.reached d.running here.suf here.order here.waits
                (place suf) (pending_unfrozen position) parts.1 parts.2 row
                ((here.machine _ (Creation.entry_machine x)).symm.trans root) hz
              clear := fun z hz valid w root => (low here z hz valid w root).1
              keys := fun z hz valid w root => (low here z hz valid w root).2 }
  · obtain ⟨unfrozen, t, saved⟩ := saved_typed below suf hp
    have suf' : (above :: g :: rest) <:+ d.st.frames := by rw [stack]; exact suf
    obtain ⟨_, _, _, _, here, _⟩ := UpdateReturn.callers_here stack below suf'
    refine UpdateReturn.saved_aside here (place suf) hp unfrozen saved fixed (s := d.store) fun _ => ?_
    rw [← all_types stack h]
    exact typed

end Stack

/-! ## The key sets still held -/

section Keys
variable (stack : d.st.frames = d.f :: callers) (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
  (h : HostCall d dest writes)

include stack h in
theorem top_live : ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
    ∀ o ∈ w.selectors, EntryKeys.Backed d.store o := by
  intro z hz valid w root o ho
  obtain ⟨w', _, root', _, _, _, _, fits⟩ := holder_of_frameAgrees (top_row stack h) hz valid
  obtain rfl := Option.some.inj (root.symm.trans root')
  unfold heldFits at fits
  split at fits
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).2).1 o ho
  · cases fits

include stack below h in
theorem low_live {above g : Frame P} {rest : List (Frame P)} {fn r : Nat} {b : Body Ty} {a : AState Ty}
    (here : Here d callers above g rest fn r b a) : ∀ z ∈ a.holders, z.invalid = none →
      ∀ w, d.store.root? (.binding g.act z.name) = some w → ∀ o ∈ w.selectors, EntryKeys.Backed d.store o := by
  intro z hz valid w root o ho
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  have live := SavedKeys.waiting_live (R := d.R.valuedAt d.m) callers [dest] d.f (low_row stack below h) g
    (here.low g List.mem_cons_self) o
    ⟨fn, r, b, a, z, w, here.waits.point, here.waits.body, here.waits.state, hz, valid, by rw [store]; exact root, ho⟩
  rw [store] at live
  exact live

include stack h in
/-- The place of the outcome covers no key set still held. -/
theorem dest_keys {o : Place} (live : EntryKeys.Backed d.store o) : dest.covers o = false := by
  have mem : dest ∈ d.ctl.pendingDest := by rw [pending h]; exact List.mem_singleton_self _
  rcases EntryKeys.dest_quiet d mem with ⟨y, eq⟩ | off
  · refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨w, value, work⟩ := UpdateReturn.selector_work live cover
    have no := UpdateReturn.hole_owned (top_row stack h) (List.mem_singleton_self dest)
      (congrArg Place.root eq) value
    rw [no] at work
    cases work
  · exact off o live

end Keys

/-! ## The places the host writes -/

section Writes
variable (stack : d.st.frames = d.f :: callers) (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
  (h : HostCall d dest writes)

include stack in
/-- A place under one of the calling frame's structural writes, or in the
frame, is under a structural write or in a root no frame below names. -/
theorem parts_apart
    (src : d.toRowRun.WrittenFrom (d.b.structuralRow d.R.tc).row (StateHeld.Opened d.R d.f) q) :
    WaitingWrites.Apart d.R d.m (parts d.R) d.f callers q := by
  have order := order_of d.reached d.running.2.1 d.running.2.2.1
  rw [stack] at order
  rcases src with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root⟩ | ⟨o, root, opened, _⟩
  · rw [KeySetCalls.entries_same d] at hz
    exact .inl (WaitingWrites.entry_writes (d := d) (view := (parts d.R)) ⟨e, he, cat, z, hz, cover⟩)
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨y, hy, _, le⟩ := foot
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le ((List.pairwise_cons.mp order.acts).1 y hy).2)
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨y, hy, other⟩ := foot
    exact (List.pairwise_cons.mp order.opened).1 y hy opened other

include stack below h in
theorem low_clear {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) :
    LowClear d callers y.1 := by
  intro above g rest fn r b a here z hz valid w root
  obtain ⟨t, v, type, value, fit, address⟩ := h.address mem
  have low := here.low g List.mem_cons_self
  cases prim : d.R.tc.primitive t with
  | true =>
    obtain ⟨fn', r', b', a', G, point', body', state', shared⟩ := (after stack h).keeps g low
    obtain ⟨rfl, rfl, rfl, rfl⟩ := UpdateReturn.same_node here point' body' state'
    have clear : w.selectsInside y.1 = false := by
      rcases (SharesKept.holder_of_frame shared hz valid).1 with ⟨x, hx, inside, _⟩ | ⟨x, known, _⟩
      · rw [Option.some.inj (root.symm.trans hx)]
        exact frozen_clear inside (RowEdit.ClosedTypes.outside (fun _ => rfl) address)
      · rw [Option.some.inj (root.symm.trans known.1)]
        exact RowEditAccess.primitive_clear address prim known.2.2.2.2.1
    refine ⟨clear, fun o ho => ?_⟩
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain ⟨u, holds, work⟩ := UpdateReturn.selector_work (low_live stack below h here z hz valid _ root o ho) cover
    obtain rfl := Option.some.inj (value.symm.trans holds)
    have work : v.releaseWork = true := work
    rw [RowOwners.primitive_quiet (RowEdits.lawful d.toRowWhole) prim fit] at work
    cases work
  | false =>
    have place : WaitingWrites.Apart d.R d.m (parts d.R) above (g :: rest) y.1 :=
      UpdateReturn.apart_below stack below (fun waits u hu => (waits.structural u hu).1) callers d.f
        (by rw [stack]; exact List.suffix_refl _) (parts_apart stack ((h.writes_from mem).2 t type prim).1)
        (by rw [← stack]; exact here.suffix)
    cases targets : w.targets with
    | none =>
      cases w with
      | owned => exact ⟨rfl, fun o ho => by cases ho⟩
      | ref => cases targets
      | range => cases targets
    | some ts =>
      have prior : d.m.store.root? (.binding g.act z.name) = some w := by
        rcases CallScope.row_reference d.reached d.running d.ran root targets with prior | ⟨⟨n, eq⟩, _⟩
        · exact prior
        · exact (OpenStates.lower_act d.reached (strand d) stack low (Root.binding.inj eq).1).elim
      rcases place with ⟨u, hu, cover⟩ | off
      · obtain ⟨inside, base, keys⟩ := here.protects hz valid prior hu
        refine ⟨inside_none (fun p hp under lt => ?_) fun p hp => ?_, fun o ho => ?_⟩
        · obtain ⟨same, pre⟩ := ov_covers_iff.mp (ov_covers_trans cover under)
          have no := inside p hp
          rw [RowEditClass.proper_of_prefix same.symm
            (Nat.lt_of_le_of_lt (ov_covers_iff.mp cover).2.length_le lt) pre] at no
          cases no
        · refine Bool.eq_false_iff.mpr fun under => ?_
          have no := base p hp
          rw [ov_covers_trans cover under] at no
          cases no
        · refine Bool.eq_false_iff.mpr fun under => ?_
          have no := keys o ho
          rw [ov_covers_trans cover under] at no
          cases no
      · have foot := fun {r : Root} sel => holder_foot d.reached d.running here.suf here.waits.point here.waits.body
          here.waits.state hz valid prior targets (r := r) sel
        refine ⟨inside_none (fun p hp under _ => ?_) fun p hp => ?_, fun o ho => ?_⟩
        · rw [targets] at hp
          exact off (foot (.inl (.inl ⟨p, hp, (ov_covers_iff.mp under).1⟩)))
        · refine Bool.eq_false_iff.mpr fun under => ?_
          exact off (foot (.inl (.inr ⟨p, hp, (ov_covers_iff.mp under).1⟩)))
        · refine Bool.eq_false_iff.mpr fun under => ?_
          exact off (foot (.inr ⟨o, ho, (ov_covers_iff.mp under).1⟩))

include stack h in
/-- A place the host writes, apart from the place of the outcome, is among its
storage's filled slots. -/
theorem filled {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs)
    (apart : dest.overlaps y.1 = false) :
    slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) y.1 = true := by
  obtain ⟨t, v, type, value, fit, address⟩ := h.address mem
  have free : ∀ p ∈ d.ctl.pendingDest, p.covers y.1 = false := by
    intro p hp
    rw [pending h, List.mem_singleton] at hp
    rw [hp]
    refine Bool.eq_false_iff.mpr fun cover => ?_
    simp [Place.overlaps, cover] at apart
  have occ : ∃ w, d.store.get? y.1 = some (.owned w) := ⟨v, value⟩
  obtain ⟨src, live⟩ := (h.writes_from mem).1
  have fixed : ∀ c, y.1.root ≠ .constant c := by
    intro c root
    rcases src with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root'⟩ | ⟨o, root', _⟩
    · have all := d.history.agree.2 d.running.2.1 _ _ d.running.2.2.1
      rw [Strand.awaited_run d.running.2.2.2.2.1, d.running.2.2.2.1, stack] at all
      have whole := d.reached.stack d.running.2.1 d.running.2.2.1
      rw [stack] at whole
      rw [KeySetCalls.entries_same d] at hz
      exact writesNotConstant callers [] d.f _ all.2 whole d.fn d.j d.b d.point d.body z
        (WriteSource.entry_place he cat hz) c ((ov_covers_iff.mp cover).1.symm.trans root)
    · rw [root] at root'
      cases root'
    · rw [root] at root'
      cases root'
  rcases src with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root⟩ | ⟨o, root, _, unnamed⟩
  · rw [KeySetCalls.entries_same d] at hz
    have rows : rowsOnRefParams d.R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
    obtain ⟨T, decl⟩ := rowParameter rows (List.mem_of_getElem? d.body) he
    have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
    cases hr : d.m.store.root? (.binding d.f.act (entryName e.path.param)) with
    | none =>
      rw [hr, heldRowPlaces_none] at hz
      cases hz
    | some w =>
      rw [hr] at hz
      obtain ⟨E, hE, eq⟩ := heldRowPlaces_target hz
      have target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)) := by
        simpa [heldTargets, hr] using hE
      have under : E.covers y.1 = true := ov_covers_trans (by rw [eq]; exact ov_covers_below E _) cover
      have hole : E ∈ rowHoles d.m.store d.b d.f.act [] := by
        unfold rowHoles
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e.path.param, T, .ref), decl, ?_⟩
        simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact target
      by_cases same : E = y.1
      · rw [← same, EntryOccupancy.occupancy_kept d.toRowContext.toInput d.finalBoundary hole]
        exact d.entrySlot d.history.agree (d.entryValue decl inRow target) (fun _ root => d.entryHolds target root)
          (WriteSource.entry_place he cat (by rw [hr]; exact hz)) (by rw [same]; exact cover)
      · obtain ⟨U, fits, typed⟩ := RowHeldFit.entry_target d rowEntriesTyped hole
        exact EntryOccupancy.filled_of_fit (RowHeldFit.address_of_placed
          (fun c hc => fixed c ((ov_covers_iff.mp under).1.trans hc)) typed address under) fits free under same occ
  · by_cases same : Place.binding d.f.act x = y.1
    · rw [← same]
      simp [slotFilled, Place.binding]
    · obtain ⟨T, decl⟩ := live_own h (live x root).2
      have top := top_row stack h
      simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at top
      have fits := top.1.1.1.1 x (live x root).2
      rw [decl] at fits
      have found := StackOrder.find_frame (stack_order stack) d.f List.mem_cons_self
      have address : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (Place.binding d.f.act x) =
          some T := by
        simp [RowEdit.addressTy, Place.binding, RowEdit.route, SeqRun.rootTy, stackRootTy, stack, d.point, d.body,
          decl]
      rw [← pending h] at fits
      exact EntryOccupancy.filled_of_fit address fits free (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) same occ
  · by_cases same : (⟨.state o, []⟩ : Place) = y.1
    · rw [← same]
      simp [slotFilled]
    · obtain ⟨_, _, _, _, ctl⟩ := h.control
      rcases d.hostState ctl (List.mem_cons_of_mem _ (h.mem_writes mem)) root with opens | named
      · obtain ⟨T, o', eq, typed, fits⟩ := RowHeldFit.open_target d openStateRootTyped (x := ⟨.state o, []⟩)
          opens
        have address : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) ⟨.state o, []⟩ = some T := by
          simp only [RowEdit.addressTy, typed, Option.bind_some, RowEdit.route]
        exact EntryOccupancy.filled_of_fit address fits free (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) same occ
      · exact (unnamed named).elim

end Writes

/-! ## The place of the outcome -/

section Dest
variable (stack : d.st.frames = d.f :: callers) (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
  (h : HostCall d dest writes)

private theorem update_type {p : RPlace Ty} {eargs : List (Arg Ty)} {x : String} {u : Ty} {mode : BindMode}
    (ev : h.e = .update p h.f eargs h.ws) (first : h.cb.params[0]? = some (x, u, mode)) :
    ∃ td, d.b.placeTy d.R.tc p = some td ∧ argumentLayoutTyped d.R.tc d.b p = true ∧
      h.cb.results = [td] ∧ u = td := by
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode h.last
  rw [ev] at typed
  cases hp : d.b.placeTy d.R.tc p with
  | none => simp [evTyped, h.body, hp] at typed
  | some td =>
    simp only [evTyped, h.body, hp, Bool.and_eq_true, beq_iff_eq] at typed
    refine ⟨td, rfl, typed.1.1.1, typed.1.1.2, ?_⟩
    have param := typed.1.2
    rw [first] at param
    exact Option.some.inj param

/-- The host uses the same checked operand walk as a call that enters a
body. The references need no entry bindings or fresh activation. -/
theorem host_operands : d.OperandFacts h.e h.cb (h.hs.map fun v => ("", v)) := by
  obtain ⟨_, _, _, _, ctl⟩ := h.control
  have idle : d.ctl.waitingBinder d.node = [] := by rw [ctl]; rfl
  have last := h.last
  have check := h.check
  rcases h.kind with ⟨eargs, x, ev, _⟩ | ⟨p, eargs, v, ev, sel, matched, tags, x, u, mode, first, fit⟩
  · rw [ev] at last check ⊢
    exact d.ordinaryOperands rowEventsAgreeShared rowBoundarySelected idle last h.body check
  · obtain ⟨td, type, layout, _, param⟩ := update_type h ev first
    subst param
    rw [ev] at last check ⊢
    exact (d.updateOperands rowEventsAgreeShared rowBoundarySelected d.history.agree idle
      (pending h) last h.body check type layout tags sel fit matched).1

include stack in
/-- The place the outcome goes to is typed as the host function's result, and
no reference still valid after the call selects a place strictly inside it. -/
theorem dest_ready : ∃ td, h.cb.results = [td] ∧
    pendingPosition d.R.tc d.store (d.R.rootTy d.st.frames d.store) td dest = true ∧
    ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
      w.selectsInside dest = false := by
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode h.last
  have last := h.last
  rcases h.kind with ⟨eargs, x, ev, rfl⟩ | ⟨p, eargs, v, ev, sel, matched, tags, x, u, mode, first, fit⟩
  · rw [ev] at typed last
    simp only [evTyped, h.body, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at typed
    obtain ⟨td, result, decl⟩ := resultsTyped_one typed.2.1
    refine ⟨td, result, ?_, ?_⟩
    · simp [pendingPosition, slotFilled, lastPart, typedAt, typeUnder, Place.binding, SeqRun.rootTy, stackRootTy, stack,
        d.point, d.body, decl, ov_covers_refl, Root.isFrozen]
    · have out : ∃ u, d.output = (writeEffect d.context u (wholeOf x)).bind x := by
        rw [h.output, ev]
        show ∃ u, (callStep d.context _ eargs h.ws [x]).1 = (writeEffect d.context u (wholeOf x)).bind x
        unfold callStep
        generalize eargs.foldl _ (_, ([] : List OwnRejection)) = z
        cases z
        exact ⟨_, rfl⟩
      obtain ⟨receives, _⟩ := Creation.receiver_at d.reached stack d.point d.body d.atNode d.out decl out d.store
      have held := Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)
      intro z hz valid w root
      obtain ⟨G, shared⟩ := d.shared
      have known := RowShares.witness_of_shared (RowShares.rowKeepsSharing C P Ty d G shared.1) hz valid
      have resolved := fun l hl =>
        (SharesKept.output_paths d (d.output_after.trans (Joins.passEvents_fst _ _ _).symm) z hz l hl).1
      obtain ⟨u, shape⟩ := out
      rw [shape] at hz
      exact SharesKept.surviving_held (c := d.context) decl hz valid known resolved held.2 receives.stack held.1 root
  · rw [ev] at last
    obtain ⟨td, type, layout, result, param⟩ := update_type h ev first
    subst param
    have check := h.check
    rw [ev] at check
    have ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs) (.update p h.f eargs h.ws)).2 = [] :=
      accepted_last_event d.reached.1.1 d.toRowWhole.nodeAtNode last
    have pend := pending h
    have agree := d.history.agree
    obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast last
    obtain ⟨_, position, _⟩ := CheckedCall.firstUpdate (d := d) check rowEventsAgreeShared last cut good shared
      facts.held ok type layout tags pend sel matched fit
      (d.entryUpdateSlot agree rowBoundarySelected last cut pend)
      (d.holderUpdateSlot agree rowBoundarySelected last cut pend)
    refine ⟨_, result, position, ?_⟩
    have fixed : ∀ c, dest.root ≠ .constant c := by
      have all := agree.2 d.running.2.1 _ _ d.running.2.2.1
      rw [Strand.awaited_run d.running.2.2.2.2.1, d.running.2.2.2.1, stack] at all
      exact HostSites.fixed stack (by rw [stack]; exact all.2) (h.source List.mem_cons_self)
    exact d.updateClear last (by rw [h.output, ev]) ok type
      (CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed (pending_unfrozen position)
        (Bool.and_eq_true_iff.mp position).1) (Bool.and_eq_true_iff.mp position).1) pend sel matched

/-- A place the host writes lies beside the place of the outcome: apart from
it, or the same whole binding of a primitive type. -/
theorem beside {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) {t : Ty} (type : y.2 = some t) :
    UpdateReturn.Aside d.R.tc t y.1 dest := by
  obtain ⟨t', v, type', value, fit, address⟩ := h.address mem
  obtain rfl := Option.some.inj (type.symm.trans type')
  have last := h.last
  have flip : ∀ {a b : Place}, a.overlaps b = false → b.overlaps a = false := fun no => by
    unfold Place.overlaps at no ⊢
    rw [Bool.or_comm]
    exact no
  rcases h.kind with ⟨eargs, x, ev, rfl⟩ | ⟨p, eargs, v', ev, sel, matched, _⟩
  · rw [ev] at last
    have apart := d.reached.landApart (act := d.f.act) d.body d.atNode d.state last (List.mem_singleton_self x) h.body
      (q := y.1)
      fun n root => ((h.writes_from mem).1.2 n root).1
    by_cases prot : Place.binding d.f.act x ∈ protectedDest d.R.tc d.b d.f.act [Place.binding d.f.act x]
    · have no := List.all_eq_true.mp apart _ prot
      exact .inl (flip (by simpa using no))
    obtain ⟨n, u, eq, decl, prim⟩ := unprotected (List.mem_singleton_self _) prot
    obtain rfl : x = n := (Root.binding.inj (congrArg Place.root eq)).2
    cases over : y.1.overlaps (Place.binding d.f.act x) with
    | false => exact .inl over
    | true =>
      have root : y.1.root = .binding d.f.act x := by
        by_cases same : y.1.root = (Place.binding d.f.act x).root
        · exact same
        · rw [ov_overlaps_of_root same] at over
          cases over
      obtain ⟨T, start, route⟩ := Option.bind_eq_some_iff.mp address
      obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
      have own : T = u := by
        rw [root] at start
        simpa [SeqRun.rootTy, stackRootTy, stack, d.point, d.body, decl] using start.symm
      rw [own] at route
      have leaf := RowEdit.primitive_leaf prim route
      rw [leaf] at route
      have same : u = t := Option.some.inj route
      refine .inr ⟨?_, same ▸ prim⟩
      obtain ⟨⟨r, path⟩, ty⟩ := y
      change r = _ at root
      change path = [] at leaf
      rw [root, leaf]
      rfl
  · have check := h.check
    rw [ev] at last check
    obtain ⟨r, i, q, v, T, inRow, cat, row, place, _⟩ := h.entry mem
    rw [ev] at row
    exact .inl (flip (d.updateApart last h.body check inRow cat row place (pending h) sel matched))

include stack below in
/-- The place of the outcome takes a value of the host function's result type. -/
theorem lands_dest : ∃ td, h.cb.results = [td] ∧ Lands d.R (rowFrames d callers) d.store dest td := by
  obtain ⟨td, result, position, clear⟩ := dest_ready stack h
  have low := low_row stack below h
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  rw [stack] at position
  refine ⟨td, result, lands_of stack below h (h.source List.mem_cons_self) position clear
    (fun z hz valid w root o ho => dest_keys stack h (top_live stack h z hz valid w root o ho)) ?_⟩
  intro above g rest fn r b a here z hz valid w root
  refine ⟨?_, fun o ho => dest_keys stack h (low_live stack below h here z hz valid w root o ho)⟩
  obtain ⟨fn', r', b', a', point, body, state, off⟩ := UpdateReturn.pending_clear (d := dest) callers [dest] d.f
    List.mem_cons_self low g (here.low g List.mem_cons_self)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := UpdateReturn.same_node here point body state
  exact off z hz valid w (by rw [store]; exact root)

include stack below in
/-- A place the host writes takes a value of the type the host function's row
gives it. -/
theorem lands_write {y : Place × Option Ty} (mem : y ∈ hostWriteTargets d.R.tc h.cb h.hs) {t : Ty}
    (type : y.2 = some t) : Lands d.R (rowFrames d callers) d.store y.1 t := by
  obtain ⟨t', v, type', value, _, address⟩ := h.address mem
  obtain rfl := Option.some.inj (type.symm.trans type')
  have unfrozen : y.1.root.isFrozen = false := RowEdit.ClosedTypes.outside (fun _ => rfl) address
  have slot : (slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) y.1 &&
      (lastPart d.store y.1 && !y.1.root.isFrozen)) = true := by
    rcases beside h mem type with apart | ⟨same, _⟩
    · refine Bool.and_eq_true_iff.mpr ⟨filled stack h mem ?_, by simp [CallFill.last_of_get value, unfrozen]⟩
      unfold Place.overlaps at apart ⊢
      rw [Bool.or_comm]
      exact apart
    · obtain ⟨_, _, position, _⟩ := dest_ready stack h
      rw [← same]
      exact (Bool.and_eq_true_iff.mp position).2
  have position : pendingPosition d.R.tc d.store (d.R.rootTy d.st.frames d.store) t y.1 = true :=
    Bool.and_eq_true_iff.mpr ⟨EntriesTyped.typed_of_address address ⟨v, value⟩, slot⟩
  rw [stack] at position
  exact lands_of stack below h (h.source (List.mem_cons_of_mem _ (h.mem_writes mem))) position (h.written_clear mem)
    (fun z hz valid w root o ho => h.written_keys mem z hz valid w root o ho (top_live stack h z hz valid w root o ho))
    (low_clear stack below h mem)

end Dest

/-! ## The values -/

/-- The values the environment gives a host call: the outcome is of the host
function's result type, and each value the host writes of its place's. -/
theorem given (h : HostCall d dest writes) (live : d.st.completed = false) :
    let o := d.f.origin
    let k := (d.m.counts d.f.origin).hostCalls
    (∃ td v, h.cb.results.head? = some td ∧ d.R.env.inputs.hostOutcome o k = .owned v ∧ fitsTy d.R.tc td v = true) ∧
      ∀ x ∈ (hostWriteTargets d.R.tc h.cb h.hs).zip (d.R.env.inputs.hostWrites o k),
        ∃ t w, x.1.2 = some t ∧ x.2 = .owned w ∧ fitsTy d.R.tc t w = true := by
  obtain ⟨name, args, waits, n, ctl⟩ := h.control
  have fit := HostCalls.values_fit d.reached.1 d.running live d.ran d.point d.body d.atNode
  have passed := h.passed _ _ _ _ ctl
  simp only [RowRun.context, ctxAt] at passed
  rw [ctl] at fit
  simp only [controlValuesFit, h.last, h.callee, Option.bind_some, h.body, passed, Bool.and_eq_true,
    List.all_eq_true] at fit
  obtain ⟨outcome, given⟩ := fit
  constructor
  · obtain ⟨td, result, fits⟩ := HostCalls.option_any outcome
    obtain ⟨v, value, fits⟩ := HostCalls.ownedFits_owned fits
    exact ⟨td, v, result, value, fits⟩
  · intro x hx
    obtain ⟨t, type, fits⟩ := HostCalls.option_any (given x hx)
    obtain ⟨w, value, fits⟩ := HostCalls.ownedFits_owned fits
    exact ⟨t, w, type, value, fits⟩

/-- What a host call leaves its frames ready for: the values the host writes,
each at a place that takes it and beside the others, and the outcome. -/
structure Ready (R : SeqRun C P Ty) (T : Frames P Ty) (u : Store) (dest : Place) (writes : List Place)
    (gives : List Held) (outcome : Held) : Prop where
  last : ∃ td v, outcome = .owned v ∧ fitsTy R.tc td v = true ∧ Lands R T u dest td ∧
    ∃ ps : List (Place × Ty), writes = ps.map Prod.fst ∧ Gives R.tc ps (writes.zip gives) ∧
      (∀ p ∈ ps, Lands R T u p.1 p.2) ∧ ps.Pairwise (fun p p' => UpdateReturn.Aside R.tc p.2 p.1 p'.1) ∧
      ∀ p ∈ ps, UpdateReturn.Aside R.tc p.2 p.1 dest

theorem ready_row (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (h : HostCall d dest writes)
    (live : d.st.completed = false) : Ready d.R (rowFrames d callers) d.store dest writes
      (d.R.env.inputs.hostWrites d.f.origin (d.m.counts d.f.origin).hostCalls)
      (d.R.env.inputs.hostOutcome d.f.origin (d.m.counts d.f.origin).hostCalls) := by
  obtain ⟨⟨td, v, result, outcome, fit⟩, values⟩ := given h live
  obtain ⟨td', result', lands⟩ := lands_dest stack below h
  obtain rfl : td = td' := by
    rw [result'] at result
    exact (Option.some.inj result).symm
  obtain ⟨ps, targets⟩ := typed_pairs (hostWriteTargets d.R.tc h.cb h.hs) fun y hy =>
    let ⟨t, _, type, _⟩ := h.holds y hy
    ⟨t, type⟩
  have written : writes = ps.map Prod.fst := by
    rw [h.written, targets, List.map_map]
    rfl
  have mem : ∀ p ∈ ps, (p.1, some p.2) ∈ hostWriteTargets d.R.tc h.cb h.hs := fun p hp => by
    rw [targets]
    exact List.mem_map_of_mem (f := fun p : Place × Ty => (p.1, some p.2)) hp
  refine ⟨td, v, outcome, fit, lands, ps, written, ?_, fun p hp => lands_write stack below h (mem p hp) rfl, ?_,
    fun p hp => beside h (mem p hp) rfl⟩
  · rw [written]
    refine gives_of ps _ ?_
    rw [← targets]
    exact values
  · have apart := h.apart
    rw [written] at apart
    exact (List.pairwise_map.mp apart).imp fun no => .inl no

end HostSites
end Kernel
