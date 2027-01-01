module

public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.OwnProofs.CallKeeps
public import Whitefoot.OwnProofs.PassedValid

/-!
# What a call finds of its caller's references (#2135)

At the machine after a calling step, a reference the caller's state after the
calling node holds valid satisfies what `CallKeeps` follows through the call
(`call_begins`). The places the callee may write are read there, where its
arguments are bound: `Ongoing.chosen` is what its row's entries select, and `S`
what the structural ones do.

* A write of the call is in no binding the caller's stack holds a reference in.
  The waiting condition lets the callee write only live bindings of a frame below
  it, and a reference variable is never live (`writes_dead`, `ref_dead`).
* A place the reference selects, its range's base and the key sets a dependency
  selects have a position in the declared types. A key set the caller's own
  arguments were passed with need not have one there, and the call selects
  nothing at or above it (`entryKeysApart`).
* The structural entries of the callee's row, and the places that wait for its
  result, are off every reference the state after the calling node holds valid
  (`callSpares`), those the resume node's state drops included.
-/

@[expose] public section


namespace Kernel
namespace CallKeeps

open RowKept StoreEdits RowEdits CallWrites
open WaitingWrites (Foot)
open StateHeld (Opened)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f g : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-! ## The bindings of the frames that wait -/

/-- The binding `x` of the frame `g` is not live at the node it resumes at. -/
def NotLive (R : SeqRun C P Ty) (g : Frame P) (x : String) : Prop :=
  ∀ fn r b a, R.nodeOf g.point = some (fn, r) → R.prog[fn]? = some b → R.stateAt fn r = some a → x ∉ a.live

/-- A name that may hold a reference is not live. -/
theorem ref_dead (reach : R.Reached m) {fn r : Nat} {b : Body Ty} (point : R.nodeOf g.point = some (fn, r))
    (body : R.prog[fn]? = some b) {x : String} (ref : ReferenceNames.MayHoldRef b x) : NotLive R g x := by
  intro fn' r' b' a point' body' state live
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  have ins := Realized.ins_of_stateAt body state
  have inside := (TargetIdentities.analysis_input ins).1
  have formed := Creation.formed_at reach.1.2.1 body ins (List.getElem?_eq_getElem inside)
  simp only [nodeFormed, Bool.and_eq_true] at formed
  have own : b.isOwn x = true := List.all_eq_true.mp formed.2 x live
  obtain ⟨t, decl⟩ : ∃ t, b.decl? x = some (t, .own) := by
    cases decl : b.decl? x with
    | none => simp [Body.isOwn, decl] at own
    | some pr =>
      obtain ⟨t, mode⟩ := pr
      cases mode with
      | ref => simp [Body.isOwn, decl] at own
      | own => exact ⟨t, rfl⟩
  have user := Creation.declared_name reach.1.2.2.2.2.2.2.2.2.1 body decl
  rcases ref with ⟨u, other⟩ | ⟨y, _, rfl⟩
  · rw [decl] at other
    cases other
  · rw [Creation.entry_machine] at user
    cases user

/-- A place under one the frame above may write, or in a root no frame below it
names, is in no binding of those frames that is not live. -/
theorem writes_dead (reach : R.Reached m) {frames : List (Frame P)} {p : Place} :
    ∀ (gs : List (Frame P)) (holes : List Place) (above : Frame P), R.SuspendedAgree m frames holes above gs →
      WaitingWrites.Order R gs → WaitingWrites.Apart R m id above gs p →
      ∀ g ∈ gs, ∀ x, NotLive R g x → p.root ≠ .binding g.act x
  | [], _, _, _, _, _ => fun _ hg => by cases hg
  | k :: rest, holes, above, agree, order, place => by
    obtain ⟨_, held, _, older⟩ := agree
    obtain ⟨fn, r, b, a, waits⟩ := WaitingWrites.waits_of reach held
    intro g hg x dead
    rcases List.mem_cons.mp hg with rfl | hg
    · exact WaitingKept.dead_apart waits place (dead fn r b a waits.point waits.body waits.state)
    · exact writes_dead reach rest _ k older order.tail
        (WaitingWrites.Apart.down waits (fun w hw => (waits.allows w hw).1) order place) g hg x dead

/-- A write selected at entry cannot land in a reference binding
used to identify the state opened by a waiting frame. -/
theorem writes_binder (reach : R.Reached m) {frames : List (Frame P)} {p : Place}
    (waiting : R.SuspendedAgree m frames [] f callers) (order : WaitingWrites.Order R callers)
    (write : WaitingWrites.Writes R m id f p)
    (mem : g ∈ callers) {fn r : Nat} {b : Body Ty} (point : R.nodeOf g.point = some (fn, r))
    (body : R.prog[fn]? = some b) {x : String} (binder : x ∈ b.atomicBinders) :
    p.root ≠ .binding g.act x :=
  writes_dead reach _ _ _ waiting order (.inl ⟨p, write, ov_covers_refl p⟩) g mem x
    (ref_dead reach point body (.inl (Guards.binder_ref reach.1.2.2.2.1 body binder)))

/-! ## The roots of the reference -/

omit [Code C P] [DecidableEq Ty] in
/-- An object the stack holds is one a frame of it has a statement open on. -/
theorem holding_opened {o : ObjId} : ∀ (gs : List (Frame P)) (objs : List ObjId),
    ExitFacts.stackHolding R store gs objs → o ∈ objs → ∃ x ∈ gs, Opened R x
  | [], objs, holds, mem => by
    have none : objs = [] := holds
    rw [none] at mem
    cases mem
  | g :: rest, objs, holds, mem => by
    rcases HoldingChanges.stackHolding_cons holds with ⟨_, below⟩ | ⟨fn, j, b, point, body, cases'⟩
    · obtain ⟨x, hx, opened⟩ := holding_opened rest objs below mem
      exact ⟨x, List.mem_cons_of_mem _ hx, opened⟩
    rcases cases' with ⟨_, below⟩ | ⟨_, _, below⟩ | ⟨x, _, label, _⟩
    · obtain ⟨x, hx, opened⟩ := holding_opened rest objs below mem
      exact ⟨x, List.mem_cons_of_mem _ hx, opened⟩
    · obtain ⟨x, hx, opened⟩ := holding_opened rest objs below mem
      exact ⟨x, List.mem_cons_of_mem _ hx, opened⟩
    · exact ⟨g, List.mem_cons_self, fn, j, b, x, point, body, label⟩

/-- A root the frames of a stack type stands. -/
theorem typed_standing (reach : R.Reached m) (found : m.strand? s = some st) {gs : List (Frame P)}
    (suf : gs <:+ st.frames) {r : Root} {T : Ty} (type : R.rootTy gs m.store r = some T) : Standing r m.store := by
  intro a x eq
  subst eq
  simp only [SeqRun.rootTy, stackRootTy] at type
  cases hf : gs.find? (·.act == a) with
  | some g =>
    have act : g.act = a := by simpa using List.find?_some hf
    rw [← act]
    exact reach.2.2.1.frameLive found (suf.subset (List.mem_of_find?_eq_some hf))
  | none =>
    simp only [hf] at type
    exact ReturnPlaces.caller_live reach (allAgree_of_agreeing returnAgrees R m reach) (StackOrder.callerAct_of_typed reach type)

/-- So does a root that holds something. -/
private theorem present_standing (reach : R.Reached m) {r : Root} {v : Held} (there : m.store.root? r = some v) :
    Standing r m.store := by
  intro a x eq
  subst eq
  exact reach.2.2.1.inv.bound a x (by rw [there]; rfl)

/-- The root of a live key set holds something. -/
private theorem backed_present {t : Store} {y : Place} (back : EntryKeys.Backed t y) :
    ∃ v, t.root? y.root = some v := by
  cases root : t.root? y.root with
  | some v => exact ⟨v, rfl⟩
  | none =>
    have back : selectorBacked (t.get? y) = true := back
    rw [FrameStep.get?_of_root?_none root] at back
    exact Bool.noConfusion (show false = true from back)

/-! ## Places that are not strictly below a write -/

private theorem protected_of_proper {c z : Place} (no : machineRel.properPrefix c z = false) : Protected c z :=
  fun r above lt hit => by
    have all := ov_covers_iff.mp (ov_covers_trans hit above)
    rw [RowEditClass.proper_of_prefix all.1.symm (Nat.lt_of_le_of_lt (ov_covers_iff.mp hit).2.length_le lt) all.2]
      at no
    cases no

private theorem protected_slots {c y : Place} (no : c.covers y = false) : Protected c (y.below [Layout.slots]) :=
  fun r above lt hit => by
    rcases cover_one above with over | eq
    · rw [ov_covers_trans hit over] at no
      cases no
    · rw [eq] at lt
      exact Nat.lt_irrefl _ lt

/-- What `protectHeld` says of one reference: the place lies strictly above none
the reference names. -/
private theorem protects_names {c z : Place} {v : Held} (held : protectHeld [v] c = true) (named : Names v z) :
    Protected c z := by
  simp only [protectHeld, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at held
  obtain ⟨⟨targets, base⟩, selectors⟩ := held
  rcases named with mem | ⟨y, hy, rfl⟩
  · exact protected_of_proper (targets z mem)
  · refine protected_slots ?_
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      rw [show v.base = some o from Option.mem_def.mp (Option.mem_toList.mp ho)] at base
      exact base
    · refine Bool.eq_false_iff.mpr fun hit => ?_
      have some_ : v.selectors.any c.covers = true := List.any_eq_true.mpr ⟨y, hy, hit⟩
      cases some_.symm.trans selectors

/-! ## The key sets of the caller's own arguments -/

/-- What the frame above may write covers no key set an argument of the waiting
frame `g` was passed with. -/
private theorem entry_key_off (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st) (mode : st.mode = .run)
    {rest : List (Frame P)} {above : Frame P} (suf : (g :: rest) <:+ st.frames)
    (order : WaitingWrites.Order R (g :: rest))
    {fn r : Nat} {b : Body Ty} {a : AState Ty} (waits : WaitingWrites.Waits R m g above fn r b a) {y c : Place}
    (entry : EntryKey m.store b g.act y) (passed : entryKeysApart m.store b g.act) (nf : y.root.isFrozen = false)
    (nw : ∀ o, y.root ≠ .word o)
    (hc : WaitingWrites.Writes R m id above c) : c.covers y = false := by
  obtain ⟨away, clear⟩ := passed y entry
  refine Bool.eq_false_iff.mpr fun top => ?_
  have wroot : y.root = c.root := (ov_covers_iff.mp top).1
  have cov := (waits.allows c hc).1
  unfold coverHeld at cov
  rcases Bool.or_eq_true_iff.mp cov with own | under
  · cases hr : c.root with
    | binding act n =>
      simp only [hr, beq_iff_eq] at own
      subst own
      simp [outsideAct, wroot, hr] at away
    | state o =>
      simp only [hr] at own
      obtain ⟨n, label⟩ := WaitingWrites.label_of_binder own
      obtain ⟨x', _, e, saved, he⟩ := entry
      obtain ⟨ts', targets⟩ : ∃ ts', e.targets = some ts' := by
        cases e with
        | owned o => simp [Held.selectors] at he
        | ref | range => exact ⟨_, rfl⟩
      obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ e ts' saved targets
      obtain ⟨u, hu, opened⟩ := WaitingWrites.named_open_at reach live found mode suf (o := o)
        (.inl ⟨x'.1, k, ts', e.support, last, .inr ⟨y, he, wroot.trans hr⟩⟩)
      exact (List.pairwise_cons.mp order.opened).1 u hu ⟨fn, r, b, n, waits.point, waits.body, label⟩ opened
    | constant c => simp [hr] at own
    | frozen o =>
      rw [wroot, hr] at nf
      cases nf
    | word o => exact absurd (wroot.trans hr) (nw o)
  · obtain ⟨q, hq, over⟩ := List.any_eq_true.mp under
    obtain ⟨e, he, writes, selected⟩ := WaitingKept.written_entry hq
    have no := clear e he writes q selected
    rw [ov_covers_trans over top] at no
    cases no

/-! ## The machine after the calling step -/

/-- **A call's start.** At the machine after a calling step the call is under way,
and each reference the state after the calling node holds valid is one the call
keeps. -/
theorem call_begins (h : R.StepFrom m s st m') (reach' : R.Reached m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: callers) {entry resume : P} {args : List (String × Held)} {dests : List Place}
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) {fn j : Nat} {b : Body Ty} {o : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (out : R.outAt fn j = some o)
    {z : Holder Ty} (mem : z ∈ o.holders) (valid : z.invalid = none) {v : Held}
    (root : store.root? (.binding f.act z.name) = some v) :
    ∃ (w : Ongoing R) (S : Place → Prop) (ts : List Place), w.call.strand = s ∧ w.call.depth = st.frames.length ∧
      w.below = { f with point := resume } :: callers ∧ Fixed w (.binding f.act z.name) v ts ∧
      Tracked w S (.binding f.act z.name) v m' := by
  have reach := h.1
  have run := SharesKept.running_of h hp hm hs
  have ended := h.callEnded hp hm hs hr
  have history := h.2.2.2.2.2.1
  -- The row, its node and its call.
  obtain ⟨fn₁, j₁, b₁, node, i, o₁, here⟩ := SharesKept.at_of_outside reach run hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (here.point.symm.trans point))
  obtain rfl := Option.some.inj (here.body.symm.trans body)
  obtain rfl := Option.some.inj (here.left.symm.trans out)
  have atNode := here.atNode
  obtain ⟨fn₁, j₁, b₁, node₁, _, k, _, fa, e, ws, point₁, body₁, atNode₁, _, again, _, _, enter, last, called, _⟩ :=
    h.callResume rowEventsAgreeShared hp hm hs hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point₁.symm.trans point))
  obtain rfl := Option.some.inj (body₁.symm.trans body)
  obtain rfl := Option.some.inj (atNode₁.symm.trans atNode)
  let D : RowDone C P Ty := SharesKept.contextOf reach history run hs hr here
  have quiet : node₁.beginsAtomic = false := here.no_begin fun _ _ _ no => by cases no
  have after := SharesKept.after_row reach history run hs hr here fun begins => by
    rw [quiet] at begins
    cases begins
  -- The machine it enters.
  obtain ⟨⟨_, y, found, still, going, frames⟩, stored, traced, _⟩ := h.callControl hp hm hs hr
  simp only [Machine.afterRow_counts] at stored traced frames
  obtain ⟨cb, pos, callee, at₀⟩ := calling_at run point hr body atNode last called h.2.2.2.2.2.2.2 reach' hs
  obtain ⟨fn₂, j₂, b₂, o₂, fa₂, cb₂, point₂, body₂, out₂, enter₂, callee₂, agree, spares⟩ := callSpares h hp hm hs hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point₂.symm.trans point))
  obtain rfl := Option.some.inj (body₂.symm.trans body)
  obtain rfl := Option.some.inj (out₂.symm.trans out)
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (enter.symm.trans enter₂))
  obtain rfl := Option.some.inj (callee.symm.trans callee₂)
  obtain ⟨apart, clear⟩ := spares z mem valid v root
  have holding : y.holding = st.holding := by
    obtain ⟨n, _, control, eq⟩ := rowStep_of_stepFrom h hp hm hs hr
    have strands := Strands.call_strands control
    rw [Machine.afterRow_strands] at strands
    have now := SharesKept.own_strand h ((congrArg Machine.strands eq).trans strands)
      (show st.id = _ from ExitOthers.strand_id h.2.2.1)
    rw [Option.some.inj (found.symm.trans now)]
  have order := WaitingWrites.order_of reach' ended found
  rw [frames] at order
  have lower := (List.pairwise_cons.mp order.acts).1
  have waiting : R.SuspendedAgree m' y.frames []
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }
      ({ f with point := resume } :: callers) := by
    have all := (allAgree_of_agreeing returnAgrees R m' reach').agree.2 ended s y found
    rw [Strand.awaited_run going, still, frames] at all
    obtain ⟨_, below⟩ := all
    rw [frames]
    exact below
  obtain ⟨_, held, pending, _⟩ := id waiting
  let act : ActId := (f.origin, (m.counts f.origin).acts)
  let caller : Frame P := { f with point := resume }
  let w : Ongoing R :=
    { call := ⟨s, st.frames.length, act, fa⟩, rising := pos, body := cb
      chosen := fun c => c ∈ writeEntryPlaces m'.store cb act, held := st.holding, below := caller :: callers }
  let S : Place → Prop := fun c => c ∈ writeEntryPlaces m'.store (cb.structuralRow R.tc) act
  have writes : ∀ c, w.chosen c → WaitingWrites.Writes R m' id
      { point := entry, act, dests, origin := f.origin } c := fun c hc => ⟨fa, cb, (by change R.nodeOf.functionAt entry = some fa; simp [NodeMap.functionAt, enter]), callee, hc⟩
  have dead : ∀ c, w.chosen c → ∀ g ∈ w.below, ∀ x, NotLive R g x → c.root ≠ .binding g.act x := fun c hc =>
    writes_dead reach' _ _ _ waiting order.tail (.inl ⟨c, writes c hc, ov_covers_refl c⟩)
  have during : w.At m' := by
    obtain ⟨y₀, _, _, there, _, _, _, kept, _⟩ := at₀.stack
    obtain rfl := Option.some.inj (found.symm.trans there)
    exact ⟨callee, ⟨within_writes, at₀.live.2⟩, at₀.depth, at₀.drops, y, [], _, found, frames, rfl,
      (fun _ hk => by cases hk), kept, fun k d ws p v mode => by
        rw [going] at mode
        cases mode⟩
  -- Outside the callee's activation the store and the types are those the row left.
  have view : ∀ r, (∀ x, r ≠ .binding act x) → m'.store.root? r = store.root? r := fun r off => by
    rw [stored]
    exact bindArgs_other store act args r off
  have older := (h.rowBound hp hm hs hr).2
  simp only [Machine.afterRow_counts] at older
  have types : ∀ r, R.rootTy (caller :: callers) m'.store r = R.rootTy st.frames store r := fun r => by
    have low : R.rootTy (caller :: callers) = R.rootTy st.frames := by
      rw [hs]
      exact stackRootTy_point (prog := R.prog) point again
    rw [low, stored]
    exact (BelowView.bind (rank := R.order.rank) store act args).rootTy_eq (R := R) older r
  have off : ∀ r, Foot R (caller :: callers) r → ∀ x, r ≠ .binding act x := by
    rintro r foot x rfl
    obtain ⟨g, hg, _, le⟩ := foot
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le (lower g hg).2)
  have top : ∀ x, (Root.binding f.act z.name) ≠ .binding act x := off _
    ⟨caller, List.mem_cons_self, rfl, Nat.le_refl _⟩
  have root' : m'.store.root? (.binding f.act z.name) = some v := (view _ top).trans root
  -- What the reference selects.
  obtain ⟨G, shared, keys, entries⟩ := after.frame quiet
  -- Its places outside the frozen values have positions in the declared types,
  -- and a place written off them is off a frozen value.
  obtain ⟨ts, targets, ⟨_, declared⟩, placed, bases, spared⟩ : ∃ ts, v.targets = some ts ∧
      (∃ t, b₂.decl? z.name = some (t, .ref)) ∧
      (∀ q ∈ ts, q.root.isFrozen = false → RowEdit.Placed R.tc store (R.rootTy st.frames store) q) ∧
      (∀ c ∈ v.base, c.root.isFrozen = false →
        ∃ t, RowEdit.storageAt R.tc store (R.rootTy st.frames store) c = some t) ∧
      ∀ d t, d.root.isFrozen = false → RowEdit.addressTy R.tc store (R.rootTy st.frames store) d = some t →
        v.selectsInside d = false →
        (∀ q ∈ ts, Protected d q) ∧ ∀ ob ∈ v.base, Protected d (ob.below [Layout.slots]) := by
    rcases RowShares.witness_of_shared shared mem valid with ⟨v', at₁, inside, ref⟩ | ⟨W, known, _⟩
    · obtain rfl : v' = v := Option.some.inj (at₁.symm.trans root)
      obtain ⟨ts, targets⟩ := WaitingKept.targets_of_frozen inside
      obtain ⟨all, base⟩ := WaitingKept.frozen_places after.ranges at₁ inside
      rw [targets] at all
      have all : ∀ q ∈ ts, q.root.isFrozen = true := all
      have clear : ∀ {d q : Place}, d.root.isFrozen = false → q.root.isFrozen = true → Protected d q :=
        fun nf frozen => EntriesTyped.protect_apart fun same => by
          rw [same, frozen] at nf
          cases nf
      refine ⟨ts, targets, RowOperands.isRef_decl ref, fun q hq nf => ?_, fun c hc nf => ?_, fun d t nf _ _ =>
        ⟨fun q hq => clear nf (all q hq), fun ob hob => clear nf (base ob hob)⟩⟩
      · rw [all q hq] at nf
        cases nf
      · rw [base c hc] at nf
        cases nf
    · obtain ⟨at₁, targets, _, _, qualified, _⟩ := id known
      have same : W.held = v := Option.some.inj (at₁.symm.trans root)
      obtain ⟨placed, bases⟩ := RowEditAccess.targets_typed targets qualified
      refine ⟨W.targets, by rw [← same]; exact targets, RowEditClass.qualified_ref qualified,
        fun q hq _ => placed q hq, fun c hc _ => bases c (by rw [same]; exact hc), fun d t _ address off => ?_⟩
      obtain ⟨above, base, _⟩ := UpdateReturn.clear_targets after.ranges known address (by rw [same]; exact off)
      exact ⟨above, fun ob hob => base ob (by rw [same]; exact hob)⟩
  simp only [Machine.afterRow_counts] at apart
  rw [← stored] at apart
  have standing := holder_roots_live agree mem valid root
  have live := holder_keys_live agree mem valid root
  obtain ⟨_, _, _, _, _, _, before, _⟩ := holder_of_frameAgrees agree mem valid
  -- The roots of the places it names are old, and the frames that wait name them.
  have opened : ∀ ob ∈ st.holding, ∃ x ∈ caller :: callers, Opened R x := by
    intro ob hob
    have holds := (atomicStackHolds C P Ty R m' s y reach' ended found).1
    rw [frames, holding] at holds
    obtain ⟨x, hx, some_⟩ := holding_opened _ _ holds hob
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨fn₃, j₃, b₃, n, point₃, body₃, label⟩ := some_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point₃.symm.trans enter))
      cases label.symm.trans (Body.label_zero b₃ (Pr.label_lt label))
    · exact ⟨x, hx, some_⟩
  have lone : ∀ e' ∈ node₁.evs, e'.standsAlone = true → e = e' := fun e' he alone => by
    have only : node₁.evs = [e'] := StateLanding.alone D.toRowWhole he alone
    rw [only] at last
    simp only [List.getLast?_singleton, Option.some.injEq] at last
    exact last.symm
  have access := StackOrder.targetsAt reach' root' targets
  obtain ⟨states, _⟩ := output_states_held D.toRowWhole hs
    (fun _ _ _ he => by
      rw [lone _ he rfl] at called
      cases called)
    fun _ he => by
      rw [lone _ he rfl] at called
      cases called
  have states := states z mem valid v ts root targets
  have selected : ∀ q, Names v q → ExitFacts.accessible R.order f.act q.root ∧ ExitFacts.stateHeld st.holding q.root := by
    rintro q (hq | ⟨y', hy, rfl⟩)
    · rw [targets] at hq
      exact ⟨access.1 q hq, states.1 q hq⟩
    · exact ⟨access.2 y' hy, states.2 y' hy⟩
  have roots : ∀ q, Names v q → q.root.isFrozen = false → w.Old q.root ∧ Foot R w.below q.root := by
    intro q named nf
    obtain ⟨near, state⟩ := selected q named
    cases eq : q.root with
    | binding a x =>
      rw [eq] at near
      have lt := lower caller List.mem_cons_self
      have le := ExitFacts.accessible.le near
      exact ⟨⟨near.1.trans lt.1, Nat.lt_of_le_of_lt le lt.2⟩, caller, List.mem_cons_self, near.1, le⟩
    | state ob =>
      rw [eq] at state
      exact ⟨⟨state, opened ob state⟩, opened ob state⟩
    | constant c => exact ⟨True.intro, True.intro⟩
    | frozen c =>
      rw [eq] at nf
      cases nf
    | word c =>
      rw [eq] at near
      exact near.elim
  have fixed : Fixed w (.binding f.act z.name) v ts :=
    { targets
      waiting := ⟨caller, List.mem_cons_self, z.name, rfl⟩
      old := lower caller List.mem_cons_self
      free := fun c hc => dead c hc caller List.mem_cons_self z.name (ref_dead reach' again body (.inl ⟨_, declared⟩))
      roots
      binders := fun g hg fk jk bk at' code x hx => ⟨lower g hg, fun c hc =>
        dead c hc g hg x (ref_dead reach' at' code (.inl (Guards.binder_ref reach'.1.2.2.2.1 code hx)))⟩ }
  -- The places it names.
  have suffix : (caller :: callers) <:+ y.frames := by
    rw [frames]
    exact List.suffix_cons _ _
  have entrySame : ∀ n, m'.store.root? (.binding f.act (entryName n)) = store.root? (.binding f.act (entryName n)) :=
    fun n => view _ (off _ ⟨caller, List.mem_cons_self, rfl, Nat.le_refl _⟩)
  obtain ⟨fn₄, r₄, b₄, a₄, waits⟩ := WaitingWrites.waits_of reach' held
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (waits.point.symm.trans again))
  obtain rfl := Option.some.inj (waits.body.symm.trans body)
  have places : ∀ q, Names v q → q.root.isFrozen = false → Standing q.root m'.store ∧ ((∀ c, w.chosen c → Protected c q) ∨
      Formed R.tc m'.store (R.rootTy w.below m'.store) q ∧ ∀ c, S c → Protected c q) := by
    intro q named nf
    obtain ⟨_, foot⟩ := roots q named nf
    have shut : ∀ c, S c → Protected c q := fun c hc => protects_names (apart c hc) named
    have formed : Formed R.tc store (R.rootTy st.frames store) q → Standing q.root m'.store ∧
        ((∀ c, w.chosen c → Protected c q) ∨
          Formed R.tc m'.store (R.rootTy w.below m'.store) q ∧ ∀ c, S c → Protected c q) := fun there => by
      have moved : Formed R.tc m'.store (R.rootTy (caller :: callers) m'.store) q :=
        there.congr (view _ (off _ foot)).symm (types _).symm
      obtain ⟨T, type⟩ := moved.root
      exact ⟨typed_standing reach' found suffix type, .inr ⟨moved, shut⟩⟩
    rcases named with hq | ⟨y', hy, rfl⟩
    · rw [targets] at hq
      rcases placed q hq nf with address | word
      · exact formed (.inl address)
      · exact formed (.inr (.inr (.inr word)))
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨ob, hob, rfl⟩ := List.mem_map.mp hy
        obtain ⟨t, storage⟩ := bases ob (Option.mem_toList.mp hob) nf
        exact formed (.inr (.inl ⟨_, _, t, rfl, storage⟩))
      · have back := live y' hy
        rcases FrozenBindings.KeysOf.cases (keys z mem valid v root) hy with frozen | ⟨x, hx, e', at', he⟩ | ⟨_, _, _, _, _, reads⟩
        · have nf : y'.root.isFrozen = false := nf
          rw [frozen] at nf
          cases nf
        · refine ⟨?_, .inl fun c hc => protected_slots ?_⟩
          · obtain ⟨u, there⟩ := backed_present back
            exact present_standing (r := y'.root) reach' ((view _ (off _ foot)).trans there)
          · exact entry_key_off reach' ended found going suffix order.tail waits ⟨x, hx, e', (entrySame x.1).trans at', he⟩
              (SharesKept.apart_same entrySame entries) nf (fun o eq => by
                have near := foot
                change Foot R w.below y'.root at near
                rw [eq] at near
                exact near) (writes c hc)
        · obtain ⟨t, typed, key⟩ := RowKeyEdits.reads_typed (KeySets.reads_iff.mp reads)
          exact formed (.inr (.inr (.inl ⟨y', t, rfl, typed, key, back⟩)))
  -- The places that wait for the callee's result.
  have whole : ({ point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } ::
      { f with point := resume } :: callers) <:+ y.frames := by
    rw [frames]
    exact List.suffix_refl _
  have saved : ∀ d ∈ dests, d.root ≠ .binding f.act z.name ∧ ∀ q, Names v q → Protected d q := by
    intro d hd
    obtain ⟨_, _, t, _, _, _, position⟩ := pending.ready d hd
    unfold pendingPosition at position
    have typed := (Bool.and_eq_true_iff.mp position).1
    have foot := WaitingWrites.dest_foot_at reach' ended found going whole hd (pending_unfrozen position) typed
    have nc : ∀ c, d.root ≠ .constant c := by
      intro c eq
      rcases dest_origin D (show d ∈ D.ctl.pendingDest from hd) with
        ⟨e', he, wr, q, sel, cover⟩ | ⟨y', own⟩ | ⟨y', binder, ob, state, _⟩
      · exact WaitingWrites.entry_not_constant D hs
          (SharesKept.agrees_top history.agree run hs here.point here.body here.state).2 d
          ⟨e', he, wr, q, sel, cover⟩ c eq
      · rw [own] at eq
        cases eq
      · rw [state] at eq
        cases eq
    constructor
    · intro at'
      obtain ⟨T, type, _⟩ := RowHeldFit.typed_parts nc (RowEdit.typedAt_some nc (pending_unfrozen position) typed) typed
      rw [at'] at type
      simp [SeqRun.rootTy, stackRootTy, again, body, declared] at type
    · have nf : d.root.isFrozen = false := D.pendingUnfrozen (show d ∈ D.ctl.pendingDest from hd)
      have address : RowEdit.addressTy R.tc store (R.rootTy st.frames store) d = some t :=
        (RowOperands.addressTy_congr (view _ (off _ foot)).symm (types _).symm).trans (CallFill.address_of_typed nc (RowEdit.typedAt_some nc nf typed) typed)
      obtain ⟨above, base⟩ := spared d t nf address (clear d hd).1
      rintro q (hq | ⟨y', hy, rfl⟩)
      · rw [targets] at hq
        exact above q hq
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨ob, hob, rfl⟩ := List.mem_map.mp hy
          exact base ob (Option.mem_toList.mp hob)
        · exact protected_slots ((clear d hd).2 y' hy)
  refine ⟨w, S, ts, rfl, rfl, rfl, fixed, during, within_writes, root', ?_, ?_, fun q named => ?_,
    fun q named nf => (places q named nf).2, fun y₁ there up shape k₁ hk d hd => ?_,
    fun y₁ there k₁ d ws p u mode => ?_⟩
  · rw [traced]
    exact bindEvents_valid _ _ _ _ _ ((Machine.afterRow_record _ _ _ _).trans (ExitHistory.recording reach))
      (.inl before)
  · rw [stored]
    refine Anchors.live_moved (fun q hq back => ?_) (fun q hq nf o get => ?_) (.of_all fun x =>
      bindArgs_other store act args _ (by simp)) standing
    · by_cases inside : q.root.isFrozen = true
      · rw [FrameStep.get?_of_root (bindArgs_other store act args q.root fun x eq => by
          rw [eq] at inside
          cases inside)]
        exact back
      · obtain ⟨_, foot⟩ := roots _ (.inr ⟨q, List.mem_append_right _ hq, rfl⟩) (Bool.eq_false_iff.mpr inside)
        rw [FrameStep.get?_of_root (bindArgs_other store act args q.root (off _ foot))]
        exact back
    · obtain ⟨_, foot⟩ := roots _ (.inr ⟨q, List.mem_append_right _ hq, rfl⟩) nf
      rw [FrameStep.get?_of_root (bindArgs_other store act args q.root (off _ foot))]
      exact get
  · by_cases inside : q.root.isFrozen = true
    · intro a x eq
      rw [eq] at inside
      cases inside
    · exact (places q named (Bool.eq_false_iff.mpr inside)).1
  · obtain rfl := Option.some.inj (found.symm.trans there)
    have both : [({ point := entry, act, dests, origin := f.origin } : Frame P)] ++
        (caller :: callers) = up ++ (caller :: callers) := frames.symm.trans shape
    rw [← List.append_cancel_right both] at hk
    obtain rfl := List.mem_singleton.mp hk
    exact saved d hd
  · obtain rfl := Option.some.inj (found.symm.trans there)
    rw [going] at mode
    cases mode

end CallKeeps
end Kernel
