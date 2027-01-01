module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.OpenedBinding
public import Whitefoot.OwnProofs.Receivers

/-!
# Part L4: the end of life a close owes delivers its object's state (#1899)

The step takes the state from the object's root, which no frame reads, and
writes it, as a `Some`, over the `None` the close left at its binding
[EXEC-2, PRE-1]. It is judged as the two one after the other: the consumption
as a release (`ConsumeKeeps.stackAgrees_release`), and the write as that of a
handle to its binding (`Creation.Installed.agrees`), which no reference the
frame holds valid selects a part of (`Receivers.delivery_held`).
-/

@[expose] public section


namespace Kernel
namespace Delivery

open SharesKept RowShares

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {x : String} {tx : Ty} {fn j : Nat} {b : Body Ty}
  {k : ObjKind} {o : ObjId} {v : Owned} {mid : Store} {evs : List Event} {a : StrandId}

/-- The value a close delivers: `Some` of the state. -/
abbrev some_ (v : Owned) : Owned := .agg false 1 (.full v .nil)

omit [DecidableEq Ty] in
/-- `Some` of a value of the state's type is of the type of the close's
result. -/
theorem some_fits [DecidableEq Ty] {tc : TypeCells Ty} {t : Ty} (result : closeResult tc tx t = true) (fit : fitsTy tc t v = true) :
    fitsTy tc tx (some_ v) = true := by
  simp only [closeResult, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at result
  obtain ⟨⟨⟨⟨⟨variants, flags⟩, primitive⟩, handle⟩, view⟩, elem⟩ := result
  have inner : fitsF tc (some_ v).size t v [] = true :=
    FitEdit.fits_fuel ⟨_, fit⟩ (by simp only [Owned.size, Parts.size]; omega)
  unfold fitsTy
  generalize (some_ v).size = n at inner ⊢
  simpa [some_, fitsF, nodeFits, flags, variants, primitive, handle, view, elem, partsFitF, pathsUnder] using inner

/-- What the step does, for the object `o` of kind `k` whose state is `v`:
`mid` is the store between its two changes, and `evs` are its events before
the write. -/
structure Lands (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (x : String) (tx : Ty) (fn j : Nat) (b : Body Ty) (k : ObjKind) (o : ObjId)
    (v : Owned) (mid : Store) (evs : List Event) (a : StrandId) : Prop where
  live : m.ended = none
  quiet : st.awaited = []
  pending : st.pending = [.endOfLife o (some (Place.binding f.act x))]
  frames : st.frames = f :: callers
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  decl : b.decl? x = some (tx, .own)
  inside : ∀ a, R.stateAt fn j = some a → x ∈ a.live
  empty : m.store.root? (.binding f.act x) = some (.owned (.agg false 0 .nil))
  clears : Receivers.Clears R m.store st.frames (Place.binding f.act x)
  fit : fitsTy R.tc tx (some_ v) = true
  taken : mid = m.store.setRoot (k.root o) none
  put : mid.put (Place.binding f.act x) (some (.owned (some_ v))) = some m'.store
  away : ∀ t y, m.strand? t = some y → ¬ StrandLocal.Readable R.order.home t y.holding (k.root o)
  strands : m'.strands = Strands.setL m.strands { st with steps := st.steps + 1, pending := [] }
  harmless : ∀ e ∈ evs, ConsumeKeeps.Harmless (k.root o) e
  trace : m'.trace = (m.trace ++ evs.toArray).push ⟨s, Creation.written (Place.binding f.act x), a, false⟩

/-- Every end of life that delivers does so. -/
theorem lands {d : Place} {tail : List Pending} (h : R.StepFrom m s st m')
    (hp : st.pending = .endOfLife o (some d) :: tail) :
    ∃ f callers x tx fn j b k v mid evs a, Lands R m m' s st f callers x tx fn j b k o v mid evs a := by
  obtain ⟨reach, agree, found, step, _, run, _⟩ := id h
  have live := live_of h
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have sid : st.id = s := ExitOthers.strand_id found
  have origin : ExitFacts.lifeReceiver R st.frames (some d) tail :=
    pendingHeadOrigin C P Ty R m s st _ _ reach live found hp
  rcases origin with none_ | ⟨f, callers, _, to, frames, rfl, x, tx, t, fn, j, b, rfl, point, body, decl, result, _, inside⟩
  · cases none_
  cases to
  obtain ⟨u, pend, ends, eq⟩ := ConsumeKeeps.endOfLife_step_shape step found hp
  obtain ⟨ob, state, look, _, _, get, put, owes⟩ := life_put ends
  obtain ⟨ob', look', _, _, _, _, trace⟩ := ConsumeKeeps.life_shape ends
  obtain rfl := Option.some.inj (look.symm.trans look')
  subst owes
  obtain ⟨evs, a, grown, kinds⟩ := trace agree.1
  have strands : m'.strands = Strands.setL m.strands { st with steps := st.steps + 1, pending := [] } := by
    rw [eq, ← endOfLife_strands ends]
    rfl
  obtain ⟨_, empty, clears⟩ := Receivers.delivery_held reach run st mem o _ (by rw [hp]; exact List.mem_cons_self)
  obtain ⟨_, _, next⟩ := stepBy_next step
  have fits := reach.known.contents.closeFit live (reach.2.2.1.calm (stepStrand_next_shape next).2.2) st mem
  have variants : R.tc.variants tx = [[], [t]] := by
    have cells := result
    simp only [closeResult, Bool.and_eq_true, beq_iff_eq] at cells
    exact cells.1.1.1.1.1
  have whole : holdsFitExcept R.tc m.store t ⟨ob.kind.root o, []⟩ [] = true := by
    unfold deliveredStateFit at fits
    simpa [hp, frames, Place.binding, point, body, decl, variants, look] using fits
  obtain ⟨v, rfl⟩ : ∃ v, state = .owned v := by
    cases state with
    | owned v => exact ⟨v, rfl⟩
    | ref | range => simp [holdsFitExcept, exemptUnder, get] at whole
  have fit : fitsTy R.tc t v = true := by
    simpa [holdsFitExcept, exemptUnder, get, fitsTy, fitsTyExcept] using whole
  have quiet : st.awaited = [] := by
    unfold Strand.awaited
    split
    · rename_i mode
      have idle := HostCalls.idle reach.1 reach.2.2.1 mem ⟨_, _, _, _, _, mode⟩
      rw [hp] at idle
      cases idle
    · rfl
  refine ⟨f, callers, x, tx, fn, j, b, ob.kind, v, _, evs, a, live, quiet, hp, frames, point, body, decl, inside, empty,
    clears, some_fits result fit, rfl, ?_, fun t y hy => ?_, strands, fun e he => ?_, ?_⟩
  · rw [eq]
    exact put
  · cases ob.kind with
    | frozen => exact id
    | word => exact id
    | shared =>
      refine ConsumeKeeps.life_unheld h.next_live ends (by rw [eq]; rfl) strands (fun same => ?_)
        (List.mem_of_find?_eq_some hy)
      have here : y = st := Hold.strand_eq_of_id reach (List.mem_of_find?_eq_some hy) mem same
      subst here
      exact ⟨rfl, rfl⟩
  · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
    rw [kinds] at kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with kind | kind
    · exact .inl (by rw [kind]; trivial)
    · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
  · rw [eq]
    exact grown

namespace Lands

variable (L : Lands R m m' s st f callers x tx fn j b k o v mid evs a)
include L

omit [Code C P] in
theorem released : ConsumeKeeps.Released (k.root o) m.store mid := by
  rw [L.taken]
  exact .of_setRoot_none _ _

omit [Code C P] L in
theorem apart (_ : Lands R m m' s st f callers x tx fn j b k o v mid evs a) (act : ActId) (n : String) :
    Root.binding act n ≠ k.root o := by
  intro same
  cases k <;> cases same

omit [Code C P] in
theorem binding (act : ActId) (n : String) : mid.root? (.binding act n) = m.store.root? (.binding act n) :=
  L.released.root _ (L.apart act n)

omit [Code C P] in
theorem set : m'.store = mid.setRoot (.binding f.act x) (some (.owned (some_ v))) := by
  have put := L.put
  rw [Place.binding, Store.put_root] at put
  exact (Option.some.inj put).symm

omit [Code C P] in
theorem emptied : mid.root? (.binding f.act x) = some (.owned (.agg false 0 .nil)) :=
  (L.binding _ _).trans L.empty

omit L in
/-- No reference is in the object's root. -/
theorem plain (h : R.StepFrom m s st m') : ConsumeKeeps.NoRef (k.root o) m.store := fun w hw =>
  StackOrder.object_owned h.1 (show m.store.get? ⟨k.root o, []⟩ = some w from hw)

/-- No frame reads the object's root. -/
theorem unread (h : R.StepFrom m s st m') : ConsumeKeeps.RootUnheld R m s (k.root o) := by
  have away := L.away
  cases k with
  | shared => exact ConsumeKeeps.rootUnheld_state exitStackOrigins stateRootsHeld awaitedStatesHeld h.1 L.live away
  | frozen =>
    exact FrozenFrames.unhandled_unheld h.1 h.2.2.2.2.2.1 L.live (FrozenFrames.owed_unhandled h.1 L.live
      (List.mem_of_find?_eq_some h.2.2.1) (by rw [L.pending]; exact List.mem_cons_self))
  | word => exact ConsumeKeeps.rootUnheld_inaccessible exitStackOrigins h.1 L.live (fun a h => h) (fun a n h => nomatch h)

omit [Code C P] in
/-- The first frame's types of the store's roots stay. -/
theorem midRanges (wf : rangesWellFormed m.store = true) : rangesWellFormed mid = true := by
  rw [L.taken]
  exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp wf z (List.mem_filter.mp hz).1

omit [Code C P] in
theorem ranges (wf : rangesWellFormed m.store = true) : rangesWellFormed m'.store = true := by
  rw [L.set]
  refine List.all_eq_true.mpr fun z hz => ?_
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · exact List.all_eq_true.mp (L.midRanges wf) z (List.mem_filter.mp hz).1

omit [Code C P] in
/-- The write changes no frozen value. -/
theorem midFrozen (q : ObjId) : mid.root? (.frozen q) = m'.store.root? (.frozen q) := by
  rw [L.set]
  exact (Store.root?_setRoot_other _ _ (show Root.frozen q ≠ .binding f.act x from by simp)).symm

/-- The consumption keeps what the frames name of frozen values. -/
theorem midKept (h : R.StepFrom m s st m') : ∀ g ∈ st.frames, FrozenBindings.FrozenKept m.store mid g.act :=
  fun g hg => (FrozenFrames.step_kept h s st h.2.2.1 g hg).back L.midFrozen

theorem own (h : R.StepFrom m s st m') :
    m'.strand? s = some { st with steps := st.steps + 1, pending := [] } :=
  own_strand h L.strands (show st.id = s from ExitOthers.strand_id h.2.2.1)

theorem user (h : R.StepFrom m s st m') : machineName x = false :=
  Creation.declared_name h.1.1.2.2.2.2.2.2.2.2.1 L.body L.decl

theorem older (h : R.StepFrom m s st m') : ∀ g ∈ callers, R.order.rank g.act < R.order.rank f.act := by
  have order := StackOrder.activationOrder h.1 (List.mem_of_find?_eq_some h.2.2.1)
  rw [L.frames] at order
  exact fun g hg => ((List.pairwise_cons.mp order).1 g hg).2

theorem types (h : R.StepFrom m s st m') : R.rootTy st.frames m'.store = R.rootTy st.frames mid :=
  WaitingCreate.landed_types h.1 (List.mem_of_find?_eq_some h.2.2.1) L.frames rfl L.point L.body
    (by simp [Body.isOwn, L.decl]) L.put

/-! ## Agreement -/

/-- The frames of the closing strand agree after the step. -/
theorem stack_agrees (h : R.StepFrom m s st m') : R.StackAgrees m' [] [] st.frames := by
  obtain ⟨reach, agree, found, _, shares, _, _, goes⟩ := id h
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  let took : Machine P := { m with store := mid, trace := m.trace ++ evs.toArray }
  have before : (R.valuedAt m).StackAgrees m [] [] st.frames := by
    have all := (ConsumeKeeps.allAgree_valuedAt agree).2 L.live s st found
    rw [L.quiet, L.pending] at all
    exact all
  have unread := L.unread h
  have stays : ConsumeKeeps.FrozenStays R m took st.frames := by
    refine ⟨fun r v ts root targets => StackOrder.refsAt reach root targets, L.midKept h, fun g hg => ?_⟩
    exact ConsumeKeeps.lands_release (m' := took) reach L.released (Lands.plain h)
      (ranges_at L.live agree found hg) (unread.unread s st found g hg) (L.midKept h g hg)
      (shares L.live s st found g hg)
  have after : (R.valuedAt m).StackAgrees took [] [] st.frames :=
    ConsumeKeeps.stackAgrees_release (m' := took) L.released (Lands.plain h) ⟨evs, rfl, L.harmless⟩ stays
      (unread.unread s st found) (unread.dests s st found) (fun _ no => by cases no) (fun _ no => by cases no)
      (fun g _ _ n same => (L.apart g.act n same).elim) (fun g _ n => L.apart g.act n) before
  have fresh : ∀ r z ts, mid.root? r = some z → z.targets = some ts →
      ∃ i, lastBind (m.trace ++ evs.toArray) r = some (i, ts, z.support) := by
    intro r z ts root targets
    have ne : r ≠ .binding f.act x := by
      rintro rfl
      rw [L.emptied] at root
      cases root
      cases targets
    have now : m'.store.root? r = some z := by
      rw [L.set, Store.root?_setRoot_other _ _ ne]
      exact root
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt h.next_reached _ _ _ now targets
    rw [L.trace] at last
    simp only [Creation.last_push, Creation.written] at last
    exact ⟨i, last⟩
  have refs : ∀ r z ts, (r, z) ∈ mid.roots → z.targets = some ts →
      ∃ a y, r = .binding a y ∧ ExitFacts.rootsOf ts z.support (ExitFacts.accessible R.order a) := by
    intro r z ts hz targets
    rw [L.taken] at hz
    exact StackOrder.refsIn reach (List.mem_filter.mp hz).1 targets
  rw [L.frames] at after
  obtain ⟨⟨fn', j', b', a', point', body', state, agrees⟩, below⟩ := after
  have point' : R.nodeOf f.point = some (fn', j') := point'
  have body' : R.prog[fn']? = some b' := body'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (L.point.symm.trans point'))
  obtain rfl := Option.some.inj (L.body.symm.trans body')
  have state : R.stateAt fn j = some a' := state
  have agrees : frameAgrees R.lent R.tc (R.val m f) mid (m.trace ++ evs.toArray) (R.rootTy st.frames mid) b f.act [] [] a' = true := by
    rw [L.frames]
    exact agrees
  have below : (R.valuedAt m).SuspendedAgree took st.frames [] f callers := by
    rw [L.frames]
    exact below
  have ranges : rangesWellFormed mid = true := ExitOthers.rangesWellFormed_of_frameAgrees agrees
  have outside : passedRefsOutside mid f.act = true := by
    have parts := agrees
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at parts
    exact parts.1.2.2.1
  have opened := OpenedBinding.opened (name := x) agrees
    (fun held root => by rw [L.emptied] at root; cases root; rfl) (fun _ here => here) (fun _ here => .inl here)
    (fun _ here _ => here)
  obtain ⟨u, tracked⟩ := Creation.tracked_unused fresh
  have install : Creation.Installed u f.act x mid m'.store (m.trace ++ evs.toArray) (some_ v) :=
    ⟨L.set, tracked, outside, L.user h⟩
  have receives : Creation.Receiver (R.rootTy st.frames mid) b a' f.act x tx := by
    refine ⟨L.decl, ?_, L.user h, L.inside a' state⟩
    rw [L.frames]
    simp [SeqRun.rootTy, stackRootTy, L.point, L.body, L.decl]
  have good : Joins.Good (· ≠ SRoot.state x) a' := by
    obtain ⟨_, pass⟩ := Joins.final_pass_for (allow := (· ≠ SRoot.state x)) reach.1.1 reach.1.2.1 L.body
      (fun _ e => by cases e) (Creation.formation_roots_own reach.1.2.2.2.1 L.body L.decl)
    have ins := Realized.ins_of_stateAt L.body state
    have inside := (TargetIdentities.analysis_input ins).1
    rw [(pass.atNode inside).before] at ins
    have here := (pass.goodAt inside).1
    rw [Option.some.inj (Option.some.inj ins)] at here
    exact here
  have whole : Creation.WholeTargets R.tc (R.val m f) mid f.act a' x :=
    Creation.wholeTargets_of_clear good (fun _ away => away) fun z hz valid held root =>
      (L.clears f callers L.frames fn j a' L.point state z hz valid held ((L.binding _ _).symm.trans root)).1
  have running := install.agrees receives L.fit whole opened s a L.trace
  have types := L.types h
  have older := L.older h
  have waits : (R.valuedAt m).SuspendedAgree m' st.frames [] f callers := by
    refine localWriteBelow (R := R) (m := m) (x := took) (y := m') (s := s) (a := a) (name := x) (v := some_ v)
      (d := Place.binding f.act x) (extra := []) (fun _ no => by cases no) rfl (L.user h) L.set L.trace
      (.of_accessible refs _) (.of_accessible refs _) (fun r z ts root targets => ?_) ranges types older below
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt h.next_reached _ _ _ root targets
    exact ⟨i, last⟩
  rw [L.frames] at running types waits ⊢
  refine ⟨?_, ?_⟩
  · refine frameAgreesAt_of_valued h.carries reach.2.2.1 goes found L.frames (L.own h) L.frames rfl L.point L.body state ?_
    rw [types]
    exact running
  · exact (suspendedAgree_after h.carries reach.2.2.1 goes found L.frames (L.own h) L.frames _ _).mp waits

/-! ## The shared targets -/

/-- What the closing strand's frames share stays shared. -/
theorem stack_shares (h : R.StepFrom m s st m') :
    ∀ g ∈ st.frames, Keeps R (R.val m g) m'.store st.frames g := by
  obtain ⟨reach, agree, found, _, shares, _⟩ := id h
  have wf : rangesWellFormed m.store = true :=
    ranges_at L.live agree found (g := f) (by rw [L.frames]; exact List.mem_cons_self)
  have wfMid := L.midRanges wf
  have free : ∀ g ∈ st.frames, ∀ r, Named R m.store g r → ExitFacts.accessible R.order g.act r ∧ r ≠ k.root o := by
    intro g hg r named
    exact ⟨(named_at reach L.live found hg named).1,
      ConsumeKeeps.unread_ne ((L.unread h).unread s st found g hg) named⟩
  have typesMid : R.rootTy st.frames mid = R.rootTy st.frames m.store := rootTy_same fun g _ n => L.binding g.act n
  have between : ∀ g ∈ st.frames, Keeps R (R.val m g) mid st.frames g := fun g hg =>
    Keeps.kept reach wf (.of_same fun n => L.binding g.act n) (L.midKept h g hg)
      (fun r _ named => L.released.root r (free g hg r named).2)
      (fun r _ _ => congrFun typesMid r) (shares L.live s st found g hg)
  have back : ∀ g ∈ st.frames, ∀ r, Named R mid g r → ExitFacts.accessible R.order g.act r := by
    rintro g hg r ⟨y, held, ts, root, rest⟩
    rw [L.binding] at root
    exact (free g hg r ⟨y, held, ts, root, rest⟩).1
  have types := L.types h
  intro g hg
  rw [L.frames] at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · -- the frame the close ran in
    obtain ⟨fn', j', b', a', G, point', body', state, shared⟩ :=
      between g (by rw [L.frames]; exact List.mem_cons_self)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (L.point.symm.trans point'))
    obtain rfl := Option.some.inj (L.body.symm.trans body')
    have law : LawfulCells R.tc := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
      exact law
    have off : ∀ n held ts, mid.root? (.binding g.act n) = some held → held.targets = some ts →
        (Place.binding g.act x).root ≠ .binding g.act n := by
      intro n held ts root targets same
      rw [← (Root.binding.inj same).2, L.emptied] at root
      cases root
      cases targets
    have plain : ∀ y : Held, some (Held.owned (some_ v)) = some y → y.targets = none := fun y eq => by
      cases eq
      rfl
    have refs : RefsKept mid m'.store g.act := .of_put L.put plain off
    have typed : R.rootTy st.frames mid (.binding g.act x) = some tx := by
      rw [L.frames]
      simp [SeqRun.rootTy, stackRootTy, L.point, L.body, L.decl]
    have place : typedAt R.tc mid (R.rootTy st.frames mid) tx (Place.binding g.act x) = true := by
      simp [typedAt, Place.binding, typed, typeUnder, Place.covers]
    have clears : ∀ z ∈ a'.holders, z.invalid = none → ∀ held, mid.root? (.binding g.act z.name) = some held →
        held.selectsInside (Place.binding g.act x) = false ∧
          ∀ q ∈ held.selectors, (Place.binding g.act x).covers q = false := fun z hz valid held root =>
      L.clears g callers L.frames fn j a' L.point state z hz valid held ((L.binding _ _).symm.trans root)
    refine ⟨fn, j, b, a', G, L.point, L.body, state, frame_of_holders (fun z hz valid => ?_)
      (apart_kept refs shared.2.2)⟩
    · rw [types]
      exact (holder_of_frame shared hz valid).put (fun _ => rfl) law (WaitingKept.state_paths reach L.body state z hz)
        wfMid L.put plain (fun c eq => by cases eq) rfl place (fun held root => (clears z hz valid held root).1)
        (fun held root q hq _ => (clears z hz valid held root).2 q hq) off
  · -- a frame that waits below it reads no binding of it
    have mem : g ∈ st.frames := by rw [L.frames]; exact List.mem_cons_of_mem _ hg
    have same : ∀ r, ExitFacts.accessible R.order g.act r → m'.store.root? r = mid.root? r := by
      intro r reached
      rw [L.set]
      refine Store.root?_setRoot_other _ _ ?_
      rintro rfl
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (L.older h g hg) (ExitFacts.accessible.le reached))
    exact Keeps.kept reach wfMid (.of_same fun n => same _ ExitFacts.accessible.self)
      (.of_all fun q => (L.midFrozen q).symm) (fun r _ named => same r (back g mem r named)) (fun r _ _ => congrFun types r) (between g mem)

end Lands

/-- The end of life a close owes keeps the invariant. -/
theorem delivery_agrees {d : Place} {tail : List Pending} (h : R.StepFrom m s st m')
    (hp : st.pending = .endOfLife o (some d) :: tail) : R.AllAgree m' := by
  obtain ⟨f, callers, x, tx, fn, j, b, k, v, mid, evs, a, L⟩ := lands h hp
  obtain ⟨reach, agree, found, _, _, _, _, goes⟩ := id h
  refine ⟨ExitHistory.recording h.next_reached, fun _ t y hy => ?_⟩
  rcases strand_after L.strands (show st.id = s from ExitOthers.strand_id found) hy with ⟨_, rfl⟩ | ⟨ne, before⟩
  · have stack := L.stack_agrees h
    have quiet : ({ st with steps := st.steps + 1, pending := [] } : Strand P).awaited = [] := L.quiet
    rw [quiet]
    exact stack
  · have old := agree.2 L.live t y before
    cases frames : y.frames with
    | nil => exact True.intro
    | cons g rest =>
      have wf : rangesWellFormed m.store = true :=
        ranges_at L.live agree before (g := g) (by rw [frames]; exact List.mem_cons_self)
      rw [← frames]
      have same := OtherStrands.other_reads_kept h ne before (by rw [frames]; simp)
      refine ExitOthers.stackAgrees_of_unread stateRootsHeld reach h.carries L.live goes before hy rfl
        (FrozenFrames.still_step h before same.root) same wf ((L.ranges wf).trans wf.symm)
        ⟨evs, [⟨s, Creation.written (Place.binding f.act x), a, false⟩], ?_, fun e he => ?_, fun e he => ?_⟩ old
      · rw [L.trace]
        apply Array.ext'
        simp
      · exact OwedRetire.evApart_of_harmless (L.harmless e he) (L.away t y before)
      · rw [List.mem_singleton.mp he]
        have own : R.order.home f.act.1 = s := (ExitHistory.frame_ids reach L.live (List.mem_of_find?_eq_some found) f
          (by rw [L.frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
        refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩
        have e : EvKind.access { kind := .write, place := Place.binding f.act x } = .access w := e
        cases e
        exact OwedRetire.own_unread own ne

/-- The end of life a close owes keeps the shared targets. -/
theorem delivery_shares {d : Place} {tail : List Pending} (h : R.StepFrom m s st m')
    (hp : st.pending = .endOfLife o (some d) :: tail) : R.AllShare m' := by
  obtain ⟨f, callers, x, tx, fn, j, b, k, v, mid, evs, a, L⟩ := lands h hp
  obtain ⟨reach, agree, found, _, shares, _, _, goes⟩ := id h
  intro _ t y hy g mem
  have wf : rangesWellFormed m.store = true :=
    ranges_at L.live agree found (g := f) (by rw [L.frames]; exact List.mem_cons_self)
  rcases strand_after L.strands (show st.id = s from ExitOthers.strand_id found) hy with ⟨rfl, rfl⟩ | ⟨ne, before⟩
  · refine (L.stack_shares h g mem).land reach (L.ranges wf)
      (SharesKept.carried reach h.carries goes found hy L.frames L.frames rfl ?_)
    have mem : g ∈ st.frames := mem
    rw [L.frames] at mem
    rcases List.mem_cons.mp mem with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩
  · exact others_keep reach h.carries goes L.live agree shares before hy rfl (L.ranges wf)
      (OtherStrands.other_reads_kept h ne before (List.ne_nil_of_mem mem)).root
      (FrozenFrames.step_kept h t y before) g mem

end Delivery
end Kernel
