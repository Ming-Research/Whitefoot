module

public import Whitefoot.OwnProofs.StackLocal
public import Whitefoot.OwnProofs.ExitSeparate
public import Whitefoot.Reachability
public import Whitefoot.OwnProofs.RowOperands

/-!
# A stack no root of which a step changes (#1586)

A strand `t` reads bindings of its own activations, constants and the states
it holds. Where the store after a step agrees with the one before it at every
root `t` reads, the events the step adds name none of them, and range
references stay well formed, `t`'s stack keeps the frame invariant
(`ExitOthers.stackAgrees_kept`, by `StrandLocal.stackAgrees_local`).
`OwnProofs/OtherStrands.lean` gives those premises for every step of another
strand.
-/

@[expose] public section


namespace Kernel
namespace ExitOthers

open StrandLocal ExitSeparate

variable {P : Type}

theorem strand_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) :
    st.id = s := by
  unfold Machine.strand? at h
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

theorem commit_strand? (m : Machine P) (e : List Effect) (t : StrandId) :
    (commit m e).strand? t = m.strand? t := by
  unfold Machine.strand?
  rfl

theorem emit_strand? (m : Machine P) (y : StrandId) (ks : List EvKind) (t : StrandId) :
    (m.emit y ks).strand? t = m.strand? t := by
  unfold Machine.strand?
  simp only [Machine.emit_strands]

theorem afterRow_strand? (m : Machine P) (y : StrandId) (store : Store) (evs : List RowEvent)
    (t : StrandId) : (m.afterRow y store evs).strand? t = m.strand? t := by
  unfold Machine.afterRow Machine.strand?
  simp only [Machine.noteClaims_strands, Machine.emit_strands]

theorem strand?_set_of_id {m : Machine P} {s t : StrandId} {st' : Strand P} (hid : st'.id = s)
    (hne : t ≠ s) : (m.setStrand st').strand? t = m.strand? t :=
  FrameStep.strand?_setStrand_other m (fun e => hne (e.trans hid))

/-- The step of a scope exit changes no strand but the one that takes it. -/
theorem exit_other {C : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
    {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hp : st.pending = [])
    (hmode : st.mode = .run) (hfr : st.frames = f :: callers)
    (res : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.scopeExit es rs n))
    (step : stepBy c env m s = some m') : ∀ t, t ≠ s → m'.strand? t = m.strand? t := by
  intro t hne
  have hid : st.id = s := strand_id hs
  obtain ⟨u, e, hu⟩ := stepBy_next step
  have eq : m' = commit u e := by
    unfold stepBy at step
    simp only [hu] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst eq
  obtain ⟨_, ⟨st0, hs0, hc⟩, hex⟩ := stepStrand_next_shape hu
  have e0 : st = st0 := Option.some.inj (hs.symm.trans hs0)
  subst e0
  rw [stepStrand_row hend hs hc hex hp hmode] at hu
  unfold rowStep at hu
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [hreach] at hu
  simp only [hfr, res] at hu
  rw [← Machine.afterStampedRow_eq m st.id store evs] at hu
  simp only [applyControl] at hu
  have kept : ∀ stamp, (m.afterStampedRow st.id store evs stamp).strand? t = m.strand? t := fun stamp => by
    unfold Machine.strand?
    rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]
  split at hu
  · cases hu
    split
    · exact (commit_strand? _ _ _).trans ((strand?_set_of_id (by exact hid) hne).trans (kept _))
    · exact (commit_strand? _ _ _).trans
        ((strand?_set_of_id (by exact hid) hne).trans
          ((emit_strand? _ _ _ _).trans (kept _)))
  · cases hu

/-! ## The events a step adds -/

theorem evApart_of_rowApart {Z : Root → Prop} {e : Event} {ev : RowEvent} (hr : RowApart Z ev)
    (hk : e.kind = ev.toEvKind) : EvApart Z e := by
  cases ev with
  | access a v =>
    simp only [RowEvent.toEvKind] at hk
    refine ⟨?_, ?_, ?_, fun o h => (by rw [hk] at h; cases h),
      fun w h => (by rw [hk] at h; cases h)⟩
    · intro q ts b h
      rw [hk] at h
      cases h
    · intro a' h hk'
      rw [hk] at h
      cases h
      exact hr hk'
    · intro rs h
      rw [hk] at h
      cases h
  | refBind r ts b =>
    simp only [RowEvent.toEvKind] at hk
    refine ⟨?_, ?_, ?_, fun o h => (by rw [hk] at h; cases h),
      fun w h => (by rw [hk] at h; cases h)⟩
    · intro q ts' b' h
      rw [hk] at h
      cases h
      exact hr
    · intro a' h _
      rw [hk] at h
      cases h
    · intro rs h
      rw [hk] at h
      cases h

theorem evApart_scopeEnd {Z : Root → Prop} {e : Event} {es : List Root} (hk : e.kind = .scopeEnd es)
    (hz : ∀ x ∈ es, ¬ Z x) : EvApart Z e := by
  refine ⟨?_, ?_, ?_, fun o h => (by rw [hk] at h; cases h),
      fun w h => (by rw [hk] at h; cases h)⟩
  · intro q ts b h
    rw [hk] at h
    cases h
  · intro a' h _
    rw [hk] at h
    cases h
  · intro rs h
    rw [hk] at h
    cases h
    exact hz

/-! ## What the step keeps of the store as a whole -/

variable {Ty : Type} [DecidableEq Ty]

theorem rangesWellFormed_of_frameAgrees {lent : ObjId → Bool} {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {trace : History} {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place}
    {a : AState Ty} {waiting : List (String × Place)}
    (h : frameAgrees lent tc val store trace rt b act holes releasing a waiting = true) :
    rangesWellFormed store = true := by
  unfold frameAgrees at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, hE⟩⟩, _⟩ := h
  unfold heldWellFormed at hE
  simp only [Bool.and_eq_true] at hE
  exact hE.2

/-- The node of a row has an input and an output state. -/
theorem row_node {C : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty}
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) :
    ∃ node a o, b.nodes[j]? = some node ∧ R.stateAt fn j = some a ∧
      R.outAt fn j = some o := by
  have hz := realizes_at_node reach.1 run hn
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b', hb', hi, hnd, rfl⟩ := nodeAt?_some hat
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
  exact ⟨node, _, _, hnd, Realized.stateAt_of (R := R) hb hi,
    SeqRun.outAt_of (R := R) hb (pass.atNode lt).after⟩

/-- Whether a waiting call can install its result at a place reads the store
only under the place's root. -/
theorem pendingPosition_same {Z : Root → Prop} {s s' : Store} (h : SameOn Z s s') {tc : TypeCells Ty}
    {rt : Root → Option Ty} {t : Ty} {d : Place} (hz : Z d.root) :
    pendingPosition tc s' rt t d = pendingPosition tc s rt t d := by
  have hst : ∀ path, RowEdit.storageAt tc s' rt ⟨d.root, path⟩ = RowEdit.storageAt tc s rt ⟨d.root, path⟩ :=
    fun _ => RowOperands.storageAt_congr (h.root _ hz) rfl
  have hde : ∀ path, descriptor s' ⟨d.root, path⟩ = descriptor s ⟨d.root, path⟩ :=
    fun _ => descriptor_same h (q := ⟨d.root, _⟩) hz
  have hla : lastPart s' d = lastPart s d := by
    unfold lastPart
    rw [h.get? _ hz]
  simp only [pendingPosition, slotFilled, typedAt_congr h hz, hst, hde, hla]

/-- A waiting frame keeps ready the places the frame above it saved for its
return, where the store agrees at the bindings of the frames, and at those of
these places in no frozen value, as a place ready for a result is. -/
theorem pendingHeld_roots {C : Type} {R : SeqRun C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {Z : Root → Prop} (hSame : SameOn Z m.store m'.store)
    (hframes : ∀ g ∈ frames, ∀ n, Z (.binding g.act n))
    (hdests : ∀ above ∈ frames, ∀ d ∈ above.dests, d.root.isFrozen = false → Z d.root) :
    ∀ g ∈ frames, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ frames) →
      R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above := by
  intro g hg above habove rest holes hrest ⟨⟨fn, j, b, a, hn, hb, hs, hfree⟩, hpend, distinct⟩
  refine ⟨⟨fn, j, b, a, hn, hb, hs, fun z hz hinv x hx => ?_⟩, fun i d hd => ?_, distinct⟩
  · rw [hSame.root _ (hframes g hg z.name)] at hx
    exact hfree z hz hinv x hx
  · obtain ⟨fa, b', t', h1, h2, h3, hpos⟩ := hpend i d hd
    refine ⟨fa, b', t', h1, h2, h3, ?_⟩
    have hsub : ∀ x ∈ g :: rest, x ∈ frames := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hrest x hx
    have hrt : R.rootTy (g :: rest) m'.store = R.rootTy (g :: rest) m.store :=
      stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) hSame (g :: rest)
        (fun x hx => .of_all (hframes x (hsub x hx)))
    rw [hrt, pendingPosition_same hSame
      (hdests above habove d (List.mem_of_getElem? hd) (pending_unfrozen hpos))]
    exact hpos

/-- `pendingHeld_roots` where the store agrees at every root the strand
reads. -/
theorem pendingHeld_local {C : Type} {R : SeqRun C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {id : StrandId} {holding : List ObjId} (hSame : SameOn (Readable R.order.home id holding) m.store m'.store)
    (hids : ∀ g ∈ frames, R.order.home g.act.1 = id)
    (hdests : ∀ above ∈ frames, ∀ d ∈ above.dests, Readable R.order.home id holding d.root) :
    ∀ g ∈ frames, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ frames) →
      R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above :=
  pendingHeld_roots hSame (fun g hg _ => hids g hg) (fun above h d hd _ => hdests above h d hd)

end ExitOthers

open StrandLocal ExitSeparate

/-- A strand reads each place outside frozen values a frame of it saved for its return. -/
theorem ExitOthers.dests_readable {now : Prop} {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m : Machine P} {t : StrandId} {other : Strand P} (states : StateRootsHeld) {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (live : m.ended = none) (found : m.strand? t = some other) :
    ∀ above ∈ other.frames, ∀ d ∈ above.dests, d.root.isFrozen = false → Readable R.order.home t other.holding d.root := by
  intro above here d saved nf
  have mem : other ∈ m.strands := List.mem_of_find?_eq_some found
  have near := (StackOrder.destsBelow reach mem above here d saved).1
  have held := (states C P Ty R m t other reach live found above here).1 d saved
  have id := (ExitHistory.frame_ids reach live mem above here).trans (ExitOthers.strand_id found)
  cases root : d.root with
  | binding a x =>
    rw [root] at near
    exact near.1.trans id
  | constant c => exact True.intro
  | state o =>
    rw [root] at held
    exact held
  | frozen o =>
    rw [root] at nf
    cases nf
  | word o =>
    rw [root] at near
    exact near.elim

/-- The agreement of the frames of a strand `t` carries to a machine whose
store agrees with `m`'s at roots `Z` that include every one the frames reach,
whose trace adds events apart from those roots, and which gives each frame a
valuation that carries the one it had, where what the frames name of frozen values stays (`FrozenStill`). No step
need lead there: the statement
is of a store and a trace. -/
theorem ExitOthers.stackAgrees_roots {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {v : Machine P → Frame P → Valuation} {m m' : Machine P} {t : StrandId} {other : Strand P} {Z : Root → Prop}
    {holes releasing : List Place} (states : StateRootsHeld) (reach : R.Reached m) (hend : m.ended = none)
    (hother : m.strand? t = some other) (still : FrozenStill R (v m) m m' other.frames) (single : (m'.store.roots.map (·.1)).Nodup)
    (hSame : SameOn Z m.store m'.store) (hwalk : WalkFacts Z m.store)
    (hz : ∀ g ∈ other.frames, ∀ r, r.isFrozen = false → ExitFacts.accessible R.order g.act r → ExitFacts.stateHeld other.holding r → Z r)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart Z e) ∧ ∀ e ∈ new1, EvApart Z e)
    (hval : ∀ g ∈ other.frames, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      v m' g = v m g ∨ CapturesCarried R.tc (reboundAt b j) a (v m g) (v m' g) m'.store g.act)
    (old : ({ R with val := v } : SeqRun C P Ty).StackAgrees m holes releasing other.frames) :
    ({ R with val := v } : SeqRun C P Ty).StackAgrees m' holes releasing other.frames := by
  have wf0 := reach.2.2.1.wellFormed
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have hframes : ∀ g ∈ other.frames, ∀ n, Z (.binding g.act n) := fun g hg _ => hz g hg _ rfl .self trivial
  have origins := (exitStackOrigins C P Ty R m t other reach hend hother).2.2
  have stateF := states C P Ty R m t other reach hend hother
  have hP := pendingHeld_roots (R := { R with val := v }) hSame hframes
    fun above habove d saved nf =>
      hz above habove _ nf (StackOrder.destsBelow reach memT above habove d saved).1 ((stateF above habove).1 d saved)
  refine stackAgrees_local (R := { R with val := v }) other.frames ?_ ?_ hP old
  · intro g hg holed rel ha
    exact frameAgreesAt_local (R := { R with val := v }) (holding := other.holding) hSame
      ⟨still.lent, still.kept, still.lands, still.apart⟩ hg wf0.2.1 single hwalk
      hframes hg (hz g hg) hrange (origins g hg) (stateF g hg).2 hnew (hval g hg) ha
  · intro g hg above habove hw
    exact waitsHeldAt_local (R := { R with val := v }) hSame (hframes g hg) (hframes above habove) hw

/-- `stackAgrees_roots` where the store agrees at every root `t` reads. -/
theorem ExitOthers.stackAgrees_unread {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {v : Machine P → Frame P → Valuation} {m m' : Machine P} {t : StrandId} {other : Strand P}
    {holes releasing : List Place} (states : StateRootsHeld) (reach : R.Reached m) (hend : m.ended = none)
    (hother : m.strand? t = some other) (still : FrozenStill R (v m) m m' other.frames) (single : (m'.store.roots.map (·.1)).Nodup)
    (hSame : SameOn (Readable R.order.home t other.holding) m.store m'.store)
    (hrangeOld : rangesWellFormed m.store = true)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Readable R.order.home t other.holding) e) ∧
      ∀ e ∈ new1, EvApart (Readable R.order.home t other.holding) e)
    (hval : ∀ g ∈ other.frames, ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
      R.stateAt fn j = some a →
      v m' g = v m g ∨ CapturesCarried R.tc (reboundAt b j) a (v m g) (v m' g) m'.store g.act)
    (old : ({ R with val := v } : SeqRun C P Ty).StackAgrees m holes releasing other.frames) :
    ({ R with val := v } : SeqRun C P Ty).StackAgrees m' holes releasing other.frames := by
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have hids : ∀ g ∈ other.frames, R.order.home g.act.1 = t :=
    fun g hg => (ExitHistory.frame_ids reach hend memT g hg).trans (ExitOthers.strand_id hother)
  exact stackAgrees_roots states reach hend hother still single hSame (walkFacts_readable reach t other.holding hrangeOld)
    (fun g hg => readable_of_accessible (hids g hg)) hrange hnew hval old

/-- A step keeps the agreement of a strand `t` whose frames it leaves as they
were, where the store agrees before and after at every root `t` reads, the
events the step adds are apart from those roots, what its frames name of frozen
values stays, and the range references stay well formed. -/
theorem ExitOthers.stackAgrees_kept {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m m' : Machine P} {src : StepSource} {t : StrandId} {other other' : Strand P} {holes releasing : List Place}
    (states : StateRootsHeld) (reach : R.Reached m) (carries : R.Carries m src m') (hend : m.ended = none)
    (goes : src ≠ .terminate)
    (step : R.Goes m src m') (hother : m.strand? t = some other)
    (hother' : m'.strand? t = some other') (hfr : other'.frames = other.frames)
    (still : FrozenStill R (R.val m) m m' other.frames)
    (hSame : SameOn (Readable R.order.home t other.holding) m.store m'.store)
    (hrangeOld : rangesWellFormed m.store = true)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Readable R.order.home t other.holding) e) ∧
      ∀ e ∈ new1, EvApart (Readable R.order.home t other.holding) e)
    (old : R.StackAgrees m holes releasing other.frames) : R.StackAgrees m' holes releasing other.frames := by
  have reach' : R.At m' :=
    reach.2.2.1.tail step
  exact ExitOthers.stackAgrees_unread (R := R) (v := R.val) states reach hend hother still
    reach'.wellFormed.2.1 hSame hrangeOld hrange hnew
    (val_of_kept (R := R) carries reach.2.2.1 goes step hother hother' hfr) old

/-- `stackAgrees_kept` at a step of a strand. -/
theorem ExitOthers.stackAgrees_of_unread {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {m m' : Machine P} {s t : StrandId} {other other' : Strand P} {holes releasing : List Place}
    (states : StateRootsHeld) (reach : R.Reached m) (carries : R.Carries m (.strand s) m') (hend : m.ended = none)
    (step : R.Goes m (.strand s) m') (hother : m.strand? t = some other)
    (hother' : m'.strand? t = some other') (hfr : other'.frames = other.frames)
    (still : FrozenStill R (R.val m) m m' other.frames)
    (hSame : SameOn (Readable R.order.home t other.holding) m.store m'.store)
    (hrangeOld : rangesWellFormed m.store = true)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Readable R.order.home t other.holding) e) ∧
      ∀ e ∈ new1, EvApart (Readable R.order.home t other.holding) e)
    (old : R.StackAgrees m holes releasing other.frames) : R.StackAgrees m' holes releasing other.frames :=
  ExitOthers.stackAgrees_kept (src := .strand s) states reach carries hend (fun h => nomatch h) step hother hother' hfr still hSame
    hrangeOld hrange hnew old

namespace SharesKept
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
  {g : Frame P}

/-- The store of a reached machine whose strand has a frame holds only range
references with distinct slots of their base. -/
theorem ranges_at (live : m.ended = none) (agree : R.AllAgree m) (hs : m.strand? s = some st)
    (mem : g ∈ st.frames) : rangesWellFormed m.store = true := by
  have all := agree.2 live s st hs
  cases stack : st.frames with
  | nil => rw [stack] at mem; cases mem
  | cons f rest =>
    rw [stack] at all
    obtain ⟨⟨_, _, _, _, _, _, _, held⟩, _⟩ := all
    exact ExitOthers.rangesWellFormed_of_frameAgrees held

end SharesKept

end Kernel
