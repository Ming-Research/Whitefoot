import Whitefoot.OwnProofs.StackLocal
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.Reachability
import Whitefoot.OwnProofs.RowTailSelections

/-!
# The other strands' stacks at a scope exit (#1586)

A step of strand `s` that leaves scope runs the running frame's row and emits
the scope's end. The row writes under bindings of activations of `s`, constants
and states `s` holds; another strand `t` reads bindings of its own
activations, constants and the states it holds, and holds none of what `s`
holds [SHARE-3]. So the store after the step agrees with the one before it at
every root `t` reads (`ExitSeparate.exit_writes_apart`), the events the step
adds name none of them, and `t`'s stack keeps the frame invariant
(`StrandLocal.stackAgrees_local`). The one fact of the store as a whole the
invariant reads, that every range reference holds distinct slots of its base,
is kept by the step's own frame, from `RowEventsAgreeShared`.
-/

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
    {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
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
  simp only [applyControl] at hu
  split at hu
  · cases hu
    split
    · exact (commit_strand? _ _ _).trans
        ((strand?_set_of_id (by exact hid) hne).trans (afterRow_strand? m st.id store evs t))
    · exact (commit_strand? _ _ _).trans
        ((strand?_set_of_id (by exact hid) hne).trans
          ((emit_strand? _ _ _ _).trans (afterRow_strand? m st.id store evs t)))
  · cases hu

/-! ## The events a step adds -/

theorem evApart_of_rowApart {Z : Root → Prop} {e : Event} {ev : RowEvent} (hr : RowApart Z ev)
    (hk : e.kind = ev.toEvKind) : EvApart Z e := by
  cases ev with
  | access a v =>
    simp only [RowEvent.toEvKind] at hk
    refine ⟨?_, ?_, ?_⟩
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
    refine ⟨?_, ?_, ?_⟩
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
  refine ⟨?_, ?_, ?_⟩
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

theorem rangesWellFormed_of_frameAgrees {tc : TypeCells Ty} {val : Valuation} {store : Store}
    {trace : History} {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place}
    {a : AState Ty} {waiting : Option (String × Place)}
    (h : frameAgrees tc val store trace rt b act holes releasing a waiting = true) :
    rangesWellFormed store = true := by
  unfold frameAgrees at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, hE⟩⟩, _⟩ := h
  unfold heldWellFormed at hE
  simp only [Bool.and_eq_true] at hE
  exact hE.2

/-- The node of a row whose control is no jump is an ordinary one, and has an
input and an output state. -/
theorem row_node {C : Type} [Code C P] {R : Realized C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl) (plain : ∀ n, ctl ≠ .goto n) {fn j : Nat} {b : Body Ty}
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) :
    ∃ node a o, b.nodes[j]? = some node ∧ node.transfers = false ∧ R.stateAt fn j = some a ∧
      R.outAt fn j = some o := by
  obtain ⟨fn', j', pt, hz⟩ := realizes_at reach.1 run
  obtain ⟨fg, ik⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans hn))
  subst fg
  subst ik
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', hb', hi, hnd, rfl⟩ := nodeAt?_some hat
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  have ordinary : node.transfers = false := by
    cases ht : node.transfers with
    | false => rfl
    | true =>
      have single := SelfTransfer.singleton reach.1.2.2.2.1 hb hnd formed ht
      simp only [stepActs, Bool.and_eq_true] at acts
      have control := acts.2
      unfold controlMatches at control
      generalize nodeReleases (ctxAt R.tc (R.pr fn') b' j') input node.evs = pair at control
      obtain ⟨_, _⟩ := pair
      cases ctl <;> try simp [single] at control
      case create kind walk value dest n => cases kind <;> simp at control
      case scopeExit => simp [Ev.goesOn, Ev.endsStep] at control
      case goto n => exact (plain n rfl).elim
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hnd
  exact ⟨node, _, _, hnd, ordinary, Realized.stateAt_of (R := R) hb hi,
    Realized.outAt_of (R := R) hb (pass.atNode lt).after⟩

/-- The node a scope exit's row runs is an ordinary one, and has an output state. -/
theorem scopeExit_node {C : Type} [Code C P] {R : Realized C P Ty} {m : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent}
    {ends : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs (.scopeExit ends rs n)) {fn j : Nat} {b : Body Ty}
    (hn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) :
    ∃ node o, b.nodes[j]? = some node ∧ node.transfers = false ∧ R.outAt fn j = some o := by
  obtain ⟨node, _, o, atNode, ordinary, _, out⟩ := row_node reach run res (fun _ h => by cases h) hn hb
  exact ⟨node, o, atNode, ordinary, out⟩

/-- Whether a waiting call can install its result at a place reads the store
only under the place's root. -/
theorem pendingPosition_same {Z : Root → Prop} {s s' : Store} (h : SameOn Z s s') {tc : TypeCells Ty}
    {rt : Root → Option Ty} {t : Ty} {d : Place} (hz : Z d.root) :
    pendingPosition tc s' rt t d = pendingPosition tc s rt t d := by
  have hst : ∀ path, RowEdit.storageAt tc s' rt ⟨d.root, path⟩ = RowEdit.storageAt tc s rt ⟨d.root, path⟩ :=
    fun _ => RowTail.storageAt_congr (h.root _ hz) rfl
  have hde : ∀ path, descriptor s' ⟨d.root, path⟩ = descriptor s ⟨d.root, path⟩ :=
    fun _ => descriptor_same h (q := ⟨d.root, _⟩) hz
  simp only [pendingPosition, slotFilled, typedAt_congr h hz, hst, hde]

/-- A waiting frame keeps ready the places the frame above it saved for its
return, where the store agrees at every root the strand reads and the states
those places lie in are held. -/
theorem pendingHeld_local {C : Type} {R : Realized C P Ty} {m m' : Machine P} {frames : List (Frame P)}
    {id : StrandId} {holding : List ObjId} (hSame : SameOn (Readable id holding) m.store m'.store)
    (hids : ∀ g ∈ frames, g.act.1 = id)
    (hdests : ∀ above ∈ frames, ∀ d ∈ above.dests, ExitFacts.stateHeld holding d.root) :
    ∀ g ∈ frames, ∀ above ∈ frames, ∀ rest holes, (∀ x ∈ rest, x ∈ frames) →
      R.PendingHeld m g rest holes above → R.PendingHeld m' g rest holes above := by
  have hframes : ∀ g ∈ frames, ∀ n, Readable id holding (.binding g.act n) :=
    fun g hg _ => hids g hg
  intro g hg above habove rest holes hrest ⟨⟨fn, j, b, a, hn, hb, hs, hfree⟩, hpend⟩
  refine ⟨⟨fn, j, b, a, hn, hb, hs, fun z hz hinv x hx => ?_⟩, fun d hd => ?_⟩
  · rw [hSame.root _ (hframes g hg z.name)] at hx
    exact hfree z hz hinv x hx
  · obtain ⟨fa, ja, b', t', h1, h2, h3, hpos⟩ := hpend d hd
    refine ⟨fa, ja, b', t', h1, h2, h3, ?_⟩
    have hsub : ∀ x ∈ g :: rest, x ∈ frames := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hrest x hx
    have hrt : R.rootTy (g :: rest) m'.store = R.rootTy (g :: rest) m.store :=
      stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) hSame (g :: rest)
        (fun x hx => .of_all (hframes x (hsub x hx)))
    have hdz : Readable id holding d.root := by
      have htyped : typedAt R.tc m.store (R.rootTy (g :: rest) m.store) t' d = true := by
        have hp2 := hpos
        simp only [pendingPosition, Bool.and_eq_true] at hp2
        exact hp2.1
      rcases typedAt_stack_root (prog := R.prog) (nodeOf := R.nodeOf) (frames := g :: rest) htyped with
        ⟨g', hg', n, hroot⟩ | ⟨c, hroot⟩ | ⟨o, hroot⟩
      · rw [hroot]
        exact hframes g' (hsub g' hg') n
      · rw [hroot]
        exact trivial
      · have held := hdests above habove d hd
        rw [hroot] at held ⊢
        exact held
    rw [hrt, pendingPosition_same hSame hdz]
    exact hpos

end ExitOthers

open StrandLocal ExitSeparate

/-- A step keeps the agreement of a strand `t` whose frames it leaves as they
were, where the store agrees before and after at every root `t` reads, the
events the step adds are apart from those roots, and the range references stay
well formed. -/
theorem ExitOthers.stackAgrees_of_unread {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m m' : Machine P} {s t : StrandId} {other other' : Strand P} {releasing : List Place}
    (states : StateRootsHeld) (reach : R.Reached m) (hend : m.ended = none)
    (step : stepBy R.code R.env m s = some m') (hother : m.strand? t = some other)
    (hother' : m'.strand? t = some other') (hfr : other'.frames = other.frames)
    (hSame : SameOn (Readable t other.holding) m.store m'.store)
    (hrangeOld : rangesWellFormed m.store = true)
    (hrange : rangesWellFormed m'.store = rangesWellFormed m.store)
    (hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Readable t other.holding) e) ∧
      ∀ e ∈ new1, EvApart (Readable t other.holding) e)
    (old : R.StackAgrees m releasing other.frames) : R.StackAgrees m' releasing other.frames := by
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have hids : ∀ g ∈ other.frames, g.act.1 = t :=
    fun g hg => (ExitHistory.frame_ids reach hend memT g hg).trans (ExitOthers.strand_id hother)
  have wf0 := reachableWellFormed C P R.code R.env m reach.2.2.1
  have reach' : Reaches R.code R.env (Machine.start R.code) m' :=
    Reaches.tail (s := StepSource.strand s) reach.2.2.1 step
  have wf1 := reachableWellFormed C P R.code R.env m' reach'
  have hwalk : WalkFacts (Readable t other.holding) m.store :=
    walkFacts_readable reach t other.holding hrangeOld
  have hframes : ∀ g ∈ other.frames, ∀ n, Readable t other.holding (.binding g.act n) :=
    fun g hg _ => hids g hg
  have origins := (exitStackOrigins C P Ty R m t other reach hend hother).2.2
  have stateF := states C P Ty R m t other reach hend hother
  have hval := val_of_kept (R := R) reach.1 reach.2.2.1 step hother hother' hfr
  have hP := pendingHeld_local (R := R) hSame hids fun above habove => (stateF above habove).1
  refine stackAgrees_local other.frames ?_ ?_ hP old
  · intro g hg holes rel ha
    exact frameAgreesAt_local (holding := other.holding) hSame wf0.2.1 wf1.2.1 hwalk hframes hg
      (readable_of_accessible (hids g hg)) hrange (origins g hg) (stateF g hg).2 hnew (hval g hg) ha
  · intro g hg above habove hw
    exact waitsHeldAt_local hSame wf0.2.1 wf1.2.1 (hframes g hg) (hframes above habove) hw

/-- A scope exit's row and scope end keep every other strand's stack in
agreement, where the strands hold distinct states, the states a frame
names are the ones its strand holds, and the row keeps the range references of
the store well formed. -/
theorem otherExitStacksAgree_of_holding (hold : AtomicStackHolds) (states : StateRootsHeld)
    (row : RowEventsAgreeShared) : OtherExitStacksAgree := by
  intro C P Ty _ _ R m m' s st f callers store evs es rs n hstep hp hmode hfr res hend' t other hne hother'
  obtain ⟨reach, agree, hs, step, share, history⟩ := hstep
  have hend : m.ended = none := by
    obtain ⟨u, e, hu⟩ := stepBy_next step
    exact (stepStrand_next_shape hu).1
  have run : RunningFrame R.code R.env m s st f := ⟨reach.2.2.1, hend, hs, hp, hmode, callers, hfr⟩
  have hrec : m.record = true := agree.1
  have res' : execRow st.reach (Code.rowAt R.code f.point f.act) m.store []
      = .ok store evs (.scopeExit es rs n) := res
  obtain ⟨hstore, new1, htrace1, hnew1⟩ := ExitSeparate.exit_step hend hs hp hmode hfr hrec res' step
  have hsameStrand := ExitOthers.exit_other hend hs hp hmode hfr res' step
  have hother0 : m.strand? t = some other := by
    rw [← hsameStrand t hne]
    exact hother'
  have memS : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hids : st.id = s := ExitOthers.strand_id hs
  have hfmem : f ∈ st.frames := by
    rw [hfr]
    exact List.mem_cons_self ..
  have fid : f.act.1 = s := (ExitHistory.frame_ids reach hend memS f hfmem).trans hids
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st memS).within
  obtain ⟨_, _, hexcl⟩ := hold C P Ty R m s st reach hend hs
  have hex : ∀ o ∈ st.holding, o ∉ other.holding := hexcl t other hne hother0
  -- the running frame of the stepping strand
  have sa : R.StackAgrees m [] (f :: callers) := by
    have h0 := agree.2 hend s st hs
    rw [hp, hfr] at h0
    exact h0
  obtain ⟨⟨fn, j, b, a, hn, hb, hst, hag⟩, _⟩ := sa
  have hagS : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a
      = true := by
    rw [hfr]
    exact hag
  have hrangeOld : rangesWellFormed m.store = true := ExitOthers.rangesWellFormed_of_frameAgrees hagS
  -- the row writes nothing the other strand reads
  have agrees : ∃ fn j b a, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
      R.stateAt fn j = some a ∧
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true :=
    ⟨fn, j, b, a, hn, hb, hst, hagS⟩
  have hall := exit_writes_apart reach run res agrees fid within hne hex
  obtain ⟨hsameRow, hevsApart⟩ := row_apart (Z := Readable t other.holding) res' hall
  have hSame : SameOn (Readable t other.holding) m.store m'.store := by
    rw [hstore]
    exact hsameRow
  -- the events the step adds
  have hends : ∀ x ∈ es, ¬ Readable t other.holding x := by
    intro x hx hz
    obtain ⟨y, rfl⟩ := ExitHistory.endingNames reach run res x hx
    have hz' : f.act.1 = t := hz
    exact hne (fid.symm.trans hz').symm
  obtain ⟨new0, htrace0, hnew0⟩ := ExitSeparate.afterRow_new m st.id store evs hrec
  have hnew : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Readable t other.holding) e) ∧
      ∀ e ∈ new1, EvApart (Readable t other.holding) e := by
    refine ⟨new0, new1, ?_, ?_, ?_⟩
    · rw [htrace1, htrace0]
    · intro e he
      obtain ⟨ev, hev, hk⟩ := hnew0 e he
      exact ExitOthers.evApart_of_rowApart (hevsApart ev hev) hk
    · intro e he
      exact ExitOthers.evApart_scopeEnd (hnew1 e he) hends
  -- the store as a whole
  obtain ⟨node, o, hnode, ordinary, ho⟩ := ExitOthers.scopeExit_node reach run res hn hb
  have shares := Realized.shares_of_running share run hn hb hst
  have rowOut := row C P Ty R m s st f fn j b node a o store evs (.scopeExit es rs n) reach run hn hb
    hnode ordinary hst ho hagS shares history res
  have hrangeNew : rangesWellFormed store = true := ExitOthers.rangesWellFormed_of_frameAgrees rowOut
  have hrange : rangesWellFormed m'.store = rangesWellFormed m.store := by
    rw [hstore, hrangeNew, hrangeOld]
  exact ExitOthers.stackAgrees_of_unread states reach hend step hother0 hother' rfl hSame hrangeOld hrange hnew
    (agree.2 hend t other hother0)

end Kernel
