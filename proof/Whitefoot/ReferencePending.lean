module

public import Whitefoot.ReferenceWaiting

/-! # The input retained by a waiting starter

A delivery is indexed by the first activation, the machine's member key
and the receiving activation. The old record belongs to the launch that
created this delivery, even on a later visit to the same source site.
-/

@[expose] public section


namespace Kernel.ReferenceDelivery

open FrameReach

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {src : StepSource} {a : ActId} {d : ReferenceDelivery} {u : StrandId} {r : String}
  {input : Option LastBound}

theorem Waiting.alive (wait : Waiting m a d u) (reach : Reaches c env (Machine.start c) m) :
    a ∈ m.store.acts ∧ d.recipient ∈ m.store.acts := by
  obtain ⟨x, look, active, position⟩ := wait
  have ok := struct_reaches reach
  have alive := ok.alive x (List.mem_of_find?_eq_some look)
  refine ⟨alive a (List.mem_append_left _ active), ?_⟩
  split at position
  · obtain ⟨y, found, _, _, holds⟩ := position
    exact ok.alive y (List.mem_of_find?_eq_some found) _ (List.mem_append_left _ holds)
  · exact alive _ (List.mem_append_left _ position.both.2)

/-- A return of another activation can change the old binding only by
returning that name to this recipient. -/
def Writes (c : SiteCode) (m : Machine SourcePt) (L : Ledger) (src : StepSource)
    (b : ActId) (r : String) : Prop :=
  ∃ f v d, rowFrame? m src = some f ∧ c.siteAt f.point = none ∧
    f.point.caller = some (.member v) ∧ c.hasMember v = true ∧
    f.point.phase = memberReturnPhase ∧ L.owed f.act = some d ∧
    b = v.owner f.act r ∧ v.delivers f.act m.store r = true

theorem keepsBeside (alive : a ∈ m.store.acts)
    (other : ∀ f, rowFrame? m src = some f → a ≠ f.act)
    (apart : ¬Writes c.code m L src a r) :
    (L.step c.code m src n).refs a r = L.refs a r := by
  unfold Ledger.step Ledger.stepIn Ledger.stepFrame
  split
  · cases frame : rowFrame? m src with
    | none => rfl
    | some f =>
      have other := other f frame
      dsimp only
      split
      · exact ite_eq_left alive
      · dsimp only
        rw [ite_eq_left alive]
        unfold Ledger.row
        split
        · split <;> simp [Ledger.leave, other]
        · rename_i away
          split
          · rename_i v role
            split
            · rename_i returning
              obtain ⟨valid, last⟩ := Bool.and_eq_true_iff.mp returning
              split
              · rename_i debt due
                exact ite_eq_right fun h =>
                  apart ⟨f, v, debt, frame, away, role, valid, eq_of_beq last, due, h.1, h.2⟩
              · rfl
            · simp [Ledger.ordinary, other]
          · simp [Ledger.ordinary, other]
  · rfl

theorem Waiting.keeps (wait : Waiting m a d u) (reach : Reaches c env (Machine.start c) m)
    (apart : ¬Writes c.code m L src d.recipient r) :
    (L.step c.code m src n).refs d.recipient r = L.refs d.recipient r := by
  exact keepsBeside (wait.alive reach).2 (fun _ frame => (wait.not_running reach frame).symm) apart

/-- An interval starting at an actual launch. A step of a different
activation need not prove that the writer remains. A step of the writer
that keeps its first frame can continue the interval, including a nested
launch. The return itself ends it. -/
inductive Pending (c : Started SiteCode) (env : Env) (r : String) :
    Machine SourcePt → Ledger → ActId → ReferenceDelivery → StrandId → Option LastBound → Prop
  | launch {m n : Machine SourcePt} {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt}
      {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
      {es : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
      {j : Nat} {e : SourcePt × Launch.Args} {site : SourceSite} {fn : SourceFn} {member : SoloMember}
      {u : StrandId}
      (past : Followed c env m L)
      (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
      (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
      (here : c.code.siteAt f.point = some site)
      (found : c.code.base.source.fn? site.fn = some fn)
      (source : site.solo[if site.form == .run then j else 0]? = some member)
      (ready : site.form = .run → site.ready fn f.point = true)
      (writes : r ∈ (FnReads.of c.code.base.params c.code.base.source fn).outputs member)
      (position : Waiting n (f.origin ++ [(m.counts f.origin).started + j], 0)
        ⟨⟨f.origin, (m.counts f.origin).sites, j, env.overlap f.origin (m.counts f.origin).sites⟩,
          f.act, (FnReads.of c.code.base.params c.code.base.source fn).outputs member⟩ u) :
      Pending c env r n (L.step c.code m (.strand t.id) n)
        (f.origin ++ [(m.counts f.origin).started + j], 0)
        ⟨⟨f.origin, (m.counts f.origin).sites, j, env.overlap f.origin (m.counts f.origin).sites⟩,
          f.act, (FnReads.of c.code.base.params c.code.base.source fn).outputs member⟩ u
        ((L.atLaunch c.code.base.params c.code.base.source f).refs f.act r)
  | during {m n : Machine SourcePt} {L : Ledger} {a : ActId} {d : ReferenceDelivery}
      {u : StrandId} {input : Option LastBound} {src : StepSource}
      (before : Pending c env r m L a d u input)
      (step : stepAt c env m src = some n) (live : n.ended = none)
      (apart : ¬Writes c.code m L src d.recipient r)
      (own : ∀ f, rowFrame? m src = some f → f.act = a →
        (∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase) ∧
        ∃ post, n.strand? u = some post ∧ a ∈ Stack post) :
      Pending c env r n (L.step c.code m src n) a d u input

theorem Pending.facts (h : Pending c env r m L a d u input) :
    Followed c env m L ∧ Waiting m a d u ∧ L.owed a = some d ∧ r ∈ d.names ∧
    L.refs d.recipient r = input := by
  induction h with
  | @launch m n L t f fs store evs es cells next j e site fn member u past run step live entry here found
      source ready writes position =>
    obtain ⟨due, _⟩ := Waiting.at_entry past run step live entry here found source writes
    refine ⟨.step (s := .strand t.id) past step, position, due, writes, ?_⟩
    have frame : rowFrame? m (.strand t.id) = some f := by
      simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
    have alive : f.act ∈ m.store.acts := by
      apply (struct_reaches past.reached).alive t (List.mem_of_find?_eq_some run.lookup)
      apply List.mem_append_left
      simp only [FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
      exact List.mem_cons_self
    have name := List.find?_some here
    simp only [Bool.and_eq_true, beq_iff_eq] at name
    let w := RefFlow.of (.of c.code.base.params c.code.base.source fn)
    have flow : flowOf c.code.base.params c.code.base.source f.point = some w := by
      unfold flowOf
      rw [← name.1.1, found]
      rfl
    have crosses : L.row c.code w f m.store = L.leave w f := by
      apply Ledger.launched here
      simpa only [w, RefFlow.of_reads, FnReads.of] using ready
    simp only [Ledger.step, Ledger.stepIn, Ledger.stepFrame, live, frame, flow, alive, ↓reduceIte, crosses, Ledger.atLaunch]
  | @during m n L a d u input src _ step live apart own ih =>
    obtain ⟨past, wait, due, name, old⟩ := ih
    have reach := past.reached
    refine ⟨.step past step, ?_, ?_, name, (wait.keeps reach apart).trans old⟩
    · by_cases active : ∃ f, rowFrame? m src = some f ∧ f.act = a
      · obtain ⟨f, frame, eq⟩ := active
        obtain ⟨post, look, mem⟩ := (own f frame eq).2
        exact wait.step reach step look mem
      · exact wait.beside reach step live fun f frame eq => active ⟨f, frame, eq⟩
    · apply Classical.byContradiction
      intro lost
      obtain ⟨f, v, frame, eq, _, role, _, last⟩ :=
        Ledger.owed_until_return (c := c) due (wait.alive reach).1 lost
      exact (own f frame eq).1 v role last

theorem Pending.not_launching (h : Pending c env r m L a d u input)
    {f : Frame SourcePt} (launch : LaunchingAt c env m f) : f.act ≠ d.recipient :=
  h.facts.2.1.not_launching launch

theorem delivers_of_safe {v : MemberAt} {f : Frame SourcePt}
    (bound : r ∈ v.bound) (plain : (Place.binding f.act r).outsideCopies = true)
    (present : (m.store.root? (.binding f.act r)).isSome = true)
    (safe : ∀ value, m.store.root? (.binding f.act r) = some value →
      ∀ p ∈ value.places, ∀ name, p.root ≠ .binding f.act name) :
    v.delivers f.act m.store r = true := by
  obtain ⟨value, got⟩ := Option.isSome_iff_exists.mp present
  unfold MemberAt.delivers
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr bound, plain⟩, ?_⟩
  change (m.store.root? (.binding f.act r)).any _ = true
  rw [got, Option.any_some, Bool.not_eq_true']
  apply List.any_eq_false.mpr
  intro p mem
  cases root : p.root with
  | binding b name =>
    have ne : b ≠ f.act := fun eq => safe value got p mem name (by rw [root, eq])
    simp [ne]
  | _ => simp

/-- Compare the actual return row and the ledger step for the same
outstanding name. The test for a short-lived root covers support places
as well as the selected targets. -/
theorem Pending.returned {f : Frame SourcePt} {t : Strand SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {v : MemberAt} {w : RefFlow}
    (h : Pending c env r m L f.act d u input)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (flow : flowOf c.code.base.params c.code.base.source f.point = some w)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (direct : v.Direct f.act t.reach (v.bound.filter fun x => (Place.binding f.act x).outsideCopies))
    (owner : v.owner f.act r = d.recipient) (bound : r ∈ v.bound)
    (plain : (Place.binding f.act r).outsideCopies = true)
    (safe : ∀ value, m.store.root? (.binding f.act r) = some value →
      ∀ p ∈ value.places, ∀ name, p.root ≠ .binding f.act name) :
    let next := L.step c.code m (.strand t.id) n
    Followed c env n next ∧ next.owed f.act = none ∧
      next.refs d.recipient r = L.refs f.act r ∧
      store.root? (.binding d.recipient r) = m.store.root? (.binding f.act r) ∧
      ∀ k, next.headers d.recipient k = if L.sendsHeader v f.act m.store d.recipient k
        then L.headers f.act k else L.headers d.recipient k := by
  obtain ⟨past, wait, due, _, _⟩ := h.facts
  obtain ⟨writer, recipient⟩ := wait.alive past.reached
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  obtain ⟨present, written⟩ := MemberAt.handBack_lookup direct row d.recipient r
  have sends : v.delivers f.act m.store r = true := by
    exact delivers_of_safe (f := f) (m := m) bound plain (present bound plain) safe
  have cleared := (Ledger.atReturn live frame flow away role member last due writer).1
  obtain ⟨_, refs, headers⟩ := Ledger.atReturn live frame flow away role member last due recipient
  refine ⟨.step (s := .strand t.id) past step, by simpa using cleared, ?_, ?_, headers⟩
  · exact (refs r).trans (ite_eq_left ⟨owner.symm, sends⟩)
  · exact written.trans (ite_eq_left ⟨owner.symm, sends⟩)

#print axioms Pending.returned
#print axioms Pending.facts
#print axioms Pending.not_launching

end Kernel.ReferenceDelivery
