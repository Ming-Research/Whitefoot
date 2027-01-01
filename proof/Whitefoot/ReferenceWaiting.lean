module

public import Whitefoot.ReferenceLaunchProof

/-! # A starter cannot execute past a pending member

The witness is a position on the actual stack or an unfinished strand
the starter is joining. No termination hypothesis is needed.
-/

@[expose] public section


namespace Kernel
namespace ReferenceDelivery

open FrameReach

abbrev Stack (st : Strand SourcePt) := (FrameReach.keys st).map Prod.fst

/-- There may be siblings between the writer and the recipient. -/
inductive Above (a b : ActId) : List ActId → Prop
  | here {rest} : b ∈ rest → Above a b (a :: rest)
  | deeper {x rest} : Above a b rest → Above a b (x :: rest)

variable {a b : ActId} {xs : List ActId}

theorem Above.push (h : Above a b xs) (pre : List ActId) : Above a b (pre ++ xs) := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact .deeper ih

theorem Above.both (h : Above a b xs) : a ∈ xs ∧ b ∈ xs := by
  induction h with
  | here mem => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ mem⟩
  | deeper _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem Above.lower {x : ActId} (h : Above a b (x :: xs)) : b ∈ xs := by
  cases h with
  | here mem => exact mem
  | deeper sub => exact sub.both.2

theorem Above.pop {x : ActId} (h : Above a b (x :: xs)) (nd : (x :: xs).Nodup)
    (remains : a ∈ xs) : Above a b xs := by
  cases h with
  | here => exact ((List.nodup_cons.mp nd).1 remains).elim
  | deeper sub => exact sub

variable {m n : Machine SourcePt} {st post : Strand SourcePt} {d : ReferenceDelivery}

private theorem above_turn {new gone : List ActId} {born : List (Strand SourcePt)}
    (turn : Turn m st post new gone born) (ok : FrameReach.Struct m) (mem : st ∈ m.strands)
    (before : Above a b (Stack st)) (remains : a ∈ Stack post) : Above a b (Stack post) := by
  have nd : (Stack st).Nodup := (List.nodup_append.mp (ok.once st mem)).1
  have old := ok.allocated mem (List.mem_append_left _ before.both.1)
  unfold Stack at *
  cases turn with
  | same eq | drop eq | joined _ eq => rw [eq]; exact before
  | push _ _ was now =>
    rw [now, List.map_append, ← was]
    exact before.push _
  | pop _ _ was now =>
    rw [was, List.map_cons] at before nd
    rw [now] at remains ⊢
    exact before.pop nd remains
  | discard _ _ _ now => simp [now] at remains
  | tail _ _ was now _ fresh =>
    rw [was, List.map_cons] at before nd
    rw [now, List.map_cons] at remains ⊢
    refine .deeper (before.pop nd ?_)
    rcases List.mem_cons.mp remains with eq | mem
    · rw [eq] at old
      exact (fresh old).elim
    · exact mem
  | link _ _ was now =>
    rw [was, List.map_cons] at before
    rw [now, List.map_cons]
    exact before

/-- The strand containing the member's first activation. The starter is
on that strand in order and on a different strand for a taken launch. -/
def Waiting (m : Machine SourcePt) (a : ActId) (d : ReferenceDelivery) (u : StrandId) : Prop :=
  ∃ child, m.strand? u = some child ∧ a ∈ Stack child ∧
    if d.member.taken then
      ∃ parent, m.strand? parent.id = some parent ∧ parent.pending = [] ∧
        parent.mode.joins child.id = true ∧ d.recipient ∈ Stack parent
    else Above a d.recipient (Stack child)

variable {c : Started SiteCode} {env : Env} {src : StepSource} {u : StrandId}

theorem Waiting.of_birth {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {cells : List Cell} {next : SourcePt} {j k : Nat} {e : SourcePt × Launch.Args}
    (position : Ledger.WaitingAtBirth m st f fs cells next d.member.taken j k e)
    (frames : st.frames = f :: fs) (empty : st.pending = []) (receiver : d.recipient = f.act) :
    ∃ u, Waiting m (f.origin ++ [k], 0) d u := by
  unfold Ledger.WaitingAtBirth at position
  split at position
  · rename_i choice
    obtain ⟨ids, parent, atIndex, child⟩ := position
    refine ⟨_, _, child, List.mem_cons_self, ?_⟩
    rw [ite_eq_left choice]
    refine ⟨{ Launch.tick st with mode := .joining ids cells next }, parent, empty,
      List.contains_iff_mem.mpr (List.mem_of_getElem? atIndex), ?_⟩
    change d.recipient ∈ Stack st
    unfold Stack FrameReach.keys
    rw [receiver, frames]
    exact List.mem_cons_self
  · rename_i choice
    obtain ⟨group, parent, atIndex⟩ := position
    obtain ⟨pre, rest, eq⟩ := List.append_of_mem (List.mem_of_getElem? atIndex)
    have above : Above (f.origin ++ [k], 0) d.recipient
        (Stack { Launch.tick st with frames := group ++ { f with point := next } :: fs }) := by
      simp only [Stack, FrameReach.keys, eq, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, FrameReach.key, Launch.childFrame, receiver]
      exact (Above.here (List.mem_append_right _ List.mem_cons_self)).push _
    exact ⟨_, _, parent, above.both.1, by rw [ite_eq_right choice]; exact above⟩

/-- Identify the outstanding delivery and its blocker from the same launch. -/
theorem Waiting.at_entry {L : Ledger} {t : Strand SourcePt} {f : Frame SourcePt}
    {fs : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
    {es : Launch.Entries SourcePt} {cells : List Cell} {next : SourcePt}
    {j : Nat} {e : SourcePt × Launch.Args} (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    {site : SourceSite} (here : c.code.siteAt f.point = some site)
    {fn : SourceFn} (found : c.code.base.source.fn? site.fn = some fn)
    {member : SoloMember} (source : site.solo[if site.form == .run then j else 0]? = some member)
    {r : String} (writes : r ∈ (FnReads.of c.code.base.params c.code.base.source fn).outputs member) :
    let a : ActId := (f.origin ++ [(m.counts f.origin).started + j], 0)
    let taken := env.overlap f.origin (m.counts f.origin).sites
    let d : ReferenceDelivery := ⟨⟨f.origin, (m.counts f.origin).sites, j, taken⟩, f.act,
      (FnReads.of c.code.base.params c.code.base.source fn).outputs member, site⟩
    (L.step c.code m (.strand t.id) n).owed a = some d ∧ ∃ u, Waiting n a d u := by
  obtain ⟨position, _, _, _, due⟩ := Ledger.atLaunchEntry past run step live entry here found source
  dsimp only
  constructor
  · rw [due, ite_eq_right]
    intro empty
    simp [List.isEmpty_iff.mp empty] at writes
  · exact Waiting.of_birth position run.frames run.empty rfl

/-- Stepping another strand, calling, or running an inner group cannot
free the recipient while the writer's frame is still present. -/
theorem Waiting.step (h : Waiting m a d u) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (look : n.strand? u = some post)
    (remains : a ∈ Stack post) : Waiting n a d u := by
  obtain ⟨child, get, active, held⟩ := h
  have ok := struct_reaches reach
  have present := List.mem_of_find?_eq_some get
  have unfinished : child.completed = false := by
    cases done : child.completed with
    | false => rfl
    | true =>
      have owns : a ∈ owned child := List.mem_append_left _ active
      rw [ok.done child present done] at owns
      cases owns
  have sameId : post.id = child.id := (Lineage.foundId look).trans (Lineage.foundId get).symm
  refine ⟨post, look, remains, ?_⟩
  cases choice : d.member.taken with
  | true =>
    rw [ite_eq_left choice] at held
    obtain ⟨parent, parentAt, empty, joins, has⟩ := held
    have self : m.strand? child.id = some child := by rw [Lineage.foundId get]; exact get
    have kept := Invariants.starterKept ok.inv step self unfinished parentAt empty joins
    exact ⟨parent, kept, empty, by rw [sameId]; exact joins, has⟩
  | false =>
    simp only [choice, Bool.false_eq_true, ↓reduceIte] at held
    rcases FrameReach.record reach step get with same | ⟨_, _, _, _, found, move⟩
    · cases Option.some.inj (look.symm.trans same)
      exact held
    · cases Option.some.inj (look.symm.trans found)
      exact above_turn move.turn ok present held remains

private theorem survives_turn {new gone : List ActId} {born : List (Strand SourcePt)}
    (turn : Turn m st post new gone born) (active : a ∈ Stack st)
    (other : st.mode = .run → st.pending = [] → ∀ g fs, st.frames = g :: fs → g.act ≠ a) :
    a ∈ Stack post := by
  have below {b : ActId} {ks : List StrandId} {rest : List FrameReach.Key}
      (mode : st.mode = .run) (empty : st.pending = [])
      (was : FrameReach.keys st = (b, ks) :: rest) : a ∈ rest.map Prod.fst := by
    unfold Stack at active
    rw [was, List.map_cons] at active
    refine (List.mem_cons.mp active).resolve_left ?_
    cases frames : st.frames with
    | nil => simp [FrameReach.keys, frames] at was
    | cons g fs =>
      simp only [FrameReach.keys, frames, List.map_cons, FrameReach.key, List.cons.injEq,
        Prod.mk.injEq] at was
      exact fun eq => other mode empty g fs frames (was.1.1.trans eq.symm)
  unfold Stack at active ⊢
  cases turn with
  | same eq | drop eq | joined _ eq => rw [eq]; exact active
  | push _ _ was now =>
    rw [now, List.map_append, ← was]
    exact List.mem_append_right _ active
  | pop mode empty was now | discard mode empty was now =>
    rw [now]
    exact below mode empty was
  | tail mode empty was now =>
    rw [now, List.map_cons]
    exact List.mem_cons_of_mem _ (below mode empty was)
  | link _ _ was now =>
    rw [was, List.map_cons] at active
    rw [now, List.map_cons]
    exact active

private theorem strand_of_running (step : stepAt c env m src = some n) (live : n.ended = none)
    (look : m.strand? src.concerns = some st) (mode : st.mode = .run) :
    src = .strand src.concerns := by
  cases src with
  | strand => rfl
  | host s =>
    change m.strand? s = some st at look
    simp [stepAt, produceStep, look, mode] at step
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases live

/-- Only execution of the writer itself can remove the blocker. -/
theorem Waiting.beside (h : Waiting m a d u) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (live : n.ended = none)
    (other : ∀ g, rowFrame? m src = some g → g.act ≠ a) : Waiting n a d u := by
  obtain ⟨child, get, active, _⟩ := id h
  have ok := struct_reaches reach
  have nd := strandIds_nodup (reach.tail step)
  have id := Lineage.foundId get
  rcases FrameReach.taken ok.inv ok.nd ok.org step with ⟨same, _⟩ |
      ⟨x, y, _, _, _, look, move, _⟩
  · exact h.step (post := child) reach step (by unfold Machine.strand?; rw [same]; exact get) active
  by_cases eq : child.id = x.id
  · have atX : m.strand? u = some x := by rw [← id, eq, Lineage.foundId look]; exact look
    have same := Option.some.inj (get.symm.trans atX)
    subst x
    have found := strand?_of_nodup nd move.has
    rw [move.id, id] at found
    refine h.step reach step found (survives_turn move.turn active ?_)
    intro mode empty g fs frames
    apply other g
    rw [strand_of_running step live look mode]
    simp [rowFrame?, look, empty, mode, frames]
  · have found := strand?_of_nodup nd (move.rest child (List.mem_of_find?_eq_some get) eq)
    rw [id] at found
    exact h.step reach step found active

private theorem unique_holder (ok : FrameReach.Struct m) {x y : Strand SourcePt}
    (hx : x ∈ m.strands) (hy : y ∈ m.strands) (left : a ∈ Stack x) (right : a ∈ Stack y) : x = y :=
  found_unique ok.nd hx hy ((ok.apart x hx y hy a (List.mem_append_left _ left)).1 a
    (List.mem_append_left _ right) rfl)

/-- A writer taking a step runs on the strand of its launch interval. -/
theorem Waiting.writerId (h : Waiting m a d u) (reach : Reaches c env (Machine.start c) m)
    {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    (lookup : m.strand? st.id = some st) (frames : st.frames = f :: fs) (writer : f.act = a) :
    st.id = u := by
  obtain ⟨child, get, has, _⟩ := h
  have top : a ∈ Stack st := by
    simp only [Stack, FrameReach.keys, frames, List.map_cons, FrameReach.key, writer]
    exact List.mem_cons_self
  have eq := unique_holder (struct_reaches reach) (List.mem_of_find?_eq_some lookup)
    (List.mem_of_find?_eq_some get) top has
  exact (congrArg Strand.id eq).trans (Lineage.foundId get)

/-- Controls after which the executing activation goes on: all but a
return, a transfer by a self-tail call and the end of the machine. -/
def Continues : Control SourcePt → Prop
  | .ret _ | .tail .. | .endExecution .. => False
  | _ => True

/-- The activation stays on its strand, under the frame it calls, beside
the strands it starts, or while it waits. -/
theorem staysOnStack {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (run : Launch.Running c env m st f fs store evs ctl)
    (step : stepBy c env m st.id = some n)
    (goes : ReferenceDelivery.Continues ctl) :
    ∃ after, n.strand? st.id = some after ∧ f.act ∈ Stack after := by
  obtain ⟨u, e, raw⟩ := stepBy_next step
  obtain ⟨_, _, _, row, control⟩ :=
    ReplaySteps.rowRaw raw run.lookup run.empty run.mode run.frames
  cases run.row.symm.trans row
  have commits := ReplaySteps.commitOf step raw
  have put : ∀ after : Strand SourcePt, after.id = st.id → u.strands = Strands.setL m.strands after →
      f.act ∈ Stack after → ∃ after, n.strand? st.id = some after ∧ f.act ∈ Stack after := by
    intro after id strands stays
    rw [commits]
    exact ⟨after, ReplaySteps.found (n := u) run.lookup id strands, stays⟩
  have pushed : ∀ after S : Strand SourcePt, after.id = st.id →
      u.strands = Strands.setL (m.strands ++ [S]) after → f.act ∈ Stack after →
      ∃ after, n.strand? st.id = some after ∧ f.act ∈ Stack after := by
    intro after S id strands stays
    rw [commits]
    refine ⟨after, ?_, stays⟩
    change Strands.strandAt u.strands st.id = some after
    rw [strands]
    exact Strands.strandAt_setL_self (Strands.strandAt_append_some run.lookup) id.symm
  cases ctl with
  | ret | tail | endExecution => exact goes.elim
  | goto p =>
    have strands := Strands.goto_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | call entry args dests p =>
    have strands := Strands.call_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands (List.mem_cons_of_mem _ List.mem_cons_self)
  | start entry args dest p walk =>
    obtain ⟨S, strands, _⟩ := Strands.start_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact pushed _ S (by rfl) strands List.mem_cons_self
  | join p =>
    have strands := Strands.join_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | joinOne dest p =>
    obtain ⟨_, _, _, _, _, strands⟩ := Strands.joinOne_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | create kind walk value dest p =>
    have strands := Strands.ctlCreate_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | share o dest p =>
    have strands := Strands.ctlShare_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | close handle dest p =>
    obtain ⟨_, _, _, _, strands⟩ := Strands.ctlClose_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | scopeExit ends rel p =>
    have strands := ReplaySteps.scopeExit_exact control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | atomicBegin o how p =>
    have strands := (Strands.ctlAtomicBegin_strands control).2
    rw [ReplaySteps.rowMachine_strands] at strands
    refine put _ (by rfl) strands ?_
    change f.act ∈ Stack st
    simp only [Stack, FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
    exact List.mem_cons_self
  | atomicEnd p =>
    obtain ⟨_, strands⟩ := Strands.ctlAtomicEnd_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | input dest p =>
    have strands := Strands.ctlInput_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | host name args waits dest writes p =>
    obtain ⟨_, strands, _⟩ := Strands.ctlHost_strands control
    rw [ReplaySteps.rowMachine_strands] at strands
    exact put _ (by rfl) strands List.mem_cons_self
  | overlap es cells p =>
    have mem := List.mem_of_find?_eq_some run.lookup
    cases choice : env.overlap f.origin (m.counts f.origin).sites with
    | true =>
      refine ⟨_, (Launch.takenExact run choice step).parentAt mem rfl, ?_⟩
      change f.act ∈ Stack st
      simp only [Stack, FrameReach.keys, run.frames, List.map_cons, FrameReach.key]
      exact List.mem_cons_self
    | false =>
      refine ⟨_, (Launch.orderedExact run choice step).parentAt mem rfl, ?_⟩
      simp only [Stack, FrameReach.keys, List.map_append, List.map_cons, FrameReach.key]
      exact List.mem_append_right _ List.mem_cons_self

#print axioms staysOnStack

/-- A running row cannot be a waiting recipient, even if its recorded
continuation already names a statement that uses the new binding. -/
theorem Waiting.not_running (h : Waiting m a d u) (reach : Reaches c env (Machine.start c) m)
    {f : Frame SourcePt} (runs : rowFrame? m src = some f) : f.act ≠ d.recipient := by
  intro same
  obtain ⟨child, get, _, held⟩ := h
  have ok := struct_reaches reach
  cases src with
  | host | terminate => cases runs
  | strand id =>
    unfold rowFrame? at runs
    obtain ⟨x, found, running⟩ := Option.bind_eq_some_iff.mp runs
    split at running
    · rename_i _ mode
      cases frames : x.frames with
      | nil => simp [frames] at running
      | cons g fs =>
        simp only [frames, List.head?_cons, Option.some.injEq] at running
        subst g
        have stack : Stack x = d.recipient :: (fs.map FrameReach.key).map Prod.fst := by
          simp only [Stack, FrameReach.keys, frames, List.map_cons, FrameReach.key, same]
        have mem := List.mem_of_find?_eq_some found
        have first : d.recipient ∈ Stack x := by rw [stack]; exact List.mem_cons_self
        split at held
        · obtain ⟨parent, atParent, _, joins, has⟩ := held
          have eq := unique_holder ok mem (List.mem_of_find?_eq_some atParent) first has
          rw [← eq, mode] at joins
          cases joins
        · have eq := unique_holder ok mem (List.mem_of_find?_eq_some get) first held.both.2
          rw [← eq, stack] at held
          have nd : (Stack x).Nodup := (List.nodup_append.mp (ok.once x mem)).1
          rw [stack] at nd
          exact (List.nodup_cons.mp nd).1 held.lower
    · cases running

/-- The exclusion applies to an observed launch even on a terminal machine. -/
theorem Waiting.not_launching (h : Waiting m a d u) {f : Frame SourcePt}
    (launch : LaunchingAt c env m f) : f.act ≠ d.recipient := by
  obtain ⟨t, _, _, _, found, empty, mode, ⟨fs, frames⟩, _⟩ := launch.site
  exact h.not_running launch.reached (src := .strand t.id)
    (by simp [rowFrame?, found, empty, mode, frames])

end ReferenceDelivery

#print axioms ReferenceDelivery.Waiting.of_birth
#print axioms ReferenceDelivery.Waiting.at_entry
#print axioms ReferenceDelivery.Waiting.step
#print axioms ReferenceDelivery.Waiting.beside
#print axioms ReferenceDelivery.Waiting.not_running

end Kernel
