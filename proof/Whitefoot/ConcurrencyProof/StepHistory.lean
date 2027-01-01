module

public import Whitefoot.ConcurrencyProof.ChildQueue
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ConcurrencyProof.StepConditions
public import Whitefoot.ConcurrencyProof.StepKeeps

/-! # What an execution has done before a step it owes or a guard's read (#1931)

Two facts of the history of a strand's record.

* `releaseEnded`: a strand that owes the release of a place may write it
  itself, or has ended the life of the object whose root the place is, in its
  own event. The latter is so of a frozen value or a word (`lifeEnded`), which
  no strand may write. The strand relation `QueuedAll` says of one step which
  releases a record owes, and `StepWalk` carries it over the step.
* `beganAt`: a strand that waits at an atomic statement began it with a row
  that ran the statement's control, and has read at most the guard's words
  (`modeAfter` gives the case of one step). It reaches the state of no object
  (`waitsUnheld`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StepHistory

/-! ## The releases a strand owes -/

section
variable {P : Type} {a m n : Machine P} {s y : StrandId}

/-- Each release that the record `t` owes was owed at `a` under the same
writes, is one the record's writes admit, or is of the root of an object whose
life strand `s` ends in its step from `a`. -/
def Queued (a : Machine P) (s : StrandId) (t : Strand P) : Prop :=
  ∀ p w, Pending.release p w ∈ t.pending →
    (∃ z ∈ a.strands, z.id = t.id ∧ z.writes = t.writes ∧ Pending.release p w ∈ z.pending) ∨
    ({ kind := .consume, place := p } : Access).admitted t.writes = true ∨
    (t.id = s ∧ ∃ (z : Strand P) (o : ObjId) (rest : List Pending) (kind : ObjKind),
      a.strand? s = some z ∧ z.pending = .endOfLife o none :: rest ∧ p = ⟨kind.root o, []⟩)

def QueuedAll (s : StrandId) (a m : Machine P) : Prop := ∀ t ∈ m.strands, Queued a s t

theorem QueuedAll.start (a : Machine P) (s : StrandId) : QueuedAll s a a :=
  fun t ht _ _ mem => .inl ⟨t, ht, rfl, rfl, mem⟩

theorem QueuedAll.keep (h : QueuedAll s a m) (eq : n.strands = m.strands) : QueuedAll s a n :=
  fun t ht => h t (eq ▸ ht)

theorem QueuedAll.put (h : QueuedAll s a m) {st : Strand P} (good : Queued a s st) :
    QueuedAll s a (m.setStrand st) := by
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  split
  · exact good
  · exact h z hz

theorem QueuedAll.more (h : QueuedAll s a m) {z : Strand P} (eq : n.strands = m.strands ++ [z])
    (none : z.pending = []) : QueuedAll s a n := by
  intro t ht
  rw [eq] at ht
  rcases List.mem_append.mp ht with old | new
  · exact h t old
  · obtain rfl := List.mem_singleton.mp new
    intro p w mem
    rw [none] at mem
    cases mem

theorem QueuedAll.launch (h : QueuedAll s a m) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    QueuedAll s a (startMembers m y o site cells r i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine QueuedAll.keep (m := startBase m y o site cells r i pt args) ?_ (Machine.emit_strands _ _ _)
    exact h.more rfl rfl

/-- The end of a handle queues only an end of life. -/
theorem end_queue {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = Pending.endOfLife o r := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro q hq; exact ⟨_, _, List.mem_singleton.mp hq⟩)
    | (cases ok; intro q hq; cases hq)

theorem complete_queue {os : List ObjId} {ps : List Pending}
    (ok : completeStatement m y os = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = Pending.endOfLife o r := by
  induction os generalizing m ps with
  | nil =>
    cases ok
    intro q hq
    cases hq
  | cons o os ih =>
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact end_queue first q hq
    · exact ih rest q hq

theorem close_queue {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = Pending.endOfLife o r := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  exact end_queue ok

/-- An end of life queues the release of the object's root, unless a close
receives its state. -/
theorem life_queue {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (n, ps)) :
    ∀ q ∈ ps, r = none ∧ ∃ (kind : ObjKind) (w : Owned → List ObjId), q = .release ⟨kind.root o, []⟩ w := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob found
  split at ok <;> try contradiction
  cases r with
  | none =>
    simp only at ok
    split at ok <;> try contradiction
    cases ok
    intro q hq
    exact ⟨rfl, _, _, List.mem_singleton.mp hq⟩
  | some r =>
    simp only at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; intro q hq; cases hq)

theorem Queued.lives {t : Strand P} (only : ∀ q ∈ t.pending, ∃ o r, q = Pending.endOfLife o r) :
    Queued a s t := by
  intro p w mem
  obtain ⟨_, _, e⟩ := only _ mem
  cases e

/-- `QueuedAll` is closed under every operation a step composes. -/
theorem queuedWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (QueuedAll (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp _ _ _ kept
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
    have same : x.id = st.id := (StepWalk.found_id hs).trans hid.symm
    have old : ∀ p w, Pending.release p w ∈ st.pending →
        ∃ z ∈ a.strands, z.id = st.id ∧ z.writes = st.writes ∧ Pending.release p w ∈ z.pending := fun q w hq =>
      ⟨x, mem, same, (congrArg StrandReach.writeHolding kept.reach).symm,
        by rw [hp]; exact List.mem_cons_of_mem _ hq⟩
    cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      refine (h.keep (release_strands done)).put fun p' w' hq => ?_
      rcases List.mem_append.mp hq with new | was
      · obtain ⟨_, e⟩ := ChildEvents.release_pending done _ new
        cases e
      · exact .inl (old _ _ was)
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      refine (h.keep (endOfLife_strands done)).put fun p' w' hq => ?_
      rcases List.mem_append.mp hq with new | was
      · obtain ⟨rfl, kind, _, e⟩ := life_queue done _ new
        cases e
        exact .inr (.inr ⟨hid, x, o, _, kind, hs, hp, rfl⟩)
      · exact .inl (old _ _ was)
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        refine QueuedAll.put (m := (a.emit st.id (activationEnd a act)).dropActivation act)
          (h.keep (Machine.emit_strands _ _ _)) fun p' w' hq => ?_
        exact .inl (old _ _ hq)
  row := fun h _ _ => h.keep (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := by
    intro a m x st h _ _ _ _ admitted _ _ _
    exact h.put fun p w mem => .inr (.inl (admitted p w mem).2)
  emit := fun h _ _ => h.keep (Machine.emit_strands _ _ _)
  ended := fun h => h.keep rfl
  drop := fun h _ _ => h.keep rfl
  write := fun h ok _ => h.keep (lifecycleWrite_strands ok)
  guardReturn := by
    intro a m n x st g f eff es h _ _ _ _ _ empty _ _ _ _ _ _ _ ok t ht
    rcases StepWalk.finish_pending empty ok t ht with old | free
    · exact h t old
    · intro p w mem
      rw [free] at mem
      cases mem
  counts := fun h _ _ _ _ => h.keep rfl
  call := fun h _ _ => h.keep (by rw [Strands.setCounts_strands, Machine.emit_strands] <;> rfl)
  start := by
    intro a m y o entry args dest walk h _ _ _
    exact h.more (by rw [Machine.emit_strands, Strands.setCounts_strands] <;> rfl) rfl
  launch := fun h _ _ => h.launch _ _ _ _ _ _ _
  inOrder := fun h _ _ => h.keep (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := fun h _ ok _ _ _ => h.keep (by rw [Strands.setCounts_strands, create_strands ok])
  share := fun h ok _ _ => h.keep (OwnStep.share_strands ok)
  close := by
    intro a m n y hs h d pend x st hm ok _ _ hp _ _ _ _ _ _ _
    exact (hm.keep (OwnStep.close_strands ok)).put (.lives fun q hq => close_queue ok q (hp ▸ hq))
  begin := fun h ok _ => h.keep (OwnStep.begin_strands ok)
  complete := by
    intro a m n y os pend x st hm ok _ _ hp _ _ _ _ _
    exact (hm.keep (OwnStep.complete_strands _ ok)).put (.lives fun q hq => complete_queue ok q (hp ▸ hq))
  reduce := fun h ok _ => h.keep (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.keep (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.keep rfl
  note := fun h => h.keep rfl

theorem queuedHost (s : StrandId) : HostWalk s (QueuedAll (P := P) s) where
  mark := fun h => h.keep rfl
  produced := by
    intro a m x md here h hs _ _
    exact h.put fun p w mem => here x (List.mem_of_find?_eq_some hs) p w mem
  hostEnded := fun h => h.keep rfl

end

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}

theorem root_identity {k k' : ObjKind} {o o' : ObjId} (h : k.root o = k'.root o') : o = o' := by
  cases k <;> cases k' <;> simp [ObjKind.root] at h <;> exact h

/-- A strand that owes the release of a place may write it, or ended the life
of the object whose root the place is. -/
theorem releaseEnded (reach : Reaches c env (Machine.start c) m) :
    ∀ t ∈ m.strands, ∀ p w, Pending.release p w ∈ t.pending →
      ({ kind := .consume, place := p } : Access).admitted t.writes = true ∨
      ∃ (kind : ObjKind) (o : ObjId), p.root = kind.root o ∧
        ∃ e ∈ m.trace.toList, e.strand = t.id ∧ ∃ b, e.kind = .endOfLife o b := by
  refine reaches_invariant (fun x : Machine P => ∀ t ∈ x.strands, ∀ p w, Pending.release p w ∈ t.pending →
    ({ kind := .consume, place := p } : Access).admitted t.writes = true ∨
    ∃ (kind : ObjKind) (o : ObjId), p.root = kind.root o ∧
      ∃ e ∈ x.trace.toList, e.strand = t.id ∧ ∃ b, e.kind = .endOfLife o b) ?_ ?_ reach
  · intro t ht p w mem
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    subst ht
    simp at mem
  · intro a b src before ih step t ht p w mem
    have pre := prefix_of_reaches before (.step _ _ _ _ step (.refl _))
    rcases (queuedWalk c env src.concerns).source (queuedHost _) (.start a _) step t ht p w mem with
      ⟨z, hz, id, writes, was⟩ | admits | ⟨id, z, o, rest, kind, look, owes, same⟩
    · rcases ih z hz p w was with admits | ⟨kind, o, root, e, he, strand, life⟩
      · exact .inl (writes ▸ admits)
      · exact .inr ⟨kind, o, root, e, pre.subset he, strand.trans id, life⟩
    · exact .inl admits
    · replace same : p.root = kind.root o := by rw [same]
      have runs : z.mode = .run := StepKeeps.owesRuns before look (by rw [owes]; simp)
      cases src with
      | strand s =>
        obtain ⟨u, es, raw⟩ := stepBy_next (step : stepBy c env a s = some b)
        rw [ReplaySteps.commitOf step raw]
        obtain ⟨hend, ⟨x, found, active⟩, room⟩ := stepStrand_next_shape raw
        obtain rfl : z = x := Option.some.inj (look.symm.trans found)
        rw [stepStrand_pending hend found active room owes] at raw
        simp only [pendingStep] at raw
        split at raw <;> try contradiction
        rename_i v ps done
        cases raw
        have recs := (FrameStep.inv_reaches before (FrameStep.inv_start c)).record
        obtain ⟨_, _, _, tr, _⟩ := ChildEvents.endOfLife_shape recs done
        refine .inr ⟨kind, o, same, ⟨z.id, .endOfLife o false, a.originOf z.id, false⟩, ?_, ?_, false, rfl⟩
        · show _ ∈ v.trace.toList
          rw [tr]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · exact (StepWalk.found_id look).trans id.symm
      | host s =>
        exfalso
        simp only [stepAt] at step
        split at step <;> try contradiction
        unfold produceStep at step
        split at step <;> try contradiction
        rename_i x found
        obtain rfl : z = x := Option.some.inj (look.symm.trans found)
        simp [runs] at step
      | terminate =>
        have strands := HeldLive.terminateStrands step
        refine (ih t (strands ▸ ht) p w mem).imp (fun admits => admits) ?_
        rintro ⟨kind, o, root, e, he, strand, life⟩
        exact ⟨kind, o, root, e, pre.subset he, strand, life⟩

/-- A strand that owes the release of an object's value or word ended the
object's life. -/
theorem lifeEnded (reach : Reaches c env (Machine.start c) m) :
    ∀ t ∈ m.strands, ∀ p w, Pending.release p w ∈ t.pending → ∀ o, p.root = .frozen o ∨ p.root = .word o →
      ∃ e ∈ m.trace.toList, e.strand = t.id ∧ ∃ b, e.kind = .endOfLife o b := by
  intro t ht p w mem o root
  rcases releaseEnded reach t ht p w mem with admits | ⟨kind, o', same, ended⟩
  · have ordinary := ChildEvents.admitted_ordinary admits
    rcases root with r | r <;> (rw [r] at ordinary; exact False.elim ordinary)
  · obtain rfl : o = o' := by
      rcases root with r | r
      · exact root_identity (k := .frozen) (r.symm.trans same)
      · exact root_identity (k := .word) (r.symm.trans same)
    exact ended

/-- A release that a strand owes of an object's value or word is of the whole
root. -/
theorem releaseWhole (reach : Reaches c env (Machine.start c) m) :
    ∀ t ∈ m.strands, ∀ p w, Pending.release p w ∈ t.pending → ¬ OrdinaryRoot p.root → p.path = [] := by
  refine reaches_invariant (fun x : Machine P => ∀ t ∈ x.strands, ∀ p w, Pending.release p w ∈ t.pending →
    ¬ OrdinaryRoot p.root → p.path = []) ?_ ?_ reach
  · intro t ht p w mem
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    subst ht
    simp at mem
  · intro a b src _ ih step t ht p w mem extra
    rcases (queuedWalk c env src.concerns).source (queuedHost _) (.start a _) step t ht p w mem with
      ⟨z, hz, _, _, was⟩ | admits | ⟨_, _, _, _, _, _, _, same⟩
    · exact ih z hz p w was extra
    · exact absurd (ChildEvents.admitted_ordinary admits) extra
    · rw [same]

/-! ## The beginning of a statement -/

/-- A record that waits at an atomic statement after a step of its strand ran
the row that began it, or waited at it before and read one more word, read
none or starts reading again. -/
theorem modeAfter {x X : Strand P} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (step : stepBy c env m s = some n) (hs : m.strand? s = some x) (hX : n.strand? s = some X)
    (mode : X.mode = .atomic o h seen next) :
    X.frames = x.frames ∧ X.reach = x.reach ∧
      ((seen = [] ∧ x.reach.holding = [] ∧ ∃ f callers store evs, StepUses.Ran c m x f callers store evs (.atomicBegin o h next)) ∨
        ∃ old, x.mode = .atomic o h old next ∧
          (seen = [] ∨ (old.length < h.words.length ∧ seen.length = old.length + 1) ∨ seen = old)) := by
  obtain ⟨v, es, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw] at hX
  replace hX : v.strand? s = some X := hX
  obtain ⟨hend, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (hs.symm.trans look)
  have hid : x.id = s := StepWalk.found_id look
  have pick : ∀ {L : List (Strand P)} {Y : Strand P}, v.strands = Strands.setL L Y → Y.id = s → X = Y := by
    intro L Y eq id
    have found : (({ v with strands := L } : Machine P).setStrand Y).strand? s = some X := by
      show Strands.strandAt (Strands.setL L Y) s = some X
      rw [← eq]
      exact hX
    exact ChildEvents.strand?_setStrand id found
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
    · obtain rfl := pick eq hid
      exact ⟨rfl, rfl, .inr ⟨seen, mode, .inr (.inr rfl)⟩⟩
    · obtain rfl := pick eq hid
      exact ⟨rfl, rfl, .inr ⟨seen, mode, .inr (.inr rfl)⟩⟩
  | nil =>
    cases hm : x.mode with
    | joining ids cells next' =>
      have eq := pick (ReplaySteps.joining_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid)
      rw [eq, HeldLive.goto_mode] at mode
      cases mode
    | host k dest writes next' made =>
      have eq := pick (ReplaySteps.resume_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid)
      rw [eq, HeldLive.goto_mode] at mode
      cases mode
    | atomic o' h' old next' =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      split at raw
      · rename_i here
        split at raw
        · cases raw
          obtain rfl := ChildEvents.strand?_setStrand (by exact hid) hX
          cases mode
          exact ⟨rfl, rfl, .inr ⟨old, rfl, .inr (.inl ⟨(List.getElem?_eq_some_iff.mp here).1, by simp⟩)⟩⟩
        · cases raw
      · split at raw
        · cases raw
        · split at raw
          · cases raw
          · cases raw
            have eq := ChildEvents.strand?_setStrand (by exact (StepWalk.goto_id _ _).trans hid) hX
            rw [eq, HeldLive.goto_mode] at mode
            cases mode
          · split at raw
            · cases raw
              obtain rfl := ChildEvents.strand?_setStrand (by exact hid) hX
              cases mode
              exact ⟨rfl, rfl, .inr ⟨old, rfl, .inl rfl⟩⟩
            · cases raw
    | run =>
      have idle : ∀ o h a n, x.mode ≠ .atomic o h a n := by
        rw [hm]
        exact fun _ _ _ _ e => by cases e
      have put : ∀ {M : Machine P} {Y : Strand P}, (M.setStrand Y).strand? s = some X → Y.id = s →
          (∀ o h a n, Y.mode ≠ .atomic o h a n) → False := fun found id ne =>
        ne _ _ _ _ ((ChildEvents.strand?_setStrand id found) ▸ mode)
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      rename_i f callers frames
      split at raw
      · cases raw
      rename_i store evs ctl row
      obtain ⟨M, accs, eff, pendingWindows, strands, raw⟩ : ∃ (M : Machine P) (accs : List Access) (eff : List Effect) (pendingWindows : List (ActId × List WindowExtent)),
          M.strands = m.strands ∧
          applyControl env M { x with steps := x.steps + 1, windows := pendingWindows } f callers ctl accs eff = .next v es :=
        ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands], raw⟩
      have stay : ∀ {L : List (Strand P)}, L = M.strands → Strands.strandAt L s = some X → False := by
        intro L eq found
        rw [eq, strands] at found
        obtain rfl : x = X := Option.some.inj (look.symm.trans found)
        exact idle _ _ _ _ mode
      cases ctl with
      | atomicBegin o' h' next' =>
        have empty : x.reach.holding = [] := by
          simp only [applyControl] at raw
          split at raw
          · cases raw
          · rename_i no
            cases hh : x.reach.holding with
            | nil => rfl
            | cons y ys =>
              refine absurd ?_ no
              show (!x.reach.holding.isEmpty) = true
              rw [hh]
              rfl
        obtain ⟨_, eq⟩ := Strands.ctlAtomicBegin_strands raw
        obtain rfl := pick eq hid
        cases mode
        exact ⟨rfl, rfl, .inl ⟨rfl, empty, f, callers, store, evs, ⟨hp, hm, frames, row⟩⟩⟩
      | _ =>
        exfalso
        simp only [applyControl] at raw
        repeat' split at raw
        all_goals first
          | contradiction
          | (cases raw; exact put hX hid idle)
          | (cases raw; exact put hX hid fun _ _ _ _ e => by cases e)
          | (cases raw; exact stay (by rw [Machine.emit_strands]) hX)
          | (cases raw; exact stay (by rw [Strands.setCounts_strands, Machine.emit_strands]) hX)

/-- A step changes no record of another strand to one that waits at a
statement. -/
theorem modeOther {src : StepSource} {X : Strand P} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    {next : P} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (other : s ≠ src.concerns) (hX : n.strand? s = some X) (mode : X.mode = .atomic o h seen next) :
    m.strand? s = some X := by
  have mem := List.mem_of_find?_eq_some hX
  have hid : X.id = s := StepWalk.found_id hX
  have old (was : X ∈ m.strands) : m.strand? s = some X := by
    rw [← hid]
    exact strand?_of_nodup (strandIds_nodup reach) was
  rcases HeldLive.stepRecords step with ⟨x, Y, _, _, found, _, all⟩ | same
  · rcases all X mem with was | rfl | born
    · exact old was
    · exact absurd (hid.symm.trans (StepWalk.found_id found)) other
    · rw [born.mode] at mode
      cases mode
  · exact old (same ▸ mem)

/-- The record `X`, which waits at a statement at `m`, began it with a row of
an earlier step, and keeps the frames it had then. -/
def BeganAt (c : C) (env : Env) (m : Machine P) (s : StrandId) (X : Strand P) (o : ObjId) (h : Atomic)
    (next : P) : Prop :=
  ∃ (m₀ m₁ : Machine P) (x : Strand P) (f : Frame P) (callers : List (Frame P)) (store : Store)
    (evs : List RowEvent), StepOn c env m m₀ m₁ (.strand s) ∧ m₀.strand? s = some x ∧
    StepUses.Ran c m₀ x f callers store evs (.atomicBegin o h next) ∧ X.frames = f :: callers

/-- A strand that waits at a statement began it, and its guard has read at
most the statement's words. -/
theorem beganAt (reach : Reaches c env (Machine.start c) m) :
    ∀ s X o h seen next, m.strand? s = some X → X.mode = .atomic o h seen next →
      seen.length ≤ h.words.length ∧ BeganAt c env m s X o h next := by
  refine reaches_invariant (fun m : Machine P => ∀ s X o h seen next, m.strand? s = some X →
    X.mode = .atomic o h seen next → seen.length ≤ h.words.length ∧ BeganAt c env m s X o h next) ?_ ?_ reach
  · intro s X o h seen next look mode
    have mem := List.mem_of_find?_eq_some look
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases mode
  · intro a b src before ih step s X o h seen next look mode
    have on {m₀ m₁ : Machine P} (h : StepOn c env a m₀ m₁ (.strand s)) : StepOn c env b m₀ m₁ (.strand s) :=
      ⟨h.before, h.step, h.after.tail step⟩
    by_cases same : s = src.concerns
    · cases src with
      | strand s' =>
        obtain rfl : s = s' := same
        obtain ⟨_, _, raw⟩ := stepBy_next (step : stepBy c env a s = some b)
        obtain ⟨_, ⟨x, found, _⟩, _⟩ := stepStrand_next_shape raw
        obtain ⟨frames, _, began | ⟨old, was, more⟩⟩ := modeAfter step found look mode
        · obtain ⟨rfl, _, f, callers, store, evs, ran⟩ := began
          exact ⟨Nat.zero_le _, a, b, x, f, callers, store, evs, ⟨before, step, .refl _⟩, found, ran,
            frames.trans ran.frames⟩
        · obtain ⟨le, m₀, m₁, y, f, callers, store, evs, was', found', ran, eq⟩ := ih s x o h old next found was
          refine ⟨?_, m₀, m₁, y, f, callers, store, evs, on was', found', ran, frames.trans eq⟩
          rcases more with rfl | ⟨lt, eq⟩ | rfl
          · exact Nat.zero_le _
          · omega
          · exact le
      | host s' =>
        exfalso
        obtain rfl : s = s' := same
        simp only [stepAt] at step
        split at step <;> try contradiction
        unfold produceStep at step
        split at step <;> try contradiction
        rename_i x found
        split at step <;> try contradiction
        split at step <;> try contradiction
        dsimp only at step
        split at step <;> try contradiction
        cases step
        rw [show ∀ (u : Machine P) (es : List Effect), (commit u es).strand? s = u.strand? s from
          fun _ _ => rfl] at look
        have id : x.id = s := StepWalk.found_id found
        have eq := ChildEvents.strand?_setStrand (by exact id) look
        rw [eq] at mode
        cases mode
      | terminate =>
        have was : a.strand? s = some X := by
          unfold Machine.strand? at look ⊢
          rw [← HeldLive.terminateStrands step]
          exact look
        obtain ⟨le, m₀, m₁, y, f, callers, store, evs, was', more⟩ := ih s X o h seen next was mode
        exact ⟨le, m₀, m₁, y, f, callers, store, evs, on was', more⟩
    · obtain ⟨le, m₀, m₁, y, f, callers, store, evs, was', more⟩ :=
        ih s X o h seen next (modeOther before step same look mode) mode
      exact ⟨le, m₀, m₁, y, f, callers, store, evs, on was', more⟩

/-- A strand that waits at a statement reaches the state of no object: it began
the statement inside no other [SHARE-3]. -/
theorem waitsUnheld (reach : Reaches c env (Machine.start c) m) :
    ∀ s X o h seen next, m.strand? s = some X → X.mode = .atomic o h seen next → X.reach.holding = [] := by
  refine reaches_invariant (fun m : Machine P => ∀ s X o h seen next, m.strand? s = some X →
    X.mode = .atomic o h seen next → X.reach.holding = []) ?_ ?_ reach
  · intro s X o h seen next look mode
    have mem := List.mem_of_find?_eq_some look
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases mode
  · intro a b src before ih step s X o h seen next look mode
    by_cases same : s = src.concerns
    · cases src with
      | strand s' =>
        obtain rfl : s = s' := same
        obtain ⟨_, _, raw⟩ := stepBy_next (step : stepBy c env a s = some b)
        obtain ⟨_, ⟨x, found, _⟩, _⟩ := stepStrand_next_shape raw
        obtain ⟨_, reaches, ⟨_, empty, _⟩ | ⟨old, was, _⟩⟩ := modeAfter step found look mode
        · rw [reaches, empty]
        · rw [reaches]
          exact ih s x o h old next found was
      | host s' =>
        exfalso
        obtain rfl : s = s' := same
        simp only [stepAt] at step
        split at step <;> try contradiction
        unfold produceStep at step
        split at step <;> try contradiction
        rename_i x found
        split at step <;> try contradiction
        split at step <;> try contradiction
        dsimp only at step
        split at step <;> try contradiction
        cases step
        rw [show ∀ (u : Machine P) (es : List Effect), (commit u es).strand? s = u.strand? s from
          fun _ _ => rfl] at look
        have id : x.id = s := StepWalk.found_id found
        have eq := ChildEvents.strand?_setStrand (by exact id) look
        rw [eq] at mode
        cases mode
      | terminate =>
        have was : a.strand? s = some X := by
          unfold Machine.strand? at look ⊢
          rw [← HeldLive.terminateStrands step]
          exact look
        exact ih s X o h seen next was mode
    · exact ih s X o h seen next (modeOther before step same look mode) mode

end

end StepHistory
end Kernel
