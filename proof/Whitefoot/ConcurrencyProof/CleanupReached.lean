module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.StepEvents
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.ReplayCleanup

/-!
# The machines an execution reaches are ones the cleanups can be done of

`Machine.Cleanable` holds of every machine an execution with every order open
reaches (`cleanable_of_reaches`). Most of it is known of such a machine. What
is proved here is what a strand owes (`Inv`): a release of a frozen or one-word
object's root is only ever the first step of a queue, right behind the end of
life that brought it, which is its strand's last event; and a strand that has
completed owes nothing.
-/

@[expose] public section


namespace Kernel
namespace CleanupReached

variable {C P : Type}

/-! ## The queues and the events -/

/-- `r` is the root of the frozen or one-word object `o`. -/
def IsRoot (r : Root) (o : ObjId) : Prop := r = .frozen o ∨ r = .word o

theorem isRoot_kind {k : ObjKind} {i o : ObjId} (h : IsRoot (k.root i) o) : i = o ∧ k ≠ .shared := by
  cases k with
  | shared => rcases h with h | h <;> cases h
  | frozen =>
    rcases h with h | h
    · cases h
      exact ⟨rfl, by simp⟩
    · cases h
  | word =>
    rcases h with h | h
    · cases h
    · cases h
      exact ⟨rfl, by simp⟩

/-- The kind of the last event of strand `s`. -/
def last (t : Array Event) (s : StrandId) : Option EvKind := (strandEvents t s).getLast?.map (·.kind)

/-- Steps owed that release no frozen or one-word object's root. -/
def Rootless (ps : List Pending) : Prop := ∀ p w o, Pending.release p w ∈ ps → ¬ IsRoot p.root o

/-- A strand owes the release of a frozen or one-word object's root only as
its next step, right after the object's end of life. -/
def Rooted (t : Array Event) (st : Strand P) : Prop :=
  ∀ (before after : List Pending) (p : Place) (w : Owned → List ObjId) (o : ObjId),
    st.pending = before ++ .release p w :: after → IsRoot p.root o →
    before = [] ∧ last t st.id = some (.endOfLife o false)

theorem Rootless.rooted {t : Array Event} {st : Strand P} (h : Rootless st.pending) : Rooted t st := by
  intro before after p w o eq root
  exact absurd root (h p w o (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self))

theorem Rooted.rest {t : Array Event} {st : Strand P} (h : Rooted t st) {q : Pending} {rest : List Pending}
    (owes : st.pending = q :: rest) : Rootless rest := by
  intro p w o mem root
  obtain ⟨b, a, eq⟩ := List.append_of_mem mem
  have no := (h (q :: b) a p w o (by rw [owes, eq]; rfl) root).1
  cases no

theorem Rootless.append {ps qs : List Pending} (h : Rootless ps) (g : Rootless qs) : Rootless (ps ++ qs) :=
  fun p w o mem => (List.mem_append.mp mem).elim (h p w o) (g p w o)

theorem rootless_nil : Rootless [] := by
  intro p w o mem
  cases mem

theorem ends_rootless {ps : List Pending} (h : ∀ q ∈ ps, ∃ o r, q = .endOfLife o r) : Rootless ps := by
  intro p w o mem
  obtain ⟨_, _, eq⟩ := h _ mem
  cases eq

theorem admitted_rootless {st : Strand P} (h : ReleasesAdmitted st) : Rootless st.pending := by
  intro p w o mem root
  have adm := (h p w mem).2
  rcases root with root | root <;> simp [Access.admitted, root] at adm

/-- The ends of handles leave only ends of life to do. -/
theorem endHandle_ends {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = .endOfLife o r := by
  unfold endHandle at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
        intro q hq
        exact ⟨_, _, List.mem_singleton.mp hq⟩
      · cases h
        intro q hq
        cases hq

theorem complete_ends {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    completeStatement m s os = .ok (n, ps) → ∀ q ∈ ps, ∃ o r, q = .endOfLife o r
  | [], m, n, ps, h => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    intro q hq
    cases hq
  | o :: os, m, n, ps, h => by
    rw [completeStatement] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · cases h
      · rename_i rest
        cases h
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact endHandle_ends first q hq
        · exact complete_ends rest q hq

theorem close_ends {m n : Machine P} {s : StrandId} {hs : List ObjId} {p d : Place} {ps : List Pending}
    (h : Kernel.close m s hs p d = .ok (n, ps)) : ∀ q ∈ ps, ∃ o r, q = .endOfLife o r := by
  simp only [Kernel.close] at h
  split at h
  · exact endHandle_ends h
  all_goals cases h

/-! ## A step that owes nothing first -/

/-- What a step of strand `s`, that owes nothing at `a`, has made of the
strands: the others as they were, new ones that owe nothing, and a record of
`s` that owes no release of a frozen or one-word object's root. -/
def Kept (s : StrandId) (a m : Machine P) : Prop :=
  (∀ t ∈ a.strands, t.id = s → t.pending = []) →
    ∀ t ∈ m.strands, (t ∈ a.strands ∧ t.id ≠ s) ∨ (t.id = s ∧ Rootless t.pending) ∨ t.pending = []

theorem mem_set {m : Machine P} {X t : Strand P} (h : t ∈ (m.setStrand X).strands) :
    t = X ∨ (t ∈ m.strands ∧ t.id ≠ X.id) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  by_cases e : y.id = X.id
  · exact .inl (by simp [e])
  · exact .inr (by simp [e, hy])

namespace Kept

variable {s : StrandId} {a m n : Machine P}

theorem refl (s : StrandId) (m : Machine P) : Kept s m m := by
  intro empty t ht
  by_cases e : t.id = s
  · exact .inr (.inr (empty t ht e))
  · exact .inl ⟨ht, e⟩

theorem same (h : Kept s a m) (strands : n.strands = m.strands) : Kept s a n := by
  intro empty t ht
  rw [strands] at ht
  exact h empty t ht

theorem more (h : Kept s a m) {B : List (Strand P)} (strands : n.strands = m.strands ++ B)
    (none : ∀ t ∈ B, t.pending = []) : Kept s a n := by
  intro empty t ht
  rw [strands] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h empty t ht
  · exact .inr (.inr (none t ht))

theorem set (h : Kept s a m) {X : Strand P} (id : X.id = s) (free : Rootless X.pending) :
    Kept s a (m.setStrand X) := by
  intro empty t ht
  rcases mem_set ht with rfl | ⟨ht, _⟩
  · exact .inr (.inl ⟨id, free⟩)
  · exact h empty t ht

end Kept

/-- `Kept` is closed under every operation a step composes. -/
theorem keptWalk [Code C P] (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Kept (P := P) s) where
  pending := by
    intro a n x st p es _ hs _ _ owes _ _ _ _ empty
    have none := empty x (List.mem_of_find?_eq_some hs) (StepWalk.found_id hs)
    rw [owes] at none
    cases none
  row := by
    intro a r code t evs ctl y stamp h _ _
    exact h.same (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := by
    intro a m x st h _ id _ _ admitted _ _ _
    exact h.set id (admitted_rootless admitted)
  emit := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  ended := fun h => h.same rfl
  drop := fun h _ _ => h.same rfl
  write := fun h ok _ => h.same (lifecycleWrite_strands ok)
  guardReturn := by
    intro a m n x st g f eff es h _ _ _ _ _ empty _ _ _ _ _ _ _ ok before t ht
    rcases StepWalk.finish_pending empty ok t ht with old | free
    · exact h before t old
    · exact .inr (.inr free)
  counts := fun h _ _ _ _ => h.same rfl
  call := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  start := by
    intro a m y o entry args dest walk h _ _ _
    refine h.more (Machine.emit_strands _ _ _) ?_
    intro t ht
    rw [List.mem_singleton.mp ht]
  launch := by
    intro a m y o site cells r i entries h _ _
    obtain ⟨B, strands, _, born, _⟩ := FrameReach.startMembers_strands y o site cells r entries m i
    exact h.more strands fun t ht => (born t ht).pending
  inOrder := fun h _ _ => h.same (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := by
    intro a m n y hs o k w v p h _ ok _ _ _
    have strands := create_strands ok
    exact h.same strands
  share := fun h ok _ _ => h.same (OwnStep.share_strands ok)
  close := by
    intro a m n y hs p d pend x st h ok _ id owes _ _ _ _ _ _ _
    exact (h.same (OwnStep.close_strands ok)).set id (by rw [owes]; exact ends_rootless (close_ends ok))
  begin := fun h ok _ => h.same (OwnStep.begin_strands ok)
  complete := by
    intro a m n y os pend x st h ok _ id owes _ _ _ _ _
    exact (h.same (OwnStep.complete_strands os ok)).set id (by rw [owes]; exact ends_rootless (complete_ends ok))
  reduce := fun h ok _ => h.same (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.same (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.same rfl
  note := fun h => h.same rfl

/-! ## A completed strand -/

/-- The record of strand `s` owes nothing if it has completed. -/
def Fine (s : StrandId) (m : Machine P) : Prop :=
  ∀ t ∈ m.strands, t.id = s → t.completed = true → t.pending = []

theorem fine_set (m : Machine P) {X : Strand P} {s : StrandId} (id : X.id = s)
    (h : X.completed = true → X.pending = []) : Fine s (m.setStrand X) := by
  intro t ht e
  rcases mem_set ht with rfl | ⟨_, ne⟩
  · exact h
  · exact absurd (e.trans id.symm) ne

theorem fine_live (m : Machine P) {X : Strand P} {s : StrandId} (id : X.id = s) (h : X.completed = false) :
    Fine s (m.setStrand X) :=
  fine_set m id fun done => by rw [h] at done; cases done

theorem Fine.same {s : StrandId} {m n : Machine P} (h : Fine s m) (strands : n.strands = m.strands) : Fine s n := by
  intro t ht
  rw [strands] at ht
  exact h t ht

theorem controls_fine {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff es : List Effect} (base : Fine st.id m)
    (live : st.completed = false) (empty : st.pending = [])
    (ok : applyControl env m st f fs ctl accs eff = .next n es) : Fine st.id n := by
  cases ctl <;> simp only [applyControl] at ok <;> repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact fine_live _ rfl live)
    | (cases ok; exact fine_set _ rfl fun _ => empty)
    | (cases ok; exact base.same (Machine.emit_strands _ _ _))

theorem strandStep_fine [Code C P] {c : C} {env : Env} {a n : Machine P} {s : StrandId} {x : Strand P}
    {es : List Effect} (nd : (a.strands.map (·.id)).Nodup) (here : a.strand? s = some x)
    (ok : stepStrand c env a s = .next n es) : Fine s n := by
  obtain ⟨going, ⟨x', here', live⟩, room⟩ := stepStrand_next_shape ok
  obtain rfl := Option.some.inj (here.symm.trans here')
  have id : x.id = s := StepWalk.found_id here
  subst id
  have base : Fine x.id a := by
    intro t ht e done
    have same : t = x := Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
    subst same
    rw [live] at done
    cases done
  unfold stepStrand at ok
  simp only [going, here, room, live, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · next p rest owes =>
    cases p with
    | release q walk =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        exact fine_live _ rfl rfl
      · contradiction
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        exact fine_live _ rfl rfl
      · contradiction
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · contradiction
      · cases ok
        refine fine_set _ rfl fun done => ?_
        have both : (false || (x.frames.isEmpty && rest.isEmpty)) = true := done
        rw [Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff] at both
        exact both.2
  · next empty =>
    split at ok
    · unfold rowStep at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · obtain ⟨_, windows, ok⟩ := Machine.stamped ok
          refine controls_fine (st := { x with steps := x.steps + 1, completed := false, windows })
            (base.same ?_) rfl empty ok
          rw [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]
    · split at ok
      · contradiction
      · split at ok
        · split at ok
          · cases ok
            exact fine_live _ (StepWalk.goto_id _ _) (FrameReach.goto_fields _ _).2.1
          · contradiction
        · contradiction
    · split at ok
      · contradiction
      · split at ok
        · cases ok
          exact fine_live _ (StepWalk.goto_id _ _) (FrameReach.goto_fields _ _).2.1
        · contradiction
    · simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact fine_live _ rfl rfl)
        | (cases ok; exact fine_live _ (StepWalk.goto_id _ _) (FrameReach.goto_fields _ _).2.1)

/-! ## The events of a step -/

theorem events_append {a n : Array Event} {more : List Event} {y : StrandId}
    (h : n.toList = a.toList ++ more) (others : ∀ e ∈ more, e.source ≠ .strand y) :
    strandEvents n y = strandEvents a y := by
  unfold strandEvents
  have none : more.filter (·.source == .strand y) = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simpa using others e he
  rw [h, List.filter_append, none, List.append_nil]

theorem source_strand {e : Event} {y : StrandId} (h : e.source = .strand y) : e.strand = y := by
  unfold Event.source at h
  split at h
  · split at h <;> cases h
  · cases h
    rfl

theorem source_host {e : Event} (h : e.byHost = true) (y : StrandId) : e.source ≠ .strand y := by
  unfold Event.source
  rw [ite_eq_left h]
  split <;> simp

theorem emit_last {m : Machine P} (rec : m.record = true) (s : StrandId) (k : EvKind) :
    last (m.emit s [k]).trace s = some k := by
  have tr : (m.emit s [k]).trace.toList =
      m.trace.toList ++ [({ strand := s, kind := k, origin := m.originOf s } : Event)] := by
    unfold Machine.emit
    rw [ite_eq_left rec]
    simp
  unfold last strandEvents
  rw [tr, List.filter_append]
  simp [Event.source]

/-- An end of life brings the release of the object's root, and is the strand's
last event then. -/
theorem life_brings {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {pend : List Pending}
    (rec : m.record = true) (h : endOfLife m s o r = .ok (n, pend)) :
    pend = [] ∨ ∃ k walk, pend = [.release ⟨ObjKind.root k o, []⟩ walk] ∧
      last n.trace s = some (.endOfLife o false) := by
  simp only [endOfLife] at h
  split at h
  · cases h
  · rename_i ob _
    split at h
    · cases h
    · cases r with
      | none =>
        dsimp only at h
        split at h
        · rename_i walk _
          cases h
          exact .inr ⟨ob.kind, walk, rfl, emit_last (m := m.setObj o { ob with live := false }) rec s _⟩
        · cases h
      | some d =>
        dsimp only at h
        repeat' split at h
        all_goals first
          | contradiction
          | (cases h; exact .inl rfl)

/-! ## The invariant -/

/-- What every machine an execution reaches keeps of the steps its strands
owe. -/
structure Inv (m : Machine P) : Prop where
  roots : ∀ t ∈ m.strands, Rooted m.trace t
  done : ∀ t ∈ m.strands, t.completed = true → t.pending = []

theorem Rooted.moved {t t' : Array Event} {st : Strand P} (h : Rooted t st)
    (same : strandEvents t' st.id = strandEvents t st.id) : Rooted t' st := by
  intro before after p w o eq root
  obtain ⟨a, b⟩ := h before after p w o eq root
  refine ⟨a, ?_⟩
  unfold last at b ⊢
  rw [same]
  exact b

theorem Inv.start [Code C P] (c : C) : Inv (Machine.start c : Machine P) := by
  have none : ∀ t ∈ (Machine.start c : Machine P).strands, t.pending = [] := by
    intro t ht
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    rw [ht]
  refine ⟨fun t ht => Rootless.rooted ?_, fun t ht _ => none t ht⟩
  rw [none t ht]
  exact rootless_nil

/-- A step a strand owes. -/
theorem owed_step {a u : Machine P} {x st : Strand P} {p : Pending} {rest : List Pending} {es : List Effect}
    (rec : a.record = true) (h : Rooted a.trace x) (owes : x.pending = p :: rest) (queue : st.pending = rest)
    (ok : pendingStep a st p = .next u es) :
    ∃ X : Strand P, X.id = st.id ∧ Rooted u.trace X ∧
      ∀ t ∈ u.strands, t = X ∨ (t ∈ a.strands ∧ t.id ≠ st.id) := by
  have free : Rootless rest := h.rest owes
  cases p with
  | release q walk =>
    simp only [pendingStep] at ok
    split at ok
    · rename_i m' pend made
      cases ok
      refine ⟨{ st with pending := pend ++ st.pending }, rfl, Rootless.rooted ?_, fun t ht => ?_⟩
      · refine Rootless.append (ends_rootless ?_) (by rw [queue]; exact free)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, E, _⟩ := ReplayOwed.released made
        intro q' hq
        obtain ⟨y, _, eq⟩ := E.queued q' hq
        exact ⟨_, _, eq⟩
      · rcases mem_set ht with e | ⟨ht, ne⟩
        · exact .inl e
        · exact .inr ⟨by rw [← release_strands made]; exact ht, ne⟩
    · cases ok
  | endOfLife o r =>
    simp only [pendingStep] at ok
    split at ok
    · rename_i m' pend made
      cases ok
      refine ⟨{ st with pending := pend ++ st.pending }, rfl, ?_, fun t ht => ?_⟩
      · rcases life_brings rec made with none | ⟨k, w, brought, final⟩
        · refine Rootless.rooted ?_
          rw [none, queue]
          exact free
        · intro before after p' w' o' eq root
          have eq' : Pending.release ⟨k.root o, []⟩ w :: rest = before ++ .release p' w' :: after := by
            rw [← eq, brought, queue]
            rfl
          cases before with
          | nil =>
            injection eq' with head _
            injection head with place _
            subst place
            obtain ⟨rfl, _⟩ := isRoot_kind root
            exact ⟨rfl, final⟩
          | cons b before =>
            injection eq' with _ tail
            exact absurd root (free p' w' o' (by rw [tail]; exact List.mem_append_right _ List.mem_cons_self))
      · rcases mem_set ht with e | ⟨ht, ne⟩
        · exact .inl e
        · exact .inr ⟨by rw [← endOfLife_strands made]; exact ht, ne⟩
    · cases ok
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      refine ⟨{ st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }, rfl,
        Rootless.rooted (by rw [← queue] at free; exact free), fun t ht => ?_⟩
      rcases mem_set ht with e | ⟨ht, ne⟩
      · exact .inl e
      · refine .inr ⟨?_, ne⟩
        rw [Machine.dropActivation_strands, Machine.emit_strands] at ht
        exact ht

theorem Inv.strand [Code C P] {c : C} {env : Env} {a n : Machine P} {s : StrandId} (h : Inv a)
    (nd : (a.strands.map (·.id)).Nodup) (rec : a.record = true) (step : stepAt c env a (.strand s) = some n) :
    Inv n := by
  have kept : Kept s a n := (keptWalk c env s).step (.refl s a) step
  obtain ⟨u, eff, raw⟩ := stepBy_next step
  obtain ⟨going, ⟨x, here, live⟩, room⟩ := stepStrand_next_shape raw
  have eqn : n = commit u eff := by
    simp only [stepAt, stepBy, raw] at step
    split at step
    · cases step
      rfl
    · cases step
  have mem : x ∈ a.strands := List.mem_of_find?_eq_some here
  have id : x.id = s := StepWalk.found_id here
  have only : ∀ t ∈ a.strands, t.id = s → t = x := fun t ht e =>
    Option.some.inj ((strand?_of_nodup nd ht).symm.trans (by rw [e]; exact here))
  have fine : Fine s n := by
    rw [eqn]
    exact (strandStep_fine nd here raw).same rfl
  have keep : ∀ y, y ≠ s → strandEvents n.trace y = strandEvents a.trace y := by
    intro y ne
    obtain ⟨more, tr, own⟩ := (StepEvents.strandStep here raw).log
    refine events_append (more := more) (by rw [eqn]; exact tr) fun e he src => ne ?_
    exact (source_strand src).symm.trans (own e he).1
  have other : ∀ t ∈ a.strands, t.id ≠ s → Rooted n.trace t ∧ (t.completed = true → t.pending = []) :=
    fun t ht ne => ⟨(h.roots t ht).moved (keep t.id ne), h.done t ht⟩
  have all : ∀ t ∈ n.strands, Rooted n.trace t ∧ (t.completed = true → t.pending = []) := by
    cases owes : x.pending with
    | nil =>
      have empty : ∀ t ∈ a.strands, t.id = s → t.pending = [] := fun t ht e => by rw [only t ht e]; exact owes
      intro t ht
      rcases kept empty t ht with ⟨old, ne⟩ | ⟨e, free⟩ | none
      · exact other t old ne
      · exact ⟨free.rooted, fine t ht e⟩
      · exact ⟨Rootless.rooted (by rw [none]; exact rootless_nil), fun _ => none⟩
    | cons p rest =>
      rw [stepStrand_pending going here live room owes] at raw
      obtain ⟨X, idX, rooted, strands⟩ := owed_step rec (h.roots x mem) owes rfl raw
      have idX' : X.id = s := idX.trans id
      intro t ht
      have ht' : t ∈ u.strands := by
        rw [eqn] at ht
        exact ht
      rcases strands t ht' with rfl | ⟨old, ne⟩
      · refine ⟨?_, fine t ht idX'⟩
        rw [eqn]
        exact rooted
      · exact other t old fun e => ne (e.trans id.symm)
  exact ⟨fun t ht => (all t ht).1, fun t ht => (all t ht).2⟩

theorem Inv.host [Code C P] {c : C} {env : Env} {a n : Machine P} {s : StrandId} (h : Inv a)
    (step : stepAt c env a (.host s) = some n) : Inv n := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  next x here =>
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  next b made =>
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases step
    have strands : u.strands = a.strands := by rw [writePairs_strands hpairs, Machine.emit_strands]
    obtain ⟨more, tr, _⟩ := ((StepEvents.Before.start here).emit _ |>.writes hpairs).log
    have same : ∀ y, strandEvents (u.markHost a.trace.size).trace y = strandEvents a.trace y := by
      intro y
      refine events_append (Machine.markHost_append tr) fun e he => ?_
      obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
      exact source_host rfl y
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some here
    have old : ∀ t : Strand P, t ∈ a.strands →
        Rooted (u.markHost a.trace.size).trace t ∧ (t.completed = true → t.pending = []) :=
      fun t ht => ⟨(h.roots t ht).moved (same t.id), h.done t ht⟩
    have all : ∀ (md : Mode P), ∀ t ∈ ((u.markHost a.trace.size).setStrand { x with mode := md }).strands,
        Rooted (u.markHost a.trace.size).trace t ∧ (t.completed = true → t.pending = []) := by
      intro md t ht
      rcases mem_set ht with rfl | ⟨ht, _⟩
      · exact old x mem
      · refine old t ?_
        rw [← strands]
        exact ht
    exact ⟨fun t ht => (all _ t ht).1, fun t ht => (all _ t ht).2⟩

theorem Inv.terminate [Code C P] {c : C} {env : Env} {a n : Machine P} (h : Inv a)
    (step : stepAt c env a .terminate = some n) : Inv n := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold terminateStep at step
  split at step <;> try contradiction
  next k status _ =>
  split at step <;> try contradiction
  cases step
  refine ⟨fun t ht => (h.roots t ht).moved ?_, fun t ht => h.done t ht⟩
  show strandEvents (if a.record then a.trace.push _ else a.trace) t.id = _
  split
  · exact events_append (more := [_]) Array.toList_push fun e he => by
      rw [List.mem_singleton.mp he]
      exact source_host rfl _
  · rfl

theorem inv_reaches [Code C P] {c : C} {env : Env} {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    Inv m := by
  refine reaches_invariant Inv (Inv.start c) ?_ reach
  intro m n src reached h step
  cases src with
  | strand s =>
    exact h.strand (strandIds_nodup reached)
      (FrameStep.inv_reaches reached (FrameStep.inv_start c)).record step
  | host s => exact h.host step
  | terminate => exact h.terminate step

/-! ## What a reached machine owes of one object -/

theorem most_one {f : Pending → Bool} : ∀ {L : List Pending},
    (∀ before x after, L = before ++ x :: after → f x = true → before = []) → L.countP f ≤ 1
  | [], _ => Nat.zero_le _
  | q :: L, h => by
    have zero : L.countP f = 0 := List.countP_eq_zero.mpr fun x hx fx => by
      obtain ⟨b, a, eq⟩ := List.append_of_mem hx
      have no := h (q :: b) x a (by rw [eq]; rfl) fx
      cases no
    rw [List.countP_cons, zero]
    split <;> omega

theorem flat_one {f : Pending → Bool} : ∀ {L : List (Strand P)}, (L.map (·.id)).Nodup →
    (∀ t ∈ L, t.pending.countP f ≤ 1) →
    (∀ t ∈ L, ∀ u ∈ L, 0 < t.pending.countP f → 0 < u.pending.countP f → t.id = u.id) →
    (L.flatMap (·.pending)).countP f ≤ 1
  | [], _, _, _ => Nat.zero_le _
  | t :: L, nd, one, two => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.flatMap_cons, List.countP_append]
    by_cases zero : t.pending.countP f = 0
    · rw [zero, Nat.zero_add]
      exact flat_one nd.2 (fun u hu => one u (List.mem_cons_of_mem _ hu)) fun u hu v hv =>
        two u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    · have none : (L.flatMap (·.pending)).countP f = 0 := List.countP_eq_zero.mpr fun q hq fq => by
        obtain ⟨u, hu, hq⟩ := List.mem_flatMap.mp hq
        have same := two t List.mem_cons_self u (List.mem_cons_of_mem _ hu) (Nat.pos_of_ne_zero zero)
          (List.countP_pos_iff.mpr ⟨q, hq, fq⟩)
        exact nd.1 (same ▸ List.mem_map_of_mem hu)
      rw [none]
      exact one t List.mem_cons_self

theorem flat_due {f : Pending → Bool} {o : ObjId} : ∀ {L : List (Strand P)},
    (∀ t ∈ L, ∀ q ∈ t.pending, f q = true → ∃ r, q = .endOfLife o r) →
    (L.flatMap (·.pending)).countP f ≤ Reachability.total L o
  | [], _ => Nat.zero_le _
  | t :: L, h => by
    rw [List.flatMap_cons, List.countP_append, Reachability.total_cons]
    have here : t.pending.countP f ≤ Reachability.due t.pending o := by
      unfold Reachability.due
      rw [← List.countP_eq_length_filter]
      refine List.countP_mono_left fun q hq fq => ?_
      obtain ⟨r, rfl⟩ := h t List.mem_cons_self q hq fq
      simp
    exact Nat.add_le_add here (flat_due fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem eq_of_short {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  match l, h with
  | [], _ => cases ha
  | [c], _ => rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  | _ :: _ :: _, h => simp at h

theorem last_event {t : Array Event} {s : StrandId} {k : EvKind} (h : last t s = some k) :
    ∃ e ∈ t.toList, e.strand = s ∧ e.kind = k := by
  obtain ⟨e, found, kind⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨init, eq⟩ := List.getLast?_eq_some_iff.mp found
  have mem : e ∈ strandEvents t s := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨mem, src⟩ := List.mem_filter.mp mem
  exact ⟨e, mem, source_strand (by simpa using src), kind⟩

theorem ended_mem {t : List Event} {o : ObjId} {e : Event} {b : Bool} (he : e ∈ t) (kind : e.kind = .endOfLife o b) :
    e ∈ t.filter fun e => match e.kind with
      | .endOfLife i _ => i == o
      | _ => false :=
  List.mem_filter.mpr ⟨he, by simp [kind]⟩

/-- A machine whose strands owe what those of a reached one do is one the
cleanups can be done of, where they own what they release. -/
theorem _root_.Kernel.cleanable_of {m : Machine P} (inv : Inv m) (safe : Reachability.Safe m)
    (owes : ∀ t ∈ m.strands, ∀ x ∈ t.pending, OtherStep.Owed m t x) (distinct : m.Distinct)
    (counted : StoredHandlesCounted m) (noShared : FrozenHoldsNoShared m) (owned : CleanupOwned m)
    (recorded : m.record = true) : m.Cleanable := by
  have balance : ∀ o, Reachability.Balance (m.obj? o) (Reachability.ended m.trace.toList o)
      (Reachability.total m.strands o) := safe.2.2.2.2.2
  -- A release owed of a frozen or one-word object's root is the object's cleanup.
  have clean : ∀ st ∈ m.strands, ∀ p walk o, Pending.release p walk ∈ st.pending → IsRoot p.root o →
      m.cleanupObject? p = some o := by
    intro st hst p walk o mem root
    rcases owes st hst _ mem with ⟨i, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
    · obtain ⟨rfl, _⟩ := isRoot_kind root
      exact ReplayCleanup.cleanup_clean hob dead zero
    · rcases root with root | root <;> simp [Access.admitted, root] at adm
  refine {
    distinct := distinct
    counted := counted
    noShared := noShared
    owned := owned
    once := fun o un => ?_
    follows := fun st hst before after p walk o eq root => ?_
    done := inv.done
    recorded := recorded
    lives := fun s e own o b kind => ?_ }
  · obtain ⟨ob, hob, kind⟩ : ∃ ob, m.obj? o = some ob ∧ ob.kind ≠ .shared := by
      unfold Machine.unshared at un
      cases hob : m.obj? o with
      | none => simp [hob] at un
      | some ob => exact ⟨ob, rfl, by simpa [hob] using un⟩
    have both := balance o
    rw [hob] at both
    cases alive : ob.live with
    | true =>
      -- Of a live object only its end of life is owed.
      have most := both.2
      simp only [Reachability.live, alive, ite_true] at most
      refine Nat.le_trans (flat_due (o := o) fun t ht q hq cl => ?_) (Nat.le_trans (Nat.le_add_right _ _) most)
      cases q with
      | endOfLife o' r =>
        have e : o' = o := by simpa [Machine.cleans] using cl
        exact ⟨r, by rw [e]⟩
      | drop a => simp [Machine.cleans] at cl
      | release p w =>
        have e : m.cleanupObject? p = some o := by simpa [Machine.cleans] using cl
        obtain ⟨ob', hob', dead, _⟩ := ReplayCleanup.cleanup_some e
        obtain rfl := Option.some.inj (hob.symm.trans hob')
        rw [alive] at dead
        cases dead
    | false =>
      -- Of a dead one only the release behind its one end of life is.
      have none : Reachability.total m.strands o = 0 := by
        have most := both.2
        simp only [Reachability.live, alive, Bool.false_eq_true, ite_false] at most
        omega
      have few : Reachability.ended m.trace.toList o ≤ 1 := by
        have most := both.1
        simpa [Reachability.dead, alive] using most
      have first : ∀ t ∈ m.strands, ∀ before q after, t.pending = before ++ q :: after → m.cleans o q = true →
          before = [] ∧ last m.trace t.id = some (.endOfLife o false) := by
        intro t ht before q after eq cl
        have mem : q ∈ t.pending := by
          rw [eq]
          exact List.mem_append_right _ List.mem_cons_self
        cases q with
        | endOfLife o' r =>
          exfalso
          have e : o' = o := by simpa [Machine.cleans] using cl
          subst e
          have zero : Reachability.due t.pending o' = 0 :=
            Nat.eq_zero_of_le_zero (none ▸ Reachability.due_le ht o')
          unfold Reachability.due at zero
          rw [List.length_eq_zero_iff] at zero
          exact List.filter_eq_nil_iff.mp zero _ mem (by simp)
        | drop a => simp [Machine.cleans] at cl
        | release p w =>
          have e : m.cleanupObject? p = some o := by simpa [Machine.cleans] using cl
          obtain ⟨ob', hob', _, _, place⟩ := ReplayCleanup.cleanup_some e
          obtain rfl := Option.some.inj (hob.symm.trans hob')
          refine inv.roots t ht before after p w o eq ?_
          rw [place]
          cases k : ob.kind with
          | shared => exact absurd k kind
          | frozen => exact .inl rfl
          | word => exact .inr rfl
      refine flat_one distinct.strands (fun t ht => most_one fun before q after eq cl => (first t ht _ _ _ eq cl).1) ?_
      have event : ∀ t ∈ m.strands, 0 < t.pending.countP (m.cleans o) →
          ∃ e ∈ m.trace.toList, e.strand = t.id ∧ e.kind = .endOfLife o false := by
        intro t ht pos
        obtain ⟨q, hq, cl⟩ := List.countP_pos_iff.mp pos
        obtain ⟨b, a, eq⟩ := List.append_of_mem hq
        exact last_event (first t ht b q a eq cl).2
      intro t ht u hu pt pu
      obtain ⟨e, he, se, ke⟩ := event t ht pt
      obtain ⟨e', he', se', ke'⟩ := event u hu pu
      have same : e = e' := eq_of_short few (ended_mem he ke) (ended_mem he' ke')
      rw [← se, ← se', same]
  · obtain ⟨none, final⟩ := inv.roots st hst before after p walk o eq root
    refine ⟨clean st hst p walk o (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self) root, ?_, final⟩
    rw [none]
    intro x hx
    cases hx
  · have pos : 0 < Reachability.ended m.trace.toList o :=
      List.length_pos_of_mem (ended_mem (List.mem_filter.mp own).1 kind)
    have most := (balance o).1
    cases hob : m.obj? o with
    | none =>
      rw [hob] at most
      simp only [Reachability.dead] at most
      omega
    | some ob =>
      refine ⟨ob, rfl, ?_⟩
      cases alive : ob.live with
      | false => rfl
      | true =>
        rw [hob] at most
        simp only [Reachability.dead, alive, ite_true] at most
        omega

/-- A machine an execution reaches is one the cleanups can be done of. -/
theorem _root_.Kernel.cleanable_of_reaches [Code C P] {c : C} {env : Env} {m : Machine P}
    (premises : CleanupPremises c env) (reached : Reaches c env.unordered (Machine.start c) m) : m.Cleanable :=
  cleanable_of (inv_reaches reached) (Reachability.reached reached)
    (OtherStep.Inv.path reached (OtherStep.Inv.start c)).owes (distinct_of_reaches reached)
    (premises.counted m reached).stored (premises.noShared m reached) (premises.owned m reached)
    (FrameStep.inv_reaches reached (FrameStep.inv_start c)).record

end CleanupReached
end Kernel
