import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.ReplaySides

/-! # The counts of ordered effects a step takes and the events it makes

A machine counts the shared effects, the host effects and the ends of the
execution so far, and a step advances each count by the effects of that kind
it took (`commit`). The events the step adds name the same effects: as many of
them are shared (`Event.shared`), of the host (`Event.host`) and ends
(`Event.ending`). `Tally` pairs the two through the operations a step
composes; `strandTally` proves it by cases on the step function, and
`stepCountsFromEvents` for a step of any source.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace StepCounts

variable {P : Type}

/-! ## Events by kind -/

def sharedKind (k : EvKind) : Bool := Event.shared { strand := [], kind := k, origin := [] }
def hostKind (k : EvKind) : Bool := Event.host { strand := [], kind := k, origin := [] }
def endingKind (k : EvKind) : Bool := Event.ending { strand := [], kind := k, origin := [] }

/-- An event that is no ordered effect the machine counts. -/
def Plain (k : EvKind) : Prop := sharedKind k = false ∧ hostKind k = false ∧ endingKind k = false

theorem plainAccess {x : Access} (h : x.shared = false) : Plain (.access x) := ⟨h, rfl, rfl⟩

/-- A write or a consumption that is no claim is no shared effect. -/
theorem notShared {x : Access} (h : x.kind ≠ .read) (h' : x.claim = false) : x.shared = false := by
  unfold Access.shared
  split
  · simp [h, h']
  · rfl

theorem plainWrite (p : Place) : Plain (.access { kind := .write, place := p }) :=
  plainAccess (notShared (by simp) rfl)

theorem plainConsume (p : Place) : Plain (.access { kind := .consume, place := p }) :=
  plainAccess (notShared (by simp) rfl)

theorem plainOne {k : EvKind} (h : Plain k) : ∀ k' ∈ [k], Plain k' := by
  intro k' hk
  rw [List.mem_singleton.mp hk]
  exact h

theorem plainArgs (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, Plain k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at he
  | some ts =>
    simp [ht] at he
    subst he
    exact ⟨rfl, rfl, rfl⟩

theorem plainExit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, Plain k := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  exact ⟨rfl, rfl, rfl⟩

/-! ## The tally of a machine's operations -/

/-- Machine `n`, built from `m`, has `m`'s counts, and appended to its trace
as many shared events, host events and ends as `es` has effects of each kind.
-/
structure Tally (m n : Machine P) (es : List Effect) : Prop where
  shared : n.shared = m.shared
  host : n.hostDone = m.hostDone
  ends : n.ends = m.ends
  record : n.record = m.record
  events : ∃ new : List Event, n.trace.toList = m.trace.toList ++ new ∧
    new.countP Event.shared = es.count .shared ∧ new.countP Event.host = es.count .host ∧
    new.countP Event.ending = es.count .ending

variable {a m n u : Machine P} {es fs : List Effect} {y : StrandId}

/-- An operation that changes no count and makes no event. -/
theorem Tally.silent (trace : n.trace = m.trace) (record : n.record = m.record) (shared : n.shared = m.shared)
    (host : n.hostDone = m.hostDone) (ends : n.ends = m.ends) : Tally m n [] :=
  ⟨shared, host, ends, record, [], by rw [trace, List.append_nil], rfl, rfl, rfl⟩

theorem Tally.refl (m : Machine P) : Tally m m [] := .silent rfl rfl rfl rfl rfl

theorem Tally.trans (h : Tally m n es) (k : Tally n u fs) : Tally m u (es ++ fs) := by
  obtain ⟨new, tr, s1, h1, e1⟩ := h.events
  obtain ⟨new', tr', s2, h2, e2⟩ := k.events
  refine ⟨k.shared.trans h.shared, k.host.trans h.host, k.ends.trans h.ends, k.record.trans h.record,
    new ++ new', by rw [tr', tr, List.append_assoc], ?_, ?_, ?_⟩
  · rw [List.countP_append, List.count_append, s1, s2]
  · rw [List.countP_append, List.count_append, h1, h2]
  · rw [List.countP_append, List.count_append, e1, e2]

/-- Then an operation that takes no ordered effect. -/
theorem Tally.more (h : Tally m n es) (k : Tally n u []) : Tally m u es := by
  have := h.trans k
  rwa [List.append_nil] at this

/-- The same tally by other effects of the same counts. -/
theorem Tally.as (h : Tally m n es) (s : es.count .shared = fs.count .shared)
    (o : es.count .host = fs.count .host) (e : es.count .ending = fs.count .ending) : Tally m n fs := by
  obtain ⟨new, tr, s1, h1, e1⟩ := h.events
  exact ⟨h.shared, h.host, h.ends, h.record, new, tr, s1.trans s, h1.trans o, e1.trans e⟩

theorem emitTally (hr : m.record = true) (y : StrandId) {ks : List EvKind}
    (s : ks.countP sharedKind = es.count .shared) (h : ks.countP hostKind = es.count .host)
    (e : ks.countP endingKind = es.count .ending) : Tally m (m.emit y ks) es := by
  have eq := FrameStep.emit_eq m y ks hr
  refine ⟨by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, FrameStep.emitted m y ks, ?_, ?_, ?_, ?_⟩
  · rw [eq]
    exact FrameStep.trace_toList_append _ _
  · unfold FrameStep.emitted
    rw [List.countP_map]
    exact s
  · unfold FrameStep.emitted
    rw [List.countP_map]
    exact h
  · unfold FrameStep.emitted
    rw [List.countP_map]
    exact e

theorem none_of {p : EvKind → Bool} {ks : List EvKind} (h : ∀ k ∈ ks, p k = false) : ks.countP p = 0 :=
  List.countP_eq_zero.mpr fun k hk => by
    rw [h k hk]
    simp

theorem Tally.emit (h : Tally m n es) (y : StrandId) {ks : List EvKind} (plain : ∀ k ∈ ks, Plain k) :
    Tally m (n.emit y ks) es := by
  refine h.more ?_
  cases hr : n.record with
  | true =>
    exact emitTally (by exact hr) y (none_of fun k hk => (plain k hk).1) (none_of fun k hk => (plain k hk).2.1)
      (none_of fun k hk => (plain k hk).2.2)
  | false =>
    have eq : n.emit y ks = n.noteBindings ks := by
      simp [Machine.emit, hr]
    rw [eq]
    exact .silent rfl rfl rfl rfl rfl

theorem Tally.setStrand (h : Tally m n es) (st : Strand P) : Tally m (n.setStrand st) es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.setCounts (h : Tally m n es) (o : StrandId) (k : Counts) : Tally m (n.setCounts o k) es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.noteLaunch (h : Tally m n es) (o : StrandId) (site : Nat) (pt : P) :
    Tally m (n.noteLaunch o site pt) es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.setObj (h : Tally m n es) (o : ObjId) (ob : Obj) : Tally m (n.setObj o ob) es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.store (h : Tally m n es) (t : Store) : Tally m { n with store := t } es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.ended (h : Tally m n es) (v : Held) : Tally m { n with ended := some v } es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.drops (h : Tally m n es) (acts : List ActId) : Tally m (n.dropActivations acts) es :=
  h.more (.silent rfl rfl rfl rfl rfl)

theorem Tally.claims (h : Tally m n es) (xs : List Access) : Tally m (n.noteClaims xs) es := by
  induction xs generalizing n with
  | nil => exact h
  | cons x xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> try exact h
    split <;> first | exact h | exact h.setObj _ _

theorem Tally.lastReturn (h : Tally m n es) (y : StrandId) (act : ActId) : Tally m (n.lastReturn y act) es := by
  rcases Machine.lastReturn_cases n y act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit y (plainExit _ _)).drops _

theorem Tally.write (h : Tally m n es) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n y hs p v = .ok u) : Tally m u es := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  refine (h.store _).emit y fun k hk => ?_
  rcases ReplaySides.ofWrite_kinds k hk with rfl | ⟨r, ts, b, rfl⟩
  · exact plainWrite p
  · exact ⟨rfl, rfl, rfl⟩

theorem Tally.writes {hs : List ObjId} {ps : List (Place × Held)} (h : Tally m n es)
    (ok : writePairs n y hs ps = .ok u) : Tally m u es := by
  induction ps generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨q, w⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i hw
      exact ih (h.write hw) ok
    · cases ok

theorem Tally.create (h : Tally m n es) {hs : List ObjId} {i : ObjId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create n y hs i k w v p = .ok u) : Tally m u es := by
  simp only [Kernel.create] at ok
  refine Tally.write (Tally.emit (h.more (by exact .silent rfl rfl rfl rfl rfl)) y ?_) ok
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact plainWrite _

theorem Tally.share (h : Tally m n es) {hs : List ObjId} {i : ObjId} {p : Place}
    (ok : Kernel.share n y hs i p = .ok u) : Tally m u es := by
  simp only [Kernel.share] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact Tally.write ((h.setObj _ _).emit y (plainOne ⟨rfl, rfl, rfl⟩)) ok

theorem Tally.begin (h : Tally m n es) {i : ObjId} (ok : beginStatement n y i = .ok u) : Tally m u es := by
  simp only [beginStatement] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact (h.setObj _ _).emit y (plainOne ⟨rfl, rfl, rfl⟩)

theorem Tally.endOne (h : Tally m n es) {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle n y i r = .ok (u, ps)) : Tally m u es := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (h.setObj _ _).emit y (plainOne ⟨rfl, rfl, rfl⟩))

theorem Tally.endMany {is : List ObjId} {ps : List Pending} (h : Tally m n es)
    (ok : endHandles n y is = .ok (u, ps)) : Tally m u es := by
  induction is generalizing n ps with
  | nil =>
    simp only [endHandles] at ok
    cases ok
    exact h
  | cons i is ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact ih (h.endOne first) rest

theorem Tally.complete {is : List ObjId} {ps : List Pending} (h : Tally m n es)
    (ok : completeStatement n y is = .ok (u, ps)) : Tally m u es := by
  induction is generalizing n ps with
  | nil =>
    simp only [completeStatement] at ok
    cases ok
    exact h
  | cons i is ih =>
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact ih ((h.emit y (plainOne ⟨rfl, rfl, rfl⟩)).endOne first) rest

theorem Tally.release (h : Tally m n es) {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w n y p = .ok (u, ps)) : Tally m u es := by
  simp only [Kernel.release] at ok
  split at ok <;> try contradiction
  repeat' split at ok
  all_goals first
    | (cases ok; exact (h.store _).emit y (plainOne (plainConsume p)))
    | exact ((h.store _).emit y (plainOne (plainConsume p))).endMany ok
    | exact (((h.store _).emit y (plainOne (plainConsume p))).emit y (plainOne ⟨rfl, rfl, rfl⟩)).endMany ok

theorem Tally.life (h : Tally m n es) {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife n y i r = .ok (u, ps)) : Tally m u es := by
  simp only [endOfLife] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (h.setObj _ _).emit y (plainOne ⟨rfl, rfl, rfl⟩))
    | (cases ok
       refine (((h.setObj _ _).emit y (plainOne ⟨rfl, rfl, rfl⟩)).store _).emit y ?_
       intro e he
       simp only [List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl
       · exact plainConsume _
       · exact plainWrite _)

/-- A place a lifecycle write may write is no one-word cell's word. -/
theorem writtenPlain {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite n y hs p v = .ok u) :
    Plain (.access { kind := .read, place := p }) := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i hd _
  simp only [Access.defined, Bool.and_eq_true] at hd
  refine plainAccess ?_
  have adm := hd.2
  unfold Access.admitted at adm
  unfold Access.shared
  split
  · rename_i hw
    have hw : p.root = _ := hw
    simp [hw] at adm
  · rfl

theorem plainCopies (acts : List ActId) (i : Nat) :
    ∀ k ∈ acts.map fun act => EvKind.access { kind := .read, place := copyPlace act i }, Plain k := by
  intro k hk
  obtain ⟨act, _, rfl⟩ := List.mem_map.mp hk
  exact ⟨rfl, rfl, rfl⟩

theorem Tally.reduceOne (h : Tally m n es) {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (ok : reduceCell n y r acts i cl = .ok u) : Tally m u es := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact Tally.write (h.emit y (plainCopies acts i)) ok
    | (refine Tally.write (h.emit y ?_) ok
       intro k hk
       rcases List.mem_cons.mp hk with rfl | hk
       · exact writtenPlain ok
       · exact plainCopies acts i k hk)
    | (cases ok; exact h.emit y (plainCopies acts i))

theorem Tally.reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    (h : Tally m n es) (ok : reduceCells n y r acts i cells = .ok u) : Tally m u es := by
  induction cells generalizing n i with
  | nil =>
    simp only [reduceCells] at ok
    cases ok
    exact h
  | cons cl cs ih =>
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i first
    exact ih (h.reduceOne first) ok

theorem Tally.results {r : StrandReach} {ids : List StrandId} (h : Tally m n es)
    (ok : joinResults n y r ids = .ok u) : Tally m u es := by
  induction ids generalizing n with
  | nil =>
    simp only [joinResults] at ok
    cases ok
    exact h
  | cons i is ih =>
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | exact ih h ok
      | (rename_i hw; exact ih (h.write hw) ok)

theorem Tally.launch {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat} (h : Tally m n es) :
    Tally m (startMembers n y o site cells r i entries).1 es := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine Tally.emit (h.more (by exact .silent rfl rfl rfl rfl rfl)) y ?_
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨rfl, rfl, rfl⟩
    · exact plainArgs _ _ k hk

theorem Tally.inOrder {o : StrandId} {site : Nat} {entries : List (P × List (String × Held))} {i : Nat}
    (h : Tally m n es) : Tally m (inOrderMembers n o site i entries).1 es := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers_cons]
    exact ih (h.more (.silent rfl rfl rfl rfl rfl))

/-! ## A row -/

theorem effects_shared {α : Type} (l : List α) : (l.map fun _ => Effect.shared).count .shared = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem effects_other {α : Type} (l : List α) {x : Effect} (h : x ≠ .shared) :
    (l.map fun _ => Effect.shared).count x = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons, List.count_cons, ih]
    simp [Ne.symm h]

theorem ends_none (os : List ObjId) {x : Effect} (h : ∀ o, x ≠ .handleEnd o) :
    (os.map Effect.handleEnd).count x = 0 := by
  induction os with
  | nil => rfl
  | cons o _ ih =>
    rw [List.map_cons, List.count_cons, ih]
    simp [Ne.symm (h o)]

theorem rowShared (evs : List RowEvent) : (evs.map RowEvent.toEvKind).countP sharedKind =
    ((RowEvent.accesses evs).filter Access.shared).length := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    rw [List.map_cons, List.countP_cons, ih]
    cases e with
    | access x v =>
      have eq : RowEvent.accesses (.access x v :: evs) = x :: RowEvent.accesses evs := rfl
      rw [eq, List.filter_cons]
      show _ + (if x.shared = true then 1 else 0) = _
      split <;> simp
    | refBind r ts b => rfl

theorem rowTally (hr : a.record = true) (t : Store) (y : StrandId) (evs : List RowEvent) :
    Tally a ((({ a with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims
        (RowEvent.accesses evs))
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  have base : Tally a ({ a with store := t } : Machine P) [] := .silent rfl rfl rfl rfl rfl
  have events : Tally ({ a with store := t } : Machine P) (({ a with store := t } : Machine P).emit y
      (evs.map RowEvent.toEvKind)) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
    refine emitTally (by exact hr) y ((rowShared evs).trans (effects_shared _).symm) ?_ ?_
    · rw [effects_other _ (by simp)]
      refine none_of fun k hk => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
      cases e <;> rfl
    · rw [effects_other _ (by simp)]
      refine none_of fun k hk => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
      cases e <;> rfl
  exact (base.trans events).claims _

/-- What a control adds to the effects of its row. -/
def Adds (m n : Machine P) (eff es : List Effect) : Prop := ∃ more, es = eff ++ more ∧ Tally m n more

theorem adds_none {eff : List Effect} (h : Tally m n []) : Adds m n eff eff :=
  ⟨[], (List.append_nil _).symm, h⟩

theorem controls {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} (hr : m.record = true)
    {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env m st f callers ctl accs eff = .next n es) : Adds m n eff es := by
  have h := Tally.refl m
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact adds_none (h.setStrand _)
  case call entry args dests resume =>
    cases ok
    exact adds_none (((((h.store _).emit _ (plainArgs _ _)).setCounts _ _)).setStrand _)
  case ret results =>
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok
         have base := h.ended (.owned (results.head?.getD .unit))
         have last : Tally ({ m with ended := some (.owned (results.head?.getD .unit)) } : Machine P)
             (({ m with ended := some (.owned (results.head?.getD .unit)) } : Machine P).emit st.id [.ended])
             [.host, .ending] := emitTally (by exact hr) _ rfl rfl rfl
         exact ⟨_, rfl, base.trans last⟩)
      | (rename_i hw
         cases ok
         exact adds_none ((h.write hw).setStrand _))
      | (cases ok
         exact adds_none ((h.lastReturn _ _).setStrand _))
      | (rename_i hw
         cases ok
         exact adds_none ((((h.emit _ (plainExit _ _)).drops [f.act]).writes hw).setStrand _))
  case tail entry args rel =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact adds_none (((((h.store _).emit _ (plainArgs _ _)).setCounts _ _)).setStrand _)
  case start entry args dest next walk =>
    cases ok
    refine adds_none (Tally.setStrand (Tally.emit (h.more (by exact .silent rfl rfl rfl rfl rfl)) _ ?_) _)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨rfl, rfl, rfl⟩
    · exact plainArgs _ _ k hk
  case join =>
    cases ok
    exact adds_none (h.setStrand _)
  case joinOne =>
    split at ok
    · cases ok
      exact adds_none (h.setStrand _)
    · cases ok
  case overlap entries cells next =>
    split at ok
    · cases ok
      exact adds_none (((h.setCounts _ _).launch.noteLaunch _ _ _).setStrand _)
    · cases ok
      refine adds_none ((((h.setCounts _ _).inOrder.emit _ ?_).noteLaunch _ _ _).setStrand _)
      intro k hk
      obtain ⟨⟨frame, _, args⟩, _, hb⟩ := List.mem_flatMap.mp hk
      exact plainArgs frame.act args k hb
  case create =>
    split at ok
    · rename_i hc
      cases ok
      exact adds_none (((h.create hc).setCounts _ _).setStrand _)
    · cases ok
  case share =>
    split at ok
    · rename_i hc
      cases ok
      exact adds_none ((h.share hc).setStrand _)
    · cases ok
  case close handle dest next =>
    split at ok
    · rename_i hc
      cases ok
      simp only [Kernel.close] at hc
      split at hc <;> try contradiction
      rename_i got _
      rw [got]
      refine ⟨_, rfl, Tally.setStrand (Tally.endOne ?_ hc) _⟩
      have base := h.store ‹Store›
      refine base.trans (es := []) (emitTally (by exact hr) _ ?_ rfl rfl)
      have c := (plainConsume (st.reached handle)).1
      show List.countP sharedKind [_, _] = 1
      rw [List.countP_cons, c]
      rfl
    · cases ok
  case scopeExit ends rel next =>
    split at ok
    · cases ok
      refine adds_none (Tally.setStrand ?_ _)
      split
      · exact h
      · exact h.emit _ (plainOne ⟨rfl, rfl, rfl⟩)
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i hc
        cases ok
        exact adds_none ((h.begin hc).setStrand _)
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i hc
      cases ok
      exact ⟨_, rfl, ((h.complete hc).setStrand _).as (ends_none _ (by simp)).symm (ends_none _ (by simp)).symm
        (ends_none _ (by simp)).symm⟩
    · cases ok
  case host fn args waits dest writes next =>
    have g := h.setCounts f.origin
      { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }
    split at ok
    · split at ok
      · cases ok
      · cases ok
        exact ⟨_, rfl, (g.trans (emitTally (es := [.host]) (by exact hr) _ rfl rfl rfl)).setStrand _⟩
    · split at ok
      · cases ok
      · rename_i hw
        split at ok
        · rename_i hd
          cases ok
          exact ⟨_, rfl, (((g.trans (emitTally (es := [.host]) (by exact hr) _ rfl rfl rfl)).writes hw).write hd).setStrand _⟩
        · cases ok
  case input =>
    split at ok
    · rename_i hw
      cases ok
      exact adds_none (((h.write hw).setCounts _ _).setStrand _)
    · cases ok
  case endExecution fn args status =>
    split at ok
    · cases ok
    · cases ok
      have g := h.ended status
      exact ⟨_, rfl, (g.trans (emitTally (es := [.host, .host, .ending]) (by exact hr) _ rfl rfl rfl)).setCounts _ _⟩

/-! ## The other steps -/

theorem owed {st : Strand P} {p : Pending} (ok : pendingStep a st p = .next n es) : Tally a n es := by
  have h := Tally.refl a
  cases p with
  | release q w =>
    cases hr : Kernel.release w a st.id q with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      refine ((h.release hr).setStrand _).as ?_ ?_ ?_ <;>
        (split <;> first | rfl | exact (ends_none _ (by simp)).symm)
  | endOfLife i r =>
    cases hr : endOfLife a st.id i r with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      exact (h.life hr).setStrand _
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      exact ((h.emit _ (plainExit _ _)).drops [act]).setStrand _

/-- A guard's test, which reads no one-word cell, makes no shared effect. -/
theorem testShared {hs : List ObjId} {t : Test} {st : Store} {acc reads : List Access} {b : Bool}
    (ok : evalTest hs t st acc = .ok (b, reads)) (h : ∀ x ∈ acc, x.shared = false) :
    ∀ x ∈ reads, x.shared = false := by
  induction t generalizing acc with
  | read p k ih =>
    have plain : ({ kind := .read, place := p } : Access).shared = false := by
      unfold Access.shared
      split
      · rename_i w hw
        have hw : p.root = .word w := hw
        simp [evalTest, hw] at ok
      · rfl
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ ok ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton.mp hx]
        exact plain
    · cases ok
  | result b' =>
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ok.2 ▸ h
  | outside why => simp [evalTest] at ok

theorem atomics (hr : a.record = true) {st : Strand P} {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : P} (ok : atomicStep a st o header seen next = .next n es) :
    Tally a n es := by
  have h := Tally.refl a
  simp only [atomicStep] at ok
  split at ok
  · rename_i p _
    split at ok <;> try contradiction
    rename_i root _ _
    cases ok
    refine (emitTally (by exact hr) _ ?_ rfl rfl).setStrand _
    show List.countP sharedKind [_] = 1
    have : sharedKind (.access { kind := .read, place := p }) = true := by
      show Access.shared _ = true
      unfold Access.shared
      rw [show ({ kind := .read, place := p } : Access).place.root = _ from root]
      rfl
    rw [List.countP_cons, this]
    rfl
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i test
        cases ok
        have plain := testShared test (fun _ h => by cases h)
        refine (emitTally (by exact hr) _ ?_ ?_ ?_).setStrand _
        · rw [List.countP_cons, none_of]
          · rfl
          · intro k hk
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
            exact plain x hx
        · refine none_of fun k hk => ?_
          rcases List.mem_cons.mp hk with rfl | hk
          · rfl
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
            rfl
        · refine none_of fun k hk => ?_
          rcases List.mem_cons.mp hk with rfl | hk
          · rfl
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
            rfl
      · split at ok
        · cases ok
          exact h.setStrand _
        · cases ok

/-- The effects a strand's step takes are those its events name. -/
theorem strandTally {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId} (hr : a.record = true)
    (ok : stepStrand c env a s = .next n es) : Tally a n es := by
  obtain ⟨going, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape ok
  have h := Tally.refl a
  simp only [stepStrand, going, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases hp : x.pending with
  | cons p rest =>
    simp only [hp] at ok
    exact owed ok
  | nil =>
    cases mode : x.mode <;> simp only [hp, mode] at ok
    case run =>
      unfold rowStep at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · rename_i store evs ctl hrow
          have row := rowTally hr store x.id evs
          obtain ⟨more, rfl, t⟩ := controls (row.record.trans hr) ok
          exact row.trans t
    case joining ids cells next =>
      split at ok
      · cases ok
      · split at ok
        · rename_i hr'
          split at ok
          · rename_i hj
            cases ok
            refine ((((((h.emit s ?_).reduceAll hr').results hj).emit s ?_).drops _).setStrand _)
            · intro k hk
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
              exact ⟨rfl, rfl, rfl⟩
            · intro k hk
              obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
              exact plainExit _ act k hk
          · cases ok
        · cases ok
    case host k dest writes next produced =>
      split at ok
      · cases ok
      · split at ok
        · rename_i hw
          cases ok
          exact (Tally.write (emitTally (es := [.host]) (by exact hr) s rfl rfl rfl) hw).setStrand _
        · cases ok
    case atomic => exact atomics hr ok

/-- After the commit each count has advanced by its events. -/
theorem Tally.committed (h : Tally m n es) :
    (commit n es).shared = m.shared + (stepEvents m (commit n es)).countP Event.shared ∧
      (commit n es).hostDone = m.hostDone + (stepEvents m (commit n es)).countP Event.host ∧
      (commit n es).ends = m.ends + (stepEvents m (commit n es)).countP Event.ending := by
  obtain ⟨new, tr, s, o, e⟩ := h.events
  have ev : stepEvents m (commit n es) = new := by
    show n.trace.toList.drop m.trace.size = new
    rw [tr, ← Array.length_toList, List.drop_left]
  rw [ev, s, o, e]
  exact ⟨congrArg (· + _) h.shared, congrArg (· + _) h.host, congrArg (· + _) h.ends⟩

/-- Marking events as the host's changes none of their kinds. -/
theorem markTally (h : Tally m n es) : Tally m (n.markHost m.trace.size) es := by
  obtain ⟨new, tr, s, o, e⟩ := h.events
  refine ⟨h.shared, h.host, h.ends, h.record, _, Machine.markHost_append tr, ?_, ?_, ?_⟩
  · rw [List.countP_map]
    exact s
  · rw [List.countP_map]
    exact o
  · rw [List.countP_map]
    exact e

theorem produceTally {env : Env} {s : StrandId} (hr : a.record = true) (ok : produceStep env a s = some n) :
    ∃ b, n = commit b [.host] ∧ Tally a b [.host] := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    exact ⟨_, rfl, (markTally (Tally.writes (emitTally (es := [.host]) (by exact hr) s rfl rfl rfl) hpairs)).setStrand _⟩

theorem terminateTally {env : Env} (hr : a.record = true) (ok : terminateStep env a = some n) :
    ∃ b, n = commit b [.host, .ending] ∧ Tally a b [.host, .ending] := by
  unfold terminateStep at ok
  split at ok <;> try contradiction
  rename_i status _
  split at ok <;> try contradiction
  cases ok
  refine ⟨_, rfl, rfl, rfl, rfl, rfl,
    [{ strand := [], kind := .hostTermination status, origin := [], byHost := true }], ?_, rfl, rfl, rfl⟩
  simp [hr]

end StepCounts

open StepCounts FrameStep in
/-- A step advances the machine's counts of shared effects, of host effects
and of ends by the events of each kind it makes. -/
theorem stepCountsFromEvents : StepCountsFromEvents := by
  intro C P _ c env m m' s reach step
  have hr := (inv_reaches reach (inv_start c)).record
  cases s with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, eff, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · cases step
      exact (strandTally hr raw).committed
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨b, rfl, t⟩ := produceTally hr step
      exact t.committed
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨b, rfl, t⟩ := terminateTally hr step
      exact t.committed
    · cases step

end Kernel
