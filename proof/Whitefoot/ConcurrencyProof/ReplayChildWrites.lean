import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.MemberObjectPlaces
import Whitefoot.ConcurrencyProof.MemberBirths

/-! # The child's writes of older objects' roots (#1170)

`MemberReplayStorage` compares, at a child's return, the frozen value and
the word of an object older than the replay only where no ordinary write of
the child's execution after its launch reaches them (`storageOf` in
`ReplayStorage.lean`). This file proves that no such write exists
(`olderWrites`): every write of the child's run to a frozen value or a word
names an object born in the child's subtree, or is the machine's release of
the root of an object whose life the child ended (`Machine.objectReleaseAt`).

The proof walks the child's run alone from its actual copies, one step of
the child at a time (`keepStep`), and carries two facts (`Keeps`):

* each event after the launch is no write of an older object's frozen value
  or word (`Fresh`), or is such a release (`Cleanup`);
* the steps the child owes are ordinary (`OrdinaryPending`), but a release
  of a frozen value or a word at their head, whose object's end of life is
  the child's last event (`Queue`).

A row writes a frozen value never and a word only by a claim, which
`SoloRow` keeps to the child's private words (`rowAdmits`). A creation
names an object of the child's origin. A lifecycle write is admitted as a
row's is. A release a control queues is admitted as a consumption, so its
root is ordinary. A non-receiving end of life queues the release of its
object's root at the head, right after its own event (`lifeFacts`), and a
release queues only non-receiving ends of life (`releaseFacts`). The child
never closes, so no end of life it owes receives. A child just launched
owes nothing (`Birth.bornIdle`). The run from varied copies has the trace
and the objects of its actual pair (`ReplaySides.paired`).

The step function's events come from any strand, so these facts are no
`StepWalk` instance: its emission obligation admits any event.
-/

namespace Kernel
namespace ChildWrites

open ReplaySides

variable {C P Q : Type} {z : StrandId}

/-! ## Kinds of events -/

/-- An event kind that is no write of the frozen value or the word of an
object born outside the subtree of `z`. -/
def Fresh (z : StrandId) (k : EvKind) : Prop :=
  ∀ a, k = .access a → a.writes = true → ∀ o, (a.place.root = .frozen o ∨ a.place.root = .word o) →
    z <+: o.1

/-- An event kind that is no access. -/
def Silent (k : EvKind) : Prop := ∀ a, k ≠ .access a

theorem silent_fresh {k : EvKind} (h : Silent k) : Fresh z k := fun a eq => absurd eq (h a)

theorem fresh_all {ks : List EvKind} (h : ∀ k ∈ ks, Silent k) : ∀ k ∈ ks, Fresh z k :=
  fun k hk => silent_fresh (h k hk)

/-- A write that its root admits, of a frozen value or a word, is a claim of
the word. -/
theorem admitted_old {a : Access} {hs : List ObjId} (adm : a.admitted hs = true)
    (w : a.writes = true) {o : ObjId} (root : a.place.root = .frozen o ∨ a.place.root = .word o) :
    a.claim = true ∧ a.place.root = .word o := by
  have notRead : a.kind ≠ .read := by
    intro h
    simp [Access.writes, h] at w
  rcases root with r | r
  · simp [Access.admitted, r, notRead] at adm
  · refine ⟨?_, r⟩
    simp only [Access.admitted, r] at adm
    cases hc : a.claim
    · simp [hc, notRead] at adm
    · rfl

theorem fresh_admitted {a : Access} {hs : List ObjId} (adm : a.admitted hs = true)
    (claims : a.claim = true → ∀ o, a.place.root = .word o → z <+: o.1) : Fresh z (.access a) := by
  intro a' eq w o root
  injection eq with eq
  subst eq
  obtain ⟨hc, r⟩ := admitted_old adm w root
  exact claims hc o r

theorem fresh_ordinary {a : Access} (h : OrdinaryRoot a.place.root) : Fresh z (.access a) := by
  intro a' eq _ o root
  injection eq with eq
  subst eq
  rcases root with r | r <;> rw [r] at h <;> exact False.elim h

/-- A consumption its root admits is of an ordinary root. -/
theorem consume_ordinary {p : Place} {hs : List ObjId}
    (h : ({ kind := .consume, place := p } : Access).admitted hs = true) : OrdinaryRoot p.root := by
  cases hr : p.root with
  | frozen o => simp [Access.admitted, hr] at h
  | word o => simp [Access.admitted, hr] at h
  | _ => trivial

theorem writeHolding_sub {r : StrandReach} {o : ObjId} (h : o ∈ r.writeHolding) : o ∈ r.holding := by
  unfold StrandReach.writeHolding at h
  split at h
  · cases h
  · exact h

theorem defined_admitted {a : Access} {s : Store} {hs : List ObjId} (h : a.defined s hs = true) :
    a.admitted hs = true := by
  simp only [Access.defined, Bool.and_eq_true] at h
  exact h.2

theorem fresh_ofWrite {a : Access} {p : Place} {v : Held} (fa : Fresh z (.access a)) :
    ∀ k ∈ EvKind.ofWrite a p v, Fresh z k := by
  intro k hk
  unfold EvKind.ofWrite at hk
  obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
  unfold RowEvent.ofWrite at hre
  split at hre
  · rcases List.mem_cons.mp hre with rfl | hre
    · exact fa
    · obtain rfl := List.mem_singleton.mp hre
      intro a' h
      cases h
  · obtain rfl := List.mem_singleton.mp hre
    exact fa

theorem silent_bind (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, Silent k := by
  intro k hk
  unfold bindEvents at hk
  obtain ⟨⟨name, v⟩, _, h⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at h
  | some ts =>
    simp [ht] at h
    subst h
    intro a h
    cases h

theorem silent_end (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, Silent k := by
  intro k hk
  obtain ⟨roots, rfl⟩ := activationEnd_scope hk
  intro a h
  cases h

/-! ## The events of a row -/

theorem accesses_append (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp [RowEvent.accesses, List.filterMap_append]

theorem accesses_single (a : Access) (v : Option Held) : RowEvent.accesses [.access a v] = [a] := by
  simp [RowEvent.accesses]

theorem accesses_ofWrite (a : Access) (p : Place) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> simp [RowEvent.accesses]

theorem grow {acc ys : List RowEvent} {a : Access} {hs : List ObjId}
    (old : ∀ b ∈ RowEvent.accesses acc, ∃ hs, b.admitted hs = true) (adm : a.admitted hs = true)
    (single : RowEvent.accesses ys = [a]) :
    ∀ b ∈ RowEvent.accesses (acc ++ ys), ∃ hs, b.admitted hs = true := by
  intro b hb
  rw [accesses_append, single] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact old b hb
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨hs, adm⟩

/-- Every access a row records is one its root admits. -/
theorem rowAdmitsFrom (r : StrandReach) (row : Row P) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s acc = .ok s' evs ctl)
    (old : ∀ b ∈ RowEvent.accesses acc, ∃ hs, b.admitted hs = true) :
    ∀ b ∈ RowEvent.accesses evs, ∃ hs, b.admitted hs = true := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih _ h (grow old (defined_admitted hd) (accesses_single _ _))
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ _
      exact ih _ h (grow old (defined_admitted hd) (accesses_single _ _))
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih h (grow old (defined_admitted hd) (accesses_ofWrite _ _ _))
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      split at h
      · exact ih _ h (grow old (defined_admitted hd) (accesses_single _ _))
      · split at h
        · exact ih _ h (grow old (defined_admitted hd) (accesses_single _ _))
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact old

theorem rowAdmits {r : StrandReach} {row : Row P} {s s' : Store} {evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s [] = .ok s' evs ctl) {a : Access}
    (mem : a ∈ RowEvent.accesses evs) : ∃ hs, a.admitted hs = true :=
  rowAdmitsFrom r row h (fun _ hb => by simp [RowEvent.accesses] at hb) a mem

/-! ## The events of the lifecycle steps -/

section Lifecycle

variable {m n u : Machine P} {s : StrandId} {hs : List ObjId} {p : Place} {v : Held} {x : ObjId}
  {ps : List Pending}

theorem freshWrite (h : Adds (Fresh z) m n) (ok : lifecycleWrite n s hs p v = .ok u) :
    Adds (Fresh z) m u := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i _ hd _
  cases ok
  exact (h.store _).emit (fresh_ofWrite (fresh_admitted (defined_admitted hd) (fun c => by cases c)))

theorem freshWrites {pairs : List (Place × Held)} (h : Adds (Fresh z) m n)
    (ok : writePairs n s hs pairs = .ok u) : Adds (Fresh z) m u := by
  induction pairs generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨q, w⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i y hy
      exact ih (freshWrite h hy) ok
    · cases ok

/-- A creation writes the root of the object it creates, of the creating
origin. -/
theorem freshCreate {k : ObjKind} {walk : Owned → List ObjId} {val : Owned}
    (h : Adds (Fresh z) m n) (ok : create n s hs x k walk val p = .ok u) (pre : z <+: x.1) :
    Adds (Fresh z) m u := by
  unfold create at ok
  refine freshWrite (Adds.emit (Adds.same h ?_) ?_) ok
  · rfl
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · intro a h
      cases h
    · intro a eq _ o root
      injection eq with eq
      subst eq
      cases k <;> rcases root with r | r <;> simp [ObjKind.root] at r <;> (subst r; exact pre)

theorem freshShare (h : Adds (Fresh z) m n) (ok : share n s hs x p = .ok u) :
    Adds (Fresh z) m u := by
  unfold share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  refine freshWrite (Adds.emit (h.obj _ _) ?_) ok
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro a h
  cases h

theorem launchFresh {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat} (h : Adds (Fresh z) m n) :
    Adds (Fresh z) m (startMembers n y o site cells r i entries).1 := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine Adds.emit (Adds.same h ?_) ?_
    · rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · intro a h
        cases h
      · exact silent_fresh (silent_bind _ _ k hk)

theorem freshLast (h : Adds (Fresh z) m n) (s : StrandId) (act : ActId) :
    Adds (Fresh z) m (n.lastReturn s act) := by
  rcases Machine.lastReturn_cases n s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit (fresh_all (silent_end _ _))).dropOne _

theorem silentEnd {dest : Option Place} (h : Adds Silent m n)
    (ok : endHandle n s x dest = .ok (u, ps)) : Adds Silent m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok
       refine Adds.emit (h.obj _ _) ?_
       intro e he
       obtain rfl := List.mem_singleton.mp he
       intro a h
       cases h)

theorem silentEnds {xs : List ObjId} (h : Adds Silent m n)
    (ok : endHandles n s xs = .ok (u, ps)) : Adds Silent m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    exact ih (silentEnd h first) rest

/-- The steps a strand owes and the steps it adds: an ordinary release, an
end of life that receives nothing, or a drop. -/
def OrdinaryPending : Pending → Prop
  | .release p _ => OrdinaryRoot p.root
  | .endOfLife _ r => r = none
  | .drop _ => True

theorem endOrdinary (ok : endHandle n s x none = .ok (u, ps)) : ∀ q ∈ ps, OrdinaryPending q := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro q hq; cases hq; done)
    | (cases ok
       intro q hq
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
       subst hq
       simp [OrdinaryPending])

theorem endsOrdinary {xs : List ObjId} (ok : endHandles n s xs = .ok (u, ps)) :
    ∀ q ∈ ps, OrdinaryPending q := by
  induction xs generalizing n ps with
  | nil => cases ok; intro q hq; cases hq
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact endOrdinary first q h
    · exact ih rest q h

theorem emit_trace (m : Machine P) (s : StrandId) (ks : List EvKind) (hr : m.record = true) :
    (m.emit s ks).trace.toList =
      m.trace.toList ++ ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event) := by
  simp [Machine.emit, hr]

/-- A release consumes its place first; it then queues only ends of life
that receive nothing, and its other events are no accesses. -/
theorem releaseFacts {walk : Owned → List ObjId} (ok : release walk m s p = .ok (n, ps))
    (hr : m.record = true) :
    (∃ es, n.trace.toList = m.trace.toList ++
        ({ strand := s, kind := .access { kind := .consume, place := p }, origin := m.originOf s } :
          Event) :: es ∧ ∀ e ∈ es, Silent e.kind) ∧
      ∀ q ∈ ps, OrdinaryPending q := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  have first := emit_trace ({ m with store } : Machine P) s [.access { kind := .consume, place := p }] hr
  suffices rest : Adds Silent
      (({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]) n ∧
      ∀ q ∈ ps, OrdinaryPending q by
    obtain ⟨⟨es, tr, each⟩, pend⟩ := rest
    refine ⟨⟨es, ?_, each⟩, pend⟩
    rw [tr, first]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact ⟨Adds.refl _, fun q hq => by cases hq⟩)
    | exact ⟨silentEnds (Adds.refl _) ok, endsOrdinary ok⟩
    | (refine ⟨silentEnds (Adds.emit (Adds.refl _) ?_) ok, endsOrdinary ok⟩
       intro k hk
       obtain rfl := List.mem_singleton.mp hk
       intro a h
       cases h)

/-- An end of life that receives nothing makes its one event and queues the
release of its object's root. -/
theorem lifeFacts {o : ObjId} (ok : endOfLife m s o none = .ok (n, ps)) (hr : m.record = true) :
    n.trace.toList = m.trace.toList ++
        [({ strand := s, kind := .endOfLife o false, origin := m.originOf s } : Event)] ∧
      n.strands = m.strands ∧ ∃ kind walk, ps = [.release ⟨ObjKind.root kind o, []⟩ walk] := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have tr := emit_trace (m.setObj o { ob with live := false }) s
    [.endOfLife o (none : Option Place).isSome] hr
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact ⟨tr, Machine.emit_strands _ _ _, _, _, rfl⟩)

end Lifecycle

/-! ## A control's events and the steps it queues -/

/-- Every step a strand owes is ordinary. -/
def Settled (t : Strand P) : Prop := ∀ q ∈ t.pending, OrdinaryPending q

theorem settled_nil {t : Strand P} (h : t.pending = []) : Settled t := by
  intro q hq
  rw [h] at hq
  cases hq

theorem set_found {m : Machine P} {st t : Strand P} {s : StrandId} (id : st.id = s)
    (h : (m.setStrand st).strand? s = some t) : t = st := by
  subst id
  have hid := StepWalk.found_id h
  have mem : t ∈ (m.setStrand st).strands := List.mem_of_find?_eq_some h
  obtain ⟨x, _, e⟩ := List.mem_map.mp mem
  split at e
  · exact e.symm
  · rename_i ne
    subst e
    exact absurd (by simpa using hid) ne

theorem settled_set {m : Machine P} {st t : Strand P} (found : (m.setStrand st).strand? st.id = some t)
    (h : Settled st) : Settled t := by
  rw [set_found rfl found]
  exact h

theorem settled_pair {t : Strand P} {act : ActId} {w : Owned → List ObjId}
    (h : t.pending = [.release (discardedResultPlace act) w, .drop act]) : Settled t := by
  intro q hq
  rw [h] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> trivial

theorem strand?_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (y : StrandId) :
    (m.emit s ks).strand? y = m.strand? y := by
  unfold Machine.strand?
  rw [Machine.emit_strands]

section Control

variable {env' : Env} {m u : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- A return's events and the steps it queues. -/
theorem returnFresh {results : List Owned} (empty : st.pending = [])
    (idle : ∀ t, m.strand? st.id = some t → Settled t)
    (step : applyControl env' m st f fs (.ret results) accs eff = .next u e) :
    Adds (Fresh z) m u ∧ ∀ t, u.strand? st.id = some t → Settled t := by
  have h := Adds.refl (R := Fresh z) m
  have kept : Settled st := settled_nil empty
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · cases step
    refine ⟨(h.finish _).emit ?_, fun t found => idle t ?_⟩
    · intro k hk
      obtain rfl := List.mem_singleton.mp hk
      intro a h
      cases h
    · rw [strand?_emit] at found
      exact found
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step; exact ⟨h.set _, fun t found => settled_set found kept⟩)
      | (cases step; exact ⟨(freshLast h _ _).set _, fun t found => settled_set found kept⟩)
      | (cases step
         exact ⟨(freshWrite h ‹_›).set _, fun t found => settled_set found (settled_pair rfl)⟩)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step
         exact ⟨(freshWrites ((h.emit (fresh_all (silent_end _ _))).dropOne _) ‹_›).set _,
           fun t found => settled_set found kept⟩)

/-- A control that does not wait and ends no atomic statement makes no write
of an older object's frozen value or word, and leaves its strand owing
ordinary steps only. -/
theorem controlFresh {ctl : Control P} (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next) (origin : z <+: f.origin) (empty : st.pending = [])
    (idle : ∀ t, m.strand? st.id = some t → Settled t)
    (step : applyControl env' m st f fs ctl accs eff = .next u e) :
    Adds (Fresh z) m u ∧ ∀ t, u.strand? st.id = some t → Settled t := by
  have h := Adds.refl (R := Fresh z) m
  have kept : Settled st := settled_nil empty
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact ⟨h.set _, fun t found => settled_set found kept⟩
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact ⟨(((h.store _).emit (fresh_all (silent_bind _ _))).counts _ _).set _,
      fun t found => settled_set found kept⟩
  | ret results => exact returnFresh empty idle step
  | tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · cases step
    · split at step
      · cases step
      · rename_i allowed
        cases step
        refine ⟨(((h.store _).emit (fresh_all (silent_bind _ _))).counts _ _).set _,
          fun t found => settled_set found ?_⟩
        intro q hq
        simp only [empty, List.nil_append, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · obtain ⟨⟨p, w⟩, hp, he⟩ := List.mem_map.mp hq
          subst he
          simp only [Bool.not_eq_true, Bool.not_eq_false'] at allowed
          exact consume_ordinary (List.all_eq_true.mp allowed _ hp)
        · trivial
  | start => simp [Control.waits] at calm
  | join => simp [Control.waits] at calm
  | joinOne => simp [Control.waits] at calm
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact ⟨(launchFresh (h.counts _ _)).set _, fun t found => settled_set found kept⟩
    · cases step
      refine ⟨Adds.set (Adds.emit ?_ ?_) _, fun t found => settled_set found kept⟩
      · refine Adds.same h ?_
        exact (inOrderTrace _ _ _ _ _).trans rfl
      · intro k hk
        obtain ⟨⟨g, entry, args⟩, _, hk'⟩ := List.mem_flatMap.mp hk
        exact silent_fresh (silent_bind _ _ k hk')
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w created
    cases step
    exact ⟨((freshCreate h created origin).counts _ _).set _, fun t found => settled_set found kept⟩
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w shared
    cases step
    exact ⟨(freshShare h shared).set _, fun t found => settled_set found kept⟩
  | close => simp [Control.waits] at calm
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step
    · rename_i allowed
      cases step
      refine ⟨?_, fun t found => settled_set found ?_⟩
      · apply Adds.set
        split
        · exact h
        · refine h.emit ?_
          intro k hk
          obtain rfl := List.mem_singleton.mp hk
          intro a h
          cases h
      · intro q hq
        simp only [empty, List.nil_append] at hq
        obtain ⟨⟨p, w⟩, hp, he⟩ := List.mem_map.mp hq
        subst he
        exact consume_ordinary (List.all_eq_true.mp allowed _ hp)
    · cases step
  | atomicBegin => simp [Control.waits] at calm
  | atomicEnd next => exact (notEnd next rfl).elim
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         refine ⟨Adds.set (Adds.emit (Adds.counts h _ _) ?_) _, fun t found => settled_set found kept⟩
         intro k hk
         obtain rfl := List.mem_singleton.mp hk
         intro a h
         cases h)
      | (cases step
         refine ⟨Adds.set (freshWrite (freshWrites (Adds.emit (Adds.counts h _ _) ?_) ‹_›) ‹_›) _,
           fun t found => settled_set found kept⟩
         intro k hk
         obtain rfl := List.mem_singleton.mp hk
         intro a h
         cases h)
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i w written
    cases step
    exact ⟨((freshWrite h written).counts _ _).set _, fun t found => settled_set found kept⟩
  | endExecution => simp [Control.waits] at calm

end Control

/-! ## What the child's run keeps -/

/-- The last event strand `z` made is the end of life of `o`, made from the
origin `z` runs in now. -/
def LastEnd (x : Machine P) (z : StrandId) (o : ObjId) : Prop :=
  x.trace.toList.reverse.find? (·.strand == z) =
    some { strand := z, kind := .endOfLife o false, origin := x.originOf z }

/-- The steps strand record `t` of `z` owes at `x`: ordinary, but a release
of a frozen value or a word at their head, right after its object's end of
life. -/
structure Queue (x : Machine P) (z : StrandId) (t : Strand P) : Prop where
  tail : ∀ q ∈ t.pending.tail, OrdinaryPending q
  head : ∀ q ∈ t.pending.head?, OrdinaryPending q ∨
    ∃ p w o, q = .release p w ∧ (p.root = .frozen o ∨ p.root = .word o) ∧ LastEnd x z o

theorem Queue.ofSettled {x : Machine P} {t : Strand P} (h : Settled t) : Queue x z t := by
  unfold Settled at h
  cases hp : t.pending with
  | nil => exact ⟨by simp [hp], by simp [hp]⟩
  | cons q rest =>
    rw [hp] at h
    refine ⟨fun q' hq => ?_, fun q' hq => .inl (h q' ?_)⟩
    · rw [hp] at hq
      exact h q' (List.mem_cons_of_mem _ hq)
    · rw [hp] at hq
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      exact List.mem_cons_self

/-- The event at index `i` of `x`'s trace is the machine's release of the
root of an object whose life `z`'s last event before it ended. -/
def Cleanup (z : StrandId) (x : Machine P) (i : Nat) (e : Event) : Prop :=
  ∃ (p : Place) (o : ObjId) (org : StrandId),
    e = { strand := z, kind := .access { kind := .consume, place := p }, origin := org } ∧
    (p.root = .frozen o ∨ p.root = .word o) ∧ OtherStep.Clean x p ∧
    (x.trace.toList.take i).reverse.find? (·.strand == z) =
      some { strand := z, kind := .endOfLife o false, origin := org }

theorem cleanKept {m n : Machine P} (h : OtherStep.Life m n) {p : Place} (hp : OtherStep.Clean m p) :
    OtherStep.Clean n p := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := hp
  have g := h i
  rw [ha] at g
  cases hb : n.obj? i with
  | none => rw [hb] at g; contradiction
  | some b =>
    rw [hb] at g
    exact ⟨i, b, hb, g.2.2.1 da, g.2.1 za, by rw [g.1]⟩

theorem cleanupOf {x : Machine P} {p : Place} {o : ObjId} (clean : OtherStep.Clean x p)
    (root : p.root = .frozen o ∨ p.root = .word o) : x.cleanupObject? p = some o := by
  obtain ⟨o', ob, hob, dead, zero, rfl⟩ := clean
  have same : o' = o := by
    cases hk : ob.kind <;> rcases root with r | r <;> simp [ObjKind.root, hk] at r <;> exact r
  subst same
  cases hk : ob.kind <;> simp [Machine.cleanupObject?, ObjKind.root, hob, dead, zero, hk]

theorem cleanup_at {x : Machine P} {i : Nat} {e : Event} (h : Cleanup z x i e)
    (seen : x.trace[i]? = some e) : x.objectReleaseAt i = true := by
  obtain ⟨p, o, org, rfl, root, clean, last⟩ := h
  unfold Machine.objectReleaseAt
  rw [seen]
  simp only [cleanupOf clean root, Option.any_some, last, beq_self_eq_true]

theorem old_at {x y : Machine P} {es : List Event} (tr : y.trace.toList = x.trace.toList ++ es)
    {i : Nat} {e : Event} (lt : i < x.trace.size) (seen : y.trace[i]? = some e) :
    x.trace[i]? = some e := by
  have below : i < x.trace.toList.length := by simpa using lt
  rw [← Array.getElem?_toList, tr, List.getElem?_append_left below, Array.getElem?_toList] at seen
  exact seen

theorem cleanup_keep {x y : Machine P} {es : List Event} (tr : y.trace.toList = x.trace.toList ++ es)
    (life : OtherStep.Life x y) {i : Nat} {e : Event} (le : i ≤ x.trace.size)
    (h : Cleanup z x i e) : Cleanup z y i e := by
  obtain ⟨p, o, org, he, root, clean, last⟩ := h
  refine ⟨p, o, org, he, root, cleanKept life clean, ?_⟩
  have within : i ≤ x.trace.toList.length := by simpa using le
  rw [tr, List.take_append_of_le_length within]
  exact last

/-- An index `i` of `n`'s trace, which appends `d` and then `es` to `m`'s:
an index of `m`'s trace, the index of `d`, or an event of `es`. -/
theorem traceAt₁ {m n : Machine P} {d : Event} {es : List Event}
    (tr : n.trace.toList = m.trace.toList ++ d :: es) {i : Nat} {e : Event}
    (found : n.trace[i]? = some e) :
    (i < m.trace.size ∧ m.trace[i]? = some e) ∨ (i = m.trace.size ∧ e = d) ∨ e ∈ es := by
  rw [← Array.getElem?_toList, tr] at found
  have len : m.trace.toList.length = m.trace.size := by simp
  by_cases lt : i < m.trace.size
  · have below : i < m.trace.toList.length := by omega
    rw [List.getElem?_append_left below, Array.getElem?_toList] at found
    exact .inl ⟨lt, found⟩
  · have above : m.trace.toList.length ≤ i := by omega
    rw [List.getElem?_append_right above, len] at found
    by_cases eq : i = m.trace.size
    · subst eq
      rw [Nat.sub_self, List.getElem?_cons_zero] at found
      exact .inr (.inl ⟨rfl, (Option.some.inj found).symm⟩)
    · have shift : i - m.trace.size = (i - m.trace.size - 1) + 1 := by omega
      rw [shift, List.getElem?_cons_succ] at found
      exact .inr (.inr (List.mem_of_getElem? found))

/-- What the child's run keeps at each of its machines. -/
structure Keeps (z : StrandId) (base : Nat) (x : Machine P) : Prop where
  events : ∀ i e, base ≤ i → x.trace[i]? = some e → Fresh z e.kind ∨ Cleanup z x i e
  queue : ∀ t, x.strand? z = some t → Queue x z t

theorem extendEvents {x y : Machine P} {es : List Event} {base : Nat}
    (old : ∀ i e, base ≤ i → x.trace[i]? = some e → Fresh z e.kind ∨ Cleanup z x i e)
    (tr : y.trace.toList = x.trace.toList ++ es) (life : OtherStep.Life x y)
    (new : ∀ i e, x.trace.size ≤ i → y.trace[i]? = some e → Fresh z e.kind ∨ Cleanup z y i e) :
    ∀ i e, base ≤ i → y.trace[i]? = some e → Fresh z e.kind ∨ Cleanup z y i e := by
  intro i e le seen
  by_cases lt : i < x.trace.size
  · rcases old i e le (old_at tr lt seen) with fresh | clean
    · exact .inl fresh
    · exact .inr (cleanup_keep tr life (Nat.le_of_lt lt) clean)
  · exact new i e (by omega) seen

theorem freshEvents {x y : Machine P} {es : List Event} (tr : y.trace.toList = x.trace.toList ++ es)
    (each : ∀ e ∈ es, Fresh z e.kind) :
    ∀ i e, x.trace.size ≤ i → y.trace[i]? = some e → Fresh z e.kind ∨ Cleanup z y i e := by
  intro i e le seen
  rcases traceAt tr seen with ⟨lt, _⟩ | ⟨_, mem⟩
  · omega
  · exact .inl (each e mem)

theorem commit_strand? (m : Machine P) (e : List Effect) (s : StrandId) :
    (commit m e).strand? s = m.strand? s := rfl

theorem commit_originOf (m : Machine P) (e : List Effect) (s : StrandId) :
    (commit m e).originOf s = m.originOf s := rfl

theorem strand?_of {m n : Machine P} (h : m.strands = n.strands) (s : StrandId) :
    m.strand? s = n.strand? s := by
  unfold Machine.strand?
  rw [h]

theorem originOf_setStrand {m : Machine P} {st : Strand P} (hw : ∃ y, m.strand? st.id = some y) :
    (m.setStrand st).originOf st.id = st.origin := by
  obtain ⟨y, hy⟩ := hw
  simp only [Machine.originOf, FrameStep.strand?_setStrand_self m (st := st) rfl hy]

theorem found_origin {m : Machine P} {s : StrandId} {t : Strand P} (h : m.strand? s = some t) :
    m.originOf s = t.origin := by
  simp only [Machine.originOf, h]

variable [Code C P] {c : C}

/-- One step of the child alone keeps `Keeps`. -/
theorem keepStep {env env' : Env} {x x' : Machine P} {base : Nat} (rows : SoloRow c env x z)
    (inv : OtherStep.Inv x) (frame : FrameStep.Inv x)
    (mode : ∀ t, x.strand? z = some t → t.mode = .run) (origin : z <+: x.originOf z)
    (keeps : Keeps z base x) (move : stepBy c env' x z = some x') : Keeps z base x' := by
  have life : OtherStep.Life x x' := (inv.step (src := .strand z) move).life
  have recording : x.record = true := frame.record
  obtain ⟨u, eff, raw⟩ := stepBy_next move
  have eq : x' = commit u eff := by
    simp only [stepBy, raw] at move
    split at move
    · exact (Option.some.inj move).symm
    · contradiction
  subst eq
  obtain ⟨live, ⟨t, found, active⟩, room⟩ := stepStrand_next_shape raw
  have tid : t.id = z := StepWalk.found_id found
  subst tid
  have queue := keeps.queue t found
  have inside : t ∈ x.strands := List.mem_of_find?_eq_some found
  cases hp : t.pending with
  | cons q rest =>
    rw [stepStrand_pending live found active room hp] at raw
    have tail : ∀ q' ∈ rest, OrdinaryPending q' := by
      have h := queue.tail
      rw [hp] at h
      exact h
    have head := queue.head q (by simp [hp])
    cases q with
    | release p w =>
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i w' pend run
      injection raw with hu _
      obtain ⟨⟨es, tr, each⟩, ordinary⟩ := releaseFacts run recording
      have tr' : (commit u eff).trace.toList = x.trace.toList ++
          ({ strand := t.id, kind := .access { kind := .consume, place := p },
             origin := x.originOf t.id } : Event) :: es := by
        rw [← hu]
        exact tr
      refine ⟨extendEvents keeps.events tr' life ?_, ?_⟩
      · intro i e le seen
        rcases traceAt₁ tr' seen with ⟨lt, _⟩ | ⟨rfl, rfl⟩ | inEs
        · omega
        · by_cases ord : OrdinaryRoot p.root
          · exact .inl (fresh_ordinary (a := { kind := .consume, place := p }) ord)
          · rcases head with hq | ⟨p', w'', o, same, root, last⟩
            · exact (ord hq).elim
            · injection same with ep _
              subst ep
              refine .inr ⟨p, o, x.originOf t.id, rfl, root, ?_, ?_⟩
              · have owed := inv.owes t inside (.release p w) (by rw [hp]; exact List.mem_cons_self)
                rcases owed with clean | ⟨_, adm⟩
                · exact cleanKept life clean
                · exact (ord (consume_ordinary adm)).elim
              · rw [tr', ← Array.length_toList, List.take_left]
                exact last
        · exact .inl (silent_fresh (each _ inEs))
      · intro t' found'
        rw [commit_strand?, ← hu] at found'
        rw [set_found rfl found']
        refine Queue.ofSettled fun q hq => ?_
        rcases List.mem_append.mp hq with h | h
        · exact ordinary q h
        · exact tail q h
    | endOfLife o r =>
      have none' : r = none := by
        rcases head with h | ⟨_, _, _, same, _⟩
        · exact h
        · cases same
      subst none'
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i w' pend run
      injection raw with hu _
      obtain ⟨tr, strands, kind, walk, rfl⟩ := lifeFacts run recording
      have tr' : (commit u eff).trace.toList = x.trace.toList ++
          [({ strand := t.id, kind := .endOfLife o false, origin := x.originOf t.id } : Event)] := by
        rw [← hu]
        exact tr
      have org : (commit u eff).originOf t.id = x.originOf t.id := by
        rw [commit_originOf, ← hu, originOf_setStrand]
        · exact (found_origin found).symm
        · exact ⟨t, by rw [strand?_of strands]; exact found⟩
      have last : LastEnd (commit u eff) t.id o := by
        unfold LastEnd
        rw [tr', org]
        simp
      refine ⟨extendEvents keeps.events tr' life (freshEvents tr' ?_), ?_⟩
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        intro a h
        cases h
      · intro t' found'
        rw [commit_strand?, ← hu] at found'
        rw [set_found rfl found']
        refine ⟨fun q hq => tail q (by simpa using hq), fun q hq => ?_⟩
        simp at hq
        subst hq
        cases kind with
        | shared => exact .inl trivial
        | frozen => exact .inr ⟨_, walk, o, rfl, .inl rfl, last⟩
        | word => exact .inr ⟨_, walk, o, rfl, .inr rfl, last⟩
    | drop act =>
      simp only [pendingStep] at raw
      split at raw
      · contradiction
      · injection raw with hu _
        have adds : Adds (Fresh t.id) x u := by
          rw [← hu]
          exact (((Adds.refl x).emit (fresh_all (silent_end _ _))).dropOne _).set _
        obtain ⟨es, tr, each⟩ := adds
        have tr' : (commit u eff).trace.toList = x.trace.toList ++ es := tr
        refine ⟨extendEvents keeps.events tr' life (freshEvents tr' each), ?_⟩
        intro t' found'
        rw [commit_strand?, ← hu] at found'
        rw [set_found rfl found']
        exact Queue.ofSettled tail
  | nil =>
    have run := mode t found
    rw [stepStrand_row live found active room hp run] at raw
    cases frames : t.frames with
    | nil => simp [rowStep, frames] at raw
    | cons f fs =>
      cases row : execRow t.reach (Code.rowAt c f.point f.act) x.store [] with
      | stuck why =>
        have stuck : rowStep c env' x { t with steps := t.steps + 1 } = .stop (.stuck why) := by
          simp only [rowStep, frames, Strand.reach] at row ⊢
          rw [row]
        rw [stuck] at raw
        cases raw
      | ok store evs ctl =>
        have eqn : rowStep c env' x { t with steps := t.steps + 1 } =
            applyControl env' (x.afterRow t.id store evs) { t with steps := t.steps + 1 } f fs ctl
              (RowEvent.accesses evs)
              (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
          simp only [rowStep, frames, Strand.reach] at row ⊢
          rw [row] <;> rfl
        rw [eqn] at raw
        obtain ⟨calm, _, words, notEnd⟩ := rows t f fs store evs ctl found run hp frames row
        have first : Adds (Fresh t.id) x (x.afterRow t.id store evs) := by
          unfold Machine.afterRow
          refine Adds.claims (Adds.emit (Adds.store (Adds.refl x) store) ?_) _
          intro k hk
          obtain ⟨re, hre, rfl⟩ := List.mem_map.mp hk
          cases re with
          | access a w =>
            have mem : a ∈ RowEvent.accesses evs := List.mem_filterMap.mpr ⟨_, hre, rfl⟩
            obtain ⟨hs, adm⟩ := rowAdmits row mem
            refine fresh_admitted adm fun claim o root => ?_
            have sh : a.shared = true := by simp [Access.shared, root, claim]
            obtain ⟨o', root', pre⟩ := privateWord_prefix (words a mem sh)
            rw [root] at root'
            cases root'
            exact pre
          | refBind r ts base =>
            intro a h
            cases h
        have fOrigin : t.id <+: f.origin := by
          have h := origin
          simp only [Machine.originOf, found, Strand.origin, frames] at h
          exact h
        have idle : ∀ t', (x.afterRow t.id store evs).strand? t.id = some t' → Settled t' := by
          intro t' found'
          rw [strand?_of (Machine.afterRow_strands _ _ _ _), found] at found'
          cases found'
          exact settled_nil hp
        obtain ⟨control, settled⟩ := controlFresh (st := { t with steps := t.steps + 1 }) calm notEnd fOrigin hp idle raw
        obtain ⟨es, tr, each⟩ := first.trans control
        have tr' : (commit u eff).trace.toList = x.trace.toList ++ es := tr
        refine ⟨extendEvents keeps.events tr' life (freshEvents tr' each), ?_⟩
        intro t' found'
        rw [commit_strand?] at found'
        exact Queue.ofSettled (settled t' found')

variable {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {b : MemberSite P} {key : MemberKey}

/-- The child's run alone from its actual copies keeps `Keeps` from its
launch on. -/
theorem runKeeps (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none) {x : Machine P}
    (path : StepsAlone c env.solo z (fun _ => True) b.start x) : Keeps z b.start.trace.size x := by
  have birth := startOf occ starts
  have rows : ∀ u, StepsAlone c env.solo z (fun _ => True) b.start u → SoloRow c env u z :=
    fun u hu => (soloFacts facts birth live hu).rows
  obtain ⟨toStart, idle⟩ : Reaches c env (Machine.start c) b.start ∧
      ∃ t : Strand P, b.start.strand? z = some t ∧ t.pending = [] := by
    obtain ⟨_, s, reached, step, _, absent, mem, taken⟩ := birth
    exact ⟨Lineage.append reached (.step _ _ _ (.strand s) step (.refl _)),
      Birth.bornIdle (src := .strand s) reached step mem absent taken⟩
  suffices keep : ∀ u w, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) b.start u →
      Keeps z b.start.trace.size u → Keeps z b.start.trace.size w by
    refine keep _ _ path (.refl _) ⟨?_, ?_⟩
    · intro i e le found
      exact absurd (Array.getElem?_eq_some_iff.mp found).1 (by omega)
    · intro t found
      obtain ⟨t', found', empty⟩ := idle
      rw [found'] at found
      cases found
      exact Queue.ofSettled (settled_nil empty)
  intro u w steps
  induction steps with
  | refl => exact fun _ known => known
  | step a d w' _ move _ ih =>
    intro past known
    refine ih (past.trans (.step _ _ _ trivial move (.refl _))) ?_
    have here := soloFacts facts birth live past
    exact keepStep here.rows here.inv here.frame (PlaceSource.soloRunning occ starts rows past)
      (ObjectPlaces.originAlong toStart past.reaches z) known move

theorem releaseAt_congr {u v : Machine P} (trace : v.trace = u.trace) (objects : v.objects = u.objects)
    (i : Nat) : v.objectReleaseAt i = u.objectReleaseAt i := by
  cases u
  cases v
  dsimp only at trace objects
  subst trace
  subst objects
  rfl

/-- No ordinary write of the child's execution from varied copies after its
launch reaches the frozen value or the word of an object born outside its
subtree. -/
theorem olderWrites {y : StrandId} {k : MemberKey} {st : Strand P} {ids : List StrandId}
    {n start after : Machine P} {varied : Store} {v q : Machine P} {current : Strand P}
    {rest : List (Frame P)}
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    ∀ i (e : Event) (a : Access) (o : ObjId), b.start.trace.size ≤ i →
      v.trace[i]? = some e → e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      (a.place.root = .frozen o ∨ a.place.root = .word o) → z <+: o.1 := by
  intro i e a o le seen kind ordinary writes root
  obtain ⟨key, _, _, starts⟩ := childBirth g
  obtain ⟨u₀, path, _, trace, _, objects, _⟩ :=
    paired g.facts g.ready.wait.launch starts g.input.legal g.input.isolated
  have seen₀ : u₀.trace[i]? = some e := by
    rw [trace]
    exact seen
  rcases (runKeeps g.facts g.ready.wait.launch starts g.ready.live path).events i e le seen₀ with
    fresh | clean
  · exact fresh a kind writes o root
  · have rel := cleanup_at clean seen₀
    rw [releaseAt_congr trace objects i, ordinary] at rel
    cases rel

end ChildWrites
end Kernel
