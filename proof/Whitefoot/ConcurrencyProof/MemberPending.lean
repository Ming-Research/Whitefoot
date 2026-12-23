import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.ConcurrencyProof.MemberHandles
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
import Whitefoot.ConcurrencyProof.MemberOtherSteps
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.ReplayCleanup
import Whitefoot.ConcurrencyProof.ReplayRelease
import Whitefoot.ConcurrencyProof.ReplayRows
import Whitefoot.ConcurrencyProof.SoloHeld
import Whitefoot.ConcurrencyProof.StorePut

/-! # A step a member owes (#1125)

The shared statement is `MemberPendingTransfers` in `ConcurrencyLemmas.lean`.
The actual queue starts with a release or an end of life, while the run alone
may owe the end of another object's life, or none.

A release is defined where its place holds a value and every handle the walk
visits is still counted. `MemberResources` gives the walk as a permutation of
the value's handles, and the count of an object's handles includes those the
store holds, so ending them one by one never meets a zero count.

Object cleanup of the actual queue moves the actual machine alone. A program
release or a drop heads both queues once the run alone has taken its leading
cleanup, and both executions take it. The run alone then takes the cleanup
that step may have queued, so the position compares the next program places
again. That cleanup ends: each step lowers the weight of the live objects and
of the queue. It changes only the root of an object whose life has ended,
which no compared place names, and it leaves every program release one, since
an object the member's statement holds still counts its holder.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace PendingStep

variable {P : Type}

/-! ## A release is defined -/

/-- Handles end one by one where each object counts as many as the list
names. -/
theorem endHandlesOk (s : StrandId) :
    ∀ (os : List ObjId) (m : Machine P), (∀ o, os.count o ≤ m.outstanding o) →
      ∃ n pend, endHandles m s os = .ok (n, pend)
  | [], m, _ => ⟨m, [], rfl⟩
  | o :: os, m, bound => by
    have here := bound o
    rw [List.count_cons_self] at here
    obtain ⟨ob, ho, pos⟩ : ∃ ob, m.obj? o = some ob ∧ ob.handles ≠ 0 := by
      unfold Machine.outstanding at here
      cases ho : m.obj? o with
      | none =>
        rw [ho] at here
        simp at here
      | some ob =>
        rw [ho] at here
        simp only [Option.map_some, Option.getD_some] at here
        exact ⟨ob, rfl, by omega⟩
    obtain ⟨m₁, p₁, first⟩ : ∃ m₁ p₁, endHandle m s o none = .ok (m₁, p₁) := by
      have more : (ob.handles == 0) = false := beq_eq_false_iff_ne.mpr pos
      simp only [endHandle, ho, more, Bool.false_eq_true, ↓reduceIte]
      split <;> exact ⟨_, _, rfl⟩
    have balance := (HandleCount.one_end first).balance
    obtain ⟨n, p₂, rest⟩ := endHandlesOk s os m₁ fun x => by
      have b := bound x
      have e := balance x
      rw [show o :: os = [o] ++ os from rfl, List.count_append] at b
      omega
    exact ⟨n, p₁ ++ p₂, by simp only [endHandles, first, rest]⟩

/-- A place that holds a value can be left holding none. -/
theorem clearRuns {s : Store} {p : Place} {held : Held} (get : s.get? p = some held) :
    ∃ s', s.put p none = some s' := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact ⟨_, Store.put_root s r none⟩
  | cons i rest =>
    cases root : s.root? r with
    | none => simp [Store.get?, root] at get
    | some h =>
      cases h with
      | ref q => simp [Store.get?, root] at get
      | range b es => simp [Store.get?, root] at get
      | owned v =>
        simp only [Store.get?, root] at get
        obtain ⟨w, part, _⟩ := Option.map_eq_some_iff.mp get
        obtain ⟨v', cleared⟩ := Option.isSome_iff_exists.mp
          (StateProof.setAt_of_at (List.cons_ne_nil i rest) part)
        exact ⟨s.setRoot r (some (.owned v')), by simp only [Store.put, root, cleared, Option.map_some]⟩

/-- A release's walk names no object more often than the object counts
handles: the walk visits the value's own handles, which the store holds. -/
theorem walkBound {m : Machine P} {p : Place} {walk : Owned → List ObjId} {v : Owned} {store : Store}
    (unique : HandleCount.Unique m.store) (live : StoredHandlesLive m) (counted : HandlesCountedIn m)
    (get : m.store.get? p = some (.owned v)) (put : m.store.put p none = some store)
    (perm : (walk v).Perm v.handles) (o : ObjId) : (walk v).count o ≤ m.outstanding o := by
  rw [perm.count_eq]
  by_cases mem : o ∈ v.handles
  · have held : v.handles.count o ≤ (storeHandles m.store).count o := by
      have c := HandleCount.put_count unique put o
      rw [get] at c
      change (storeHandles store).count o + v.handles.count o = (storeHandles m.store).count o + 0 at c
      omega
    obtain ⟨w, stored, has⟩ := Store.handleAtRoot get (show o ∈ Held.handleList (.owned v) from mem)
    obtain ⟨ob, ho, alive⟩ := live _ stored o has
    have total := counted o ob ho alive
    have e : m.outstanding o = ob.handles := by
      unfold Machine.outstanding
      rw [ho]
      rfl
    rw [e, total]
    unfold handlesHeld
    unfold storeHandles at held
    omega
  · rw [List.count_eq_zero_of_not_mem mem]
    exact Nat.zero_le _

/-- A release whose place holds a value and can be cleared is defined where
its walk's handles are counted. -/
theorem releaseRuns {m : Machine P} {st : Strand P} {p : Place} {walk : Owned → List ObjId} {held : Held}
    {store : Store} (get : m.store.get? p = some held) (put : m.store.put p none = some store)
    (count : ∀ v, held = .owned v → ∀ o, (walk v).count o ≤ m.outstanding o) :
    ∃ n e, pendingStep m st (.release p walk) = .next n e := by
  obtain ⟨m', pend, rel⟩ : ∃ m' pend, release walk m st.id p = .ok (m', pend) := by
    simp only [release, get, put]
    cases held with
    | ref r => exact ⟨_, _, rfl⟩
    | range r q => exact ⟨_, _, rfl⟩
    | owned v =>
      refine endHandlesOk st.id _ _ fun o => Nat.le_trans (count v rfl o) (Nat.le_of_eq ?_)
      unfold Machine.outstanding
      split <;> simp only [ReplayOwed.emit_obj] <;> rfl
  simp only [pendingStep, rel]
  exact ⟨_, _, rfl⟩

/-- An end of life that gives the state to no close is defined where the
object lives and its creation gave a walk. -/
theorem lifeRuns {m : Machine P} {st : Strand P} {o : ObjId} {ob : Obj} {walk : Owned → List ObjId}
    (found : m.obj? o = some ob) (alive : ob.live = true) (walks : m.walk? o = some walk) :
    ∃ n e, pendingStep m st (.endOfLife o none) = .next n e := by
  obtain ⟨r, life⟩ : ∃ r, endOfLife m st.id o none = .ok r := by
    have same : ∀ x : Obj, (m.setObj o x).walk? o = some walk := fun _ => walks
    simp only [endOfLife, found, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ReplayOwed.emit_walk, same]
    exact ⟨_, rfl⟩
  simp only [pendingStep, life]
  exact ⟨_, _, rfl⟩

/-- A release, as a strand's step: it clears its place, accesses nothing but
that place, and queues only ends of life. -/
theorem releasedStep {w nn : Machine P} {st : Strand P} {p : Place} {walk : Owned → List ObjId}
    {e : List Effect} (h : pendingStep w st (.release p walk) = .next nn e) :
    ∃ held pend, w.store.get? p = some held ∧ w.store.put p none = some nn.store ∧
      nn.strands = Strands.setL w.strands { st with pending := pend ++ st.pending } ∧
      (∀ q ∈ pend, ∃ o, q = .endOfLife o none) ∧
      ReplaySides.Adds (fun k => ∀ a, k = .access a → a = { kind := .consume, place := p }) w nn := by
  simp only [pendingStep] at h
  cases rel : release walk w st.id p with
  | error msg =>
    rw [rel] at h
    cases h
  | ok res =>
    obtain ⟨m', pend⟩ := res
    rw [rel] at h
    dsimp only at h
    injection h with h1 _
    subst h1
    obtain ⟨held, store, mid, hg, hs, mstore, _, mstrands, _, addsMid, E, _, _, _⟩ := ReplayOwed.released rel
    refine ⟨held, pend, hg, hs.trans (congrArg some (E.store.trans mstore).symm), ?_, ?_,
      (addsMid.trans (E.trace.mono fun k nk a e => absurd e (nk a))).set _⟩
    · (rw [Strands.setStrand_strands, E.strands, mstrands]) <;> rfl
    · intro q hq
      obtain ⟨o, _, eq⟩ := E.queued q hq
      exact ⟨o, eq⟩

/-- The step that clears a place has the event of its consumption. -/
theorem consumed {C : Type} [Code C P] {c : C} {env : Env} {n n₁ : Machine P} {src : StepSource} {p : Place}
    {held : Held} (inv : FrameStep.Inv n) (step : stepAt c env n src = some n₁)
    (get : n.store.get? p = some held) (put : n.store.put p none = some n₁.store)
    (adds : ReplaySides.Adds (fun k => ∀ a, k = .access a → a = { kind := .consume, place := p }) n n₁) :
    ∃ e ∈ stepEvents n n₁, ∃ a, e.kind = .access a ∧ p = a.place := by
  have ne : n₁.store.get? p ≠ n.store.get? p := by
    rw [StateProof.get?_put_self put, get]
    exact fun h => by cases h
  rcases (FrameStep.stepAt_rel inv step).store p ne with ⟨e, he, a, ha, _, _⟩ | ⟨act, name, _, changed⟩
  · obtain ⟨es, trace, only⟩ := adds
    have mem : e ∈ es := by
      unfold stepEvents at he
      have len : n.trace.toList.length = n.trace.size := by simp
      rw [trace, ← len, List.drop_left] at he
      exact he
    exact ⟨e, he, a, ha, by rw [only e mem a ha]⟩
  · exact absurd (by rw [FrameStep.put_acts put]) changed

/-! ## The drop of an activation -/

theorem findEntry : ∀ {L : List (Root × Held)} {r : Root} {h : Held}, (L.map Prod.fst).Nodup →
    (r, h) ∈ L → L.find? (·.1 == r) = some (r, h)
  | [], _, _, _, mem => by cases mem
  | (k, v) :: L, r, h, nd, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | rest
    · cases eq
      simp [List.find?]
    · have ne : k ≠ r := fun e => nd.1 (List.mem_map.mpr ⟨(r, h), rest, e.symm⟩)
      have b : (k == r) = false := beq_eq_false_iff_ne.mpr ne
      simp only [List.find?, b]
      exact findEntry nd.2 rest

/-- The values an activation's bindings hold are those its bindings give. -/
theorem activation_iff {s : Store} (unique : HandleCount.Unique s) {a : ActId} {h : Held} :
    h ∈ s.activation a ↔ ∃ name, s.root? (.binding a name) = some h := by
  constructor
  · intro mem
    unfold Store.activation at mem
    obtain ⟨⟨r, w⟩, entry, eq⟩ := List.mem_filterMap.mp mem
    cases r with
    | binding b name =>
      dsimp only at eq
      split at eq
      · rename_i same
        obtain rfl := beq_iff_eq.mp same
        obtain rfl := Option.some.inj eq
        refine ⟨name, ?_⟩
        unfold Store.root?
        rw [findEntry unique entry]
        rfl
      · cases eq
    | state o => cases eq
    | constant x => cases eq
    | frozen o => cases eq
    | word o => cases eq
  · rintro ⟨name, look⟩
    unfold Store.root? at look
    obtain ⟨⟨r, w⟩, found, rfl⟩ := Option.map_eq_some_iff.mp look
    have key : r = .binding a name := by simpa using List.find?_some found
    subst key
    unfold Store.activation
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_find?_eq_some found, by simp⟩

/-- An activation whose bindings agree owes release work on both sides or on
neither. -/
theorem workAgrees {s t : Store} (us : HandleCount.Unique s) (ut : HandleCount.Unique t) {a : ActId}
    (agree : ∀ name, s.root? (.binding a name) = t.root? (.binding a name))
    (clean : (t.activation a).any Held.releaseWork = false) :
    (s.activation a).any Held.releaseWork = false := by
  cases e : (s.activation a).any Held.releaseWork with
  | false => rfl
  | true =>
    obtain ⟨h, mem, work⟩ := List.any_eq_true.mp e
    obtain ⟨name, look⟩ := (activation_iff us).mp mem
    have there := (activation_iff ut).mpr ⟨name, (agree name).symm.trans look⟩
    rw [List.any_eq_true.mpr ⟨h, there, work⟩] at clean
    cases clean

theorem dropClean {m n : Machine P} {st : Strand P} {a : ActId} {e : List Effect}
    (h : pendingStep m st (.drop a) = .next n e) : (m.store.activation a).any Held.releaseWork = false := by
  simp only [pendingStep] at h
  split at h
  · cases h
  · rename_i no
    exact Bool.eq_false_iff.mpr no

theorem dropRuns {m : Machine P} {st : Strand P} {a : ActId}
    (clean : (m.store.activation a).any Held.releaseWork = false) :
    ∃ n e, pendingStep m st (.drop a) = .next n e := by
  simp only [pendingStep, clean, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, rfl⟩

/-- A drop below a frame completes no strand. -/
theorem dropStrands {m n : Machine P} {st : Strand P} {a : ActId} {e : List Effect}
    (h : pendingStep m st (.drop a) = .next n e) (frames : st.frames ≠ []) :
    n.strands = Strands.setL m.strands st := by
  rcases ReplaySteps.pending_strands h with ⟨_, _, no, _⟩ | ⟨act, _, eq⟩
  · exact absurd rfl (no a)
  · have busy : st.frames.isEmpty = false := by
      cases hf : st.frames with
      | nil => exact absurd hf frames
      | cons f fs => rfl
    rw [eq, ReplaySteps.dropKeeps st busy]

/-! ## The queues -/

/-- What the rest of a queue owes. -/
theorem owesTail {m : Machine P} {t : Strand P} {x : Pending} {ys : List Pending}
    (owes : OtherStep.Owes m t) (h : t.pending = x :: ys) : OtherStep.Owes m { t with pending := ys } := by
  intro q hq
  have g := owes q (by rw [h]; exact List.mem_cons_of_mem _ hq)
  cases q with
  | release p w => exact g
  | endOfLife o r => exact g
  | drop a => trivial

/-- An object a strand's statement holds counts a handle for it. -/
theorem heldCounted {m : Machine P} (counted : HandlesCountedIn m) {r : Strand P} (mem : r ∈ m.strands)
    {i : ObjId} (holds : i ∈ r.holding) {a : Obj} (ha : m.obj? i = some a) (alive : a.live = true) :
    a.handles ≠ 0 := by
  intro zero
  have c := counted i a ha alive
  have inFilter : r ∈ m.strands.filter (fun st => st.holding.contains i || st.mode.begun i) :=
    List.mem_filter.mpr ⟨mem, by simp [holds]⟩
  have positive := List.length_pos_of_mem inFilter
  unfold handlesHeld at c
  omega

/-- The objects a strand may write in a statement count a handle. -/
def WritesCounted (m : Machine P) (t : Strand P) : Prop :=
  ∀ i ∈ t.writes, ∀ a, m.obj? i = some a → a.live = true → a.handles ≠ 0

/-- A step keeps which of the remaining steps are program places. -/
theorem filterTail {m m₁ : Machine P} {t : Strand P} {x : Pending} {ys : List Pending}
    (inv : OtherStep.Inv m) (life : OtherStep.Life m m₁) (mem : t ∈ m.strands) (owes : t.pending = x :: ys)
    (counted : WritesCounted m t) :
    ys.filter (Pending.programPlace m₁) = ys.filter (Pending.programPlace m) :=
  OtherStep.filter_kept (t := { t with pending := ys }) life inv.dead (owesTail (inv.owes t mem) owes)
    fun _ => counted

/-- A program place at the head of the actual queue heads the queue alone
once that one leads with a program place. -/
theorem sameHead {m n : Machine P} {x : Pending} {rest L : List Pending}
    (queue : (x :: rest).filter (Pending.programPlace m) = L.filter (Pending.programPlace n))
    (program : Pending.programPlace m x = true) (head : ∀ p ∈ L.head?, p.programPlace n = true) :
    ∃ ts, L = x :: ts ∧ rest.filter (Pending.programPlace m) = ts.filter (Pending.programPlace n) := by
  cases L with
  | nil => simp [List.filter, program] at queue
  | cons x' ts =>
    have program' : Pending.programPlace n x' = true := head x' rfl
    simp only [List.filter, program, program'] at queue
    obtain ⟨rfl, tail⟩ := List.cons.inj queue
    exact ⟨ts, rfl, tail⟩

/-! ## The places compared -/

/-- A step of the run alone compares no more frozen values and words. -/
theorem retainedSolo {m n n₁ : Machine P} {t t₁ : Strand P} {p : Place} (life : OtherStep.Life n n₁)
    (same : t₁.reach = t.reach) (h : MemberRetained m n₁ t₁ p) : MemberRetained m n t p := by
  cases hr : p.root with
  | frozen o =>
    simp only [MemberRetained, hr] at h ⊢
    obtain ⟨actual, solo⟩ := h
    exact ⟨actual, life.alive solo⟩
  | word o =>
    simp only [MemberRetained, hr] at h ⊢
    obtain ⟨actual, solo⟩ := h
    exact ⟨actual, life.alive solo⟩
  | state o =>
    simp only [MemberRetained, MemberStorage, hr] at h ⊢
    rw [← same]
    exact h
  | binding a name => simp only [MemberRetained, MemberStorage, hr]
  | constant x => simp only [MemberRetained, MemberStorage, hr]

/-- An object a compared place names lives, on a side `x` where the objects
the member's statement holds do. -/
theorem retainedLive {m n x : Machine P} {t : Strand P} {p : Place}
    (side : ∀ o, ObjectRetained m n o → (x.obj? o).all Obj.live = true)
    (held : ∀ o ∈ t.reach.holding, ∃ ob, x.obj? o = some ob ∧ ob.live = true)
    (h : MemberRetained m n t p) :
    ∀ o, p.root = .state o ∨ p.root = .frozen o ∨ p.root = .word o →
      ∀ ob, x.obj? o = some ob → ob.live = true := by
  intro o root ob hob
  have alive : ObjectRetained m n o → ob.live = true := fun r => by
    have a := side o r
    rw [hob] at a
    exact a
  rcases root with hr | hr | hr
  · simp only [MemberRetained, MemberStorage, hr] at h
    obtain ⟨b, hb, l⟩ := held o h
    rw [hob] at hb
    cases hb
    exact l
  · simp only [MemberRetained, hr] at h
    exact alive h
  · simp only [MemberRetained, hr] at h
    exact alive h

/-! ## The run alone -/

section
variable {C Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m n start : Machine P} {y : StrandId} {k : MemberKey} {st t : Strand P}

/-- The objects a member's statement reaches live and count a handle in its
run alone. -/
theorem soloHeld (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m y k start) (path : StepsAlone c env.solo y (fun _ => True) start n)
    (look : n.strand? y = some t) (active : t.completed = false) :
    (∀ o ∈ t.reach.holding, ∃ ob, n.obj? o = some ob ∧ ob.live = true) ∧ WritesCounted n t := by
  refine ⟨soloHeldObjectsLive C P Q c env J V den T m facts live y k start birth n path t look active, ?_⟩
  intro i hi a ha alive
  have counted := (ReplaySides.soloFacts facts birth live path).counted
  obtain ⟨t₀, _, _, kept⟩ := SoloHeld.keptAlong facts live birth
  have final := kept n path
  have own := ReplayPlaces.writesHeld hi
  unfold Strand.reach at own
  split at own
  · rw [(final.own t look).1] at own
    obtain ⟨_, r, lookR, _, holds⟩ := final.inherited i own
    exact heldCounted counted (List.mem_of_find?_eq_some lookR) holds ha alive
  · exact heldCounted counted (List.mem_of_find?_eq_some look) own ha alive

/-- The queue of a member run alone gives no state to a close. -/
theorem soloQuiet (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m y k start) (path : StepsAlone c env.solo y (fun _ => True) start n) :
    ReplayCleanup.Quiet y n := by
  refine ReplayCleanup.quietRun (fun x pre => (ReplaySides.soloFacts facts birth live pre).rows) path
    (.refl _) ?_
  obtain ⟨before, s, reached, step, _, absent, mem, taken⟩ := birth
  obtain ⟨t₀, look₀, empty⟩ := Birth.bornIdle (src := .strand s) reached step mem absent taken
  intro s look p hp
  obtain rfl : t₀ = s := Option.some.inj (look₀.symm.trans look)
  rw [empty] at hp
  cases hp

/-- A member run alone keeps a frame until it completes, and owes drops only
of activations below it. -/
theorem soloRecord (birth : MemberStart c env m y k start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) (look : n.strand? y = some t) :
    ReplayControl.ChildRecord y t := by
  obtain ⟨before, s, reached, step, _, absent, mem, taken⟩ := birth
  obtain ⟨t₀, look₀, member, empty, g, frames, origin, act⟩ :=
    Birth.bornFrame (src := .strand s) reached step mem absent taken
  have first : ReplayControl.ChildRecord y t₀ := by
    refine ⟨member, fun _ => by rw [frames]; exact List.cons_ne_nil _ _, ?_, ?_⟩
    · intro g' hg
      rw [frames] at hg
      rw [List.mem_singleton.mp hg, origin]
      exact ⟨List.prefix_refl _, act⟩
    · intro a ha
      rw [empty] at ha
      cases ha
  obtain ⟨t₁, look₁, record⟩ := ReplayControl.childAlong path t₀ look₀ first
  obtain rfl : t₁ = t := Option.some.inj (look₁.symm.trans look)
  exact record

/-! ## The position while the run alone still owes cleanup -/

/-- A position but for the head of the queue alone, which may still be object
cleanup. -/
structure Near (c : C) (env : Env) (m : Machine P) (y : StrandId) (st : Strand P) (start n : Machine P)
    (t : Strand P) : Prop where
  alone : StepsAlone c env.solo y (fun _ => True) start n
  look : n.strand? y = some t
  counts : ∀ o, y <+: o → m.counts o = n.counts o
  frames : st.frames = t.frames
  completed : st.completed = t.completed
  reach : st.reach = t.reach
  queue : st.pending.filter (Pending.programPlace m) = t.pending.filter (Pending.programPlace n)
  run : t.mode = .run
  member : t.member = true
  result : t.resultTo = none
  agree : ∀ p, MemberRetained m n t p → OutsidePreserves c env start m y p → PlaceAgrees m.store n.store p

theorem Near.position (near : Near c env m y st start n t) (birth : MemberStart c env m y k start)
    (look : m.strand? y = some st) (mode : st.mode = .run) (member : st.member = true)
    (result : st.resultTo = none) (head : ∀ p ∈ t.pending.head?, p.programPlace n = true) :
    MemberPosition c env m y k st start n where
  birth := birth
  alone := near.alone
  strand := look
  id := ReplaySteps.foundId look
  counts := near.counts
  control := ⟨t, near.look, ⟨near.frames, near.completed, near.reach, near.queue, head, mode, near.run,
    (ReplaySteps.foundId look).trans (ReplaySteps.foundId near.look).symm, member, near.member, result,
    near.result⟩, near.agree⟩

/-- The run alone takes the object cleanup its queue leads with, against an
actual machine `u` that stays. -/
theorem Near.cleanup {u : Machine P} (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m y k start) (near : Near c env u y st start n t)
    (active : t.completed = false) {x : Pending} {ys : List Pending} (owes : t.pending = x :: ys)
    (skip : Pending.programPlace n x = false) {K : List ObjId}
    (cover : ∀ o, (n.obj? o).isSome = true → o ∈ K) :
    ∃ n₁ t₁, Near c env u y st start n₁ t₁ ∧ t₁.completed = false ∧
      (∀ o, (n₁.obj? o).isSome = true → (n.obj? o).isSome = true) ∧
      ReplayOwed.msum (fun o => ReplayOwed.weight (n₁.obj? o)) K + t₁.pending.length <
        ReplayOwed.msum (fun o => ReplayOwed.weight (n.obj? o)) K + t.pending.length := by
  have F := ReplaySides.soloFacts facts birth live near.alone
  have mem : x ∈ t.pending := by rw [owes]; exact List.mem_cons_self
  obtain ⟨heldN, counted⟩ := soloHeld facts live birth near.alone near.look active
  obtain ⟨nn, e, pend, _, step, look₁, counts, _, cleaned⟩ := ReplayCleanup.cleanupStep F near.look active
    owes (soloQuiet facts live birth near.alone t near.look x mem) skip
  have kept := filterTail F.inv cleaned.progress (List.mem_of_find?_eq_some near.look) owes counted
  refine ⟨commit nn e, { t with steps := t.steps + 1, pending := pend ++ ys }, ?_, active,
    cleaned.recorded, ?_⟩
  · refine ⟨ReplayControl.snoc near.alone trivial step, look₁,
      fun o pre => (near.counts o pre).trans (counts o).symm, near.frames, near.completed, near.reach, ?_,
      near.run, near.member, near.result, ?_⟩
    · have old : t.pending.filter (Pending.programPlace n) = ys.filter (Pending.programPlace n) := by
        rw [owes]
        simp only [List.filter, skip]
      show _ = (pend ++ ys).filter (Pending.programPlace (commit nn e))
      rw [List.filter_append, ReplayCleanup.filterNone cleaned.queued, List.nil_append, kept, near.queue, old]
    · intro p retained stable
      have before : MemberRetained u n t p := retainedSolo (t := t)
        (t₁ := { t with steps := t.steps + 1, pending := pend ++ ys }) cleaned.progress rfl retained
      exact StorePut.agrees_trans (near.agree p before stable)
        (StorePut.agrees_symm (cleaned.agrees (retainedLive (fun _ r => r.2) heldN before)))
  · have less := cleaned.less F.inv.dead cover
    show _ + (pend ++ ys).length < _
    rw [owes, List.length_append, List.length_cons]
    omega

/-- The run alone reaches its next program place or an empty queue. -/
theorem settle {u : Machine P} (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m y k start) (K : List ObjId) :
    ∀ (N : Nat) (n : Machine P) (t : Strand P), Near c env u y st start n t → t.completed = false →
      (∀ o, (n.obj? o).isSome = true → o ∈ K) →
      ReplayOwed.msum (fun o => ReplayOwed.weight (n.obj? o)) K + t.pending.length ≤ N →
      ∃ n₁ t₁, Near c env u y st start n₁ t₁ ∧ ∀ p ∈ t₁.pending.head?, p.programPlace n₁ = true := by
  intro N
  induction N with
  | zero =>
    intro n t near _ _ bound
    cases hp : t.pending with
    | nil => exact ⟨n, t, near, by simp [hp]⟩
    | cons x ys =>
      rw [hp, List.length_cons] at bound
      omega
  | succ N ih =>
    intro n t near active cover bound
    cases hp : t.pending with
    | nil => exact ⟨n, t, near, by simp [hp]⟩
    | cons x ys =>
      cases program : Pending.programPlace n x with
      | true =>
        refine ⟨n, t, near, fun p hq => ?_⟩
        rw [hp] at hq
        obtain rfl : x = p := Option.some.inj hq
        exact program
      | false =>
        obtain ⟨n₁, t₁, near₁, active₁, recorded, less⟩ :=
          near.cleanup facts live birth active hp program cover
        exact ih n₁ t₁ near₁ active₁ (fun o ho => cover o (recorded o ho)) (by omega)

/-- What a step of the actual member protects, the prefix before it does. -/
theorem outsideBack {m₁ : Machine P} {p : Place} (step : stepBy c env m y = some m₁)
    (h : OutsidePreserves c env start m₁ y p) : OutsidePreserves c env start m y p :=
  fun u v src before move after => h u v src before move (after.tail (s := .strand y) step)

/-- The actual member takes object cleanup, against the same point of its run
alone. -/
theorem Near.actual {m₁ : Machine P} (near : Near c env m y st start n t)
    (step : stepBy c env m y = some m₁) (inv : OtherStep.Inv m) (look : m.strand? y = some st)
    (heldM : ∀ o ∈ st.reach.holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true)
    (counted : WritesCounted m st) {x : Pending} {rest pend : List Pending} (owes : st.pending = x :: rest)
    (skip : Pending.programPlace m x = false) (counts : ∀ o, m₁.counts o = m.counts o)
    (cleaned : ReplayCleanup.Cleaned m m₁ x pend) :
    Near c env m₁ y { st with steps := st.steps + 1, pending := pend ++ rest } start n t := by
  have kept := filterTail inv cleaned.progress (List.mem_of_find?_eq_some look) owes counted
  refine ⟨near.alone, near.look, fun o pre => (counts o).trans (near.counts o pre), near.frames,
    near.completed, near.reach, ?_, near.run, near.member, near.result, ?_⟩
  · have old : st.pending.filter (Pending.programPlace m) = rest.filter (Pending.programPlace m) := by
      rw [owes]
      simp only [List.filter, skip]
    show (pend ++ rest).filter (Pending.programPlace m₁) = _
    rw [List.filter_append, ReplayCleanup.filterNone cleaned.queued, List.nil_append, kept, ← old, near.queue]
  · intro p retained stable
    have before : MemberRetained m n t p := OtherStep.retained_back cleaned.progress retained
    exact StorePut.agrees_trans
      (cleaned.agrees (retainedLive (fun _ r => r.1) (by rw [← near.reach]; exact heldM) before))
      (near.agree p before (outsideBack step stable))

/-- Both executions take the program place at the head of their queues, with
the same change to the places compared. -/
theorem Near.both {m₁ n₁ : Machine P} (near : Near c env m y st start n t)
    (stepM : stepBy c env m y = some m₁) (stepN : stepBy c env.solo n y = some n₁)
    (invM : OtherStep.Inv m) (invN : OtherStep.Inv n) (look : m.strand? y = some st)
    (countedM : WritesCounted m st) (countedN : WritesCounted n t)
    {x : Pending} {rest ts pm pn : List Pending} (owesM : st.pending = x :: rest) (owesN : t.pending = x :: ts)
    (tails : rest.filter (Pending.programPlace m) = ts.filter (Pending.programPlace n))
    (lookN : n₁.strand? y = some { t with steps := t.steps + 1, pending := pn ++ ts })
    (endsM : ∀ q ∈ pm, ∃ o, q = .endOfLife o none) (endsN : ∀ q ∈ pn, ∃ o, q = .endOfLife o none)
    (countsM : ∀ o, m₁.counts o = m.counts o) (countsN : ∀ o, n₁.counts o = n.counts o)
    (edit : ∀ p, PlaceAgrees m.store n.store p → PlaceAgrees m₁.store n₁.store p) :
    Near c env m₁ y { st with steps := st.steps + 1, pending := pm ++ rest } start n₁
      { t with steps := t.steps + 1, pending := pn ++ ts } := by
  have lifeM : OtherStep.Life m m₁ := (invM.step (src := .strand y) stepM).life
  have lifeN : OtherStep.Life n n₁ := (invN.step (src := .strand y) stepN).life
  have empty : ∀ (z : Machine P) (L : List Pending), (∀ q ∈ L, ∃ o, q = .endOfLife o none) →
      L.filter (Pending.programPlace z) = [] := fun z L h => ReplayCleanup.filterNone fun q hq => by
    obtain ⟨o, rfl⟩ := h q hq
    rfl
  refine ⟨ReplayControl.snoc near.alone trivial stepN, lookN,
    fun o pre => (countsM o).trans ((near.counts o pre).trans (countsN o).symm), near.frames, near.completed,
    near.reach, ?_, near.run, near.member, near.result, ?_⟩
  · show (pm ++ rest).filter (Pending.programPlace m₁) = (pn ++ ts).filter (Pending.programPlace n₁)
    rw [List.filter_append, List.filter_append, empty m₁ pm endsM, empty n₁ pn endsN, List.nil_append,
      List.nil_append, filterTail invM lifeM (List.mem_of_find?_eq_some look) owesM countedM,
      filterTail invN lifeN (List.mem_of_find?_eq_some near.look) owesN countedN]
    exact tails
  · intro p retained stable
    have solo : MemberRetained m₁ n t p := retainedSolo (t := t)
      (t₁ := { t with steps := t.steps + 1, pending := pn ++ ts }) lifeN rfl retained
    exact edit p (near.agree p (OtherStep.retained_back lifeM solo) (outsideBack stepM stable))

/-! ## The actual step -/

/-- The objects the actual member's statement reaches live and count a
handle. -/
theorem actualHeld (facts : MemberFacts c env J V den T m) (live : m.ended = none) (mem : st ∈ m.strands)
    (active : st.completed = false) :
    (∀ o ∈ st.reach.holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true) ∧ WritesCounted m st := by
  have point := (Ordinary.onPath facts (Ordinary.advances facts live)).point m ⟨facts.reached, .refl _⟩
  refine ⟨point.live st mem active, fun i hi a ha alive => ?_⟩
  obtain ⟨r, hr, own⟩ := point.holders st mem active i (ReplayPlaces.writesHeld hi)
  exact heldCounted (facts.faithful.counted m ⟨facts.reached, .refl _⟩) hr own ha alive

/-- A release the actual member owes is defined where its place holds a value
and can be cleared. -/
theorem actualRelease (facts : MemberFacts c env J V den T m) (mem : st ∈ m.strands)
    (member : st.member = true) {p : Place} {walk : Owned → List ObjId} {rest : List Pending}
    (owes : st.pending = .release p walk :: rest) {held : Held} {store : Store}
    (get : m.store.get? p = some held) (put : m.store.put p none = some store) (x : Strand P) :
    ∃ n e, pendingStep m x (.release p walk) = .next n e := by
  have r := facts.resources m ⟨facts.reached, .refl _⟩ st mem member
  unfold MemberResources at r
  rw [owes] at r
  obtain ⟨handles, perm, _⟩ := r
  refine releaseRuns get put fun v eq o => ?_
  subst eq
  exact walkBound (Reachability.reached facts.reached).1.1 handles
    (facts.faithful.counted m ⟨facts.reached, .refl _⟩) get put (perm v get) o

/-- Object cleanup the actual member owes is defined, and gives no state to a
close. -/
theorem actualCleanup (facts : MemberFacts c env J V den T m) (mem : st ∈ m.strands)
    (member : st.member = true) {x : Pending} {rest : List Pending} (owes : st.pending = x :: rest)
    (skip : Pending.programPlace m x = false) (z : Strand P) :
    ReplayOwed.calm x = true ∧ ∃ n e, pendingStep m z x = .next n e := by
  have r := facts.resources m ⟨facts.reached, .refl _⟩ st mem member
  unfold MemberResources at r
  rw [owes] at r
  cases x with
  | drop a => simp [Pending.programPlace] at skip
  | endOfLife o r' =>
    obtain ⟨_, rfl, ob, walk, found, alive, _, walks, _⟩ := r
    exact ⟨rfl, lifeRuns found alive walks⟩
  | release p walk =>
    refine ⟨rfl, ?_⟩
    obtain ⟨_, _, root⟩ := r
    cases clean : m.cleanupObject? p with
    | none => simp [Pending.programPlace, clean] at skip
    | some o =>
      obtain ⟨ob, found, dead, _, rfl⟩ := ReplayCleanup.cleanup_some clean
      cases value : m.store.root? (ob.kind.root o) with
      | none => exact absurd value (root o ob found dead rfl)
      | some held =>
        exact actualRelease facts mem member owes ((Store.get?_root _ _).trans value)
          (Store.put_root _ _ _) z

/-- The bindings of an activation below the member agree. -/
theorem bindingAgrees (hist : MemberHistory c env start m y k st)
    (near : Near c env m y st start n t) {a : ActId} (own : y <+: a.1) (name : String) :
    PlaceAgrees m.store n.store (Place.binding a name) := by
  obtain ⟨before, s, reached, step, _⟩ := hist.birth
  have toStart : Reaches c env (Machine.start c) start := reached.tail (s := .strand s) step
  apply near.agree (Place.binding a name) (by trivial)
  intro u v src pre move after outside
  apply memberPlaceFrame C P c env u v src _ (ReplayControl.reachesAppend toStart pre) move
  obtain ⟨same, apart⟩ := (hist.outside u v src pre move after outside).2 a own
  rintro (⟨e, he, b, hb, _, overlap⟩ | ⟨act, label, root, changed⟩)
  · rw [apart e he b hb name] at overlap
    cases overlap
  · change Root.binding a name = Root.binding act label at root
    cases root
    exact changed same

/-- What the step gives beside its definedness: the member's next record and
a point of its run alone short of the next program place. -/
def Goes (c : C) (env : Env) (m : Machine P) (y : StrandId) (st : Strand P) (start : Machine P)
    (x : Pending) (rest : List Pending) : Prop :=
  ∃ n' e, pendingStep m { st with steps := st.steps + 1, pending := rest } x = .next n' e ∧
    (stepBy c env m y = some (commit n' e) → ∃ pend n₁ t₁,
      (commit n' e).strand? y = some { st with steps := st.steps + 1, pending := pend } ∧
      Near c env (commit n' e) y { st with steps := st.steps + 1, pending := pend } start n₁ t₁ ∧
      t₁.completed = false)

/-- The next record of a member whose step sets it. -/
theorem nextLook {n' : Machine P} {e : List Effect} {x : Strand P} (look : m.strand? y = some st)
    (id : x.id = st.id) (h : n'.strands = Strands.setL m.strands x) : (commit n' e).strand? y = some x :=
  ReplaySteps.found look (id.trans (ReplaySteps.foundId look)) h

/-- The actual member's object cleanup. -/
theorem cleanupGoes (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (look : m.strand? y = some st) (active : st.completed = false) (member : st.member = true)
    (near : Near c env m y st start n t) {x : Pending} {rest : List Pending} (owes : st.pending = x :: rest)
    (skip : Pending.programPlace m x = false) : Goes c env m y st start x rest := by
  have mem := List.mem_of_find?_eq_some look
  have inv : OtherStep.Inv m := OtherStep.Inv.path facts.reached (OtherStep.Inv.start c)
  obtain ⟨heldM, counted⟩ := actualHeld facts live mem active
  obtain ⟨calm, n', e, hstep⟩ := actualCleanup facts mem member owes skip
    { st with steps := st.steps + 1, pending := rest }
  obtain ⟨pend, strands, cleaned⟩ := ReplayCleanup.cleanedStep (inv.owes st mem)
    (by rw [owes]; exact List.mem_cons_self) calm skip hstep
  refine ⟨n', e, hstep, fun step => ⟨pend ++ rest, n, t, nextLook look rfl strands, ?_, ?_⟩⟩
  · have counts : ∀ o, (commit n' e).counts o = m.counts o :=
      fun o => ReplaySteps.pendingCounts (n := n') hstep o
    exact near.actual step inv look heldM counted owes skip counts cleaned
  · exact near.completed.symm.trans active

/-- A place the run alone releases as the program's, under its own reach. -/
theorem releaseStorage (owes : OtherStep.Owes n t) {p : Place} {walk : Owned → List ObjId}
    (mem : Pending.release p walk ∈ t.pending) (program : Pending.programPlace n (.release p walk) = true) :
    MemberStorage n t p := by
  rcases (show OtherStep.Clean n p ∨ (t.completed = false ∧
      ({ kind := .consume, place := p } : Access).admitted t.writes = true) from owes _ mem) with
    ⟨o, ob, hob, dead, zero, rfl⟩ | ⟨_, adm⟩
  · have clean := ReplayCleanup.cleanup_clean hob dead zero
    simp [Pending.programPlace, clean] at program
  · unfold Access.admitted at adm
    dsimp only at adm
    cases hr : p.root with
    | binding a name => simp only [MemberStorage, hr]
    | constant x => simp only [MemberStorage, hr]
    | state o =>
      simp only [hr] at adm
      simp only [MemberStorage, hr]
      exact ReplayPlaces.writesHeld (List.contains_iff_mem.mp adm)
    | frozen o => simp [hr] at adm
    | word o => simp [hr] at adm

/-- The program release at the head of both queues. -/
theorem releaseGoes (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m y k start) (look : m.strand? y = some st) (active : st.completed = false)
    (member : st.member = true) (near : Near c env m y st start n t)
    (needs : ∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p)
    {p : Place} {walk : Owned → List ObjId} {rest ts : List Pending}
    (owesM : st.pending = .release p walk :: rest) (owesN : t.pending = .release p walk :: ts)
    (program : Pending.programPlace n (.release p walk) = true)
    (tails : rest.filter (Pending.programPlace m) = ts.filter (Pending.programPlace n)) :
    Goes c env m y st start (.release p walk) rest := by
  have mem := List.mem_of_find?_eq_some look
  have activeN : t.completed = false := near.completed.symm.trans active
  have F := ReplaySides.soloFacts facts birth live near.alone
  have inv : OtherStep.Inv m := OtherStep.Inv.path facts.reached (OtherStep.Inv.start c)
  obtain ⟨nn, eN, hstepN, stepN⟩ := ReplayCleanup.owedExists F.live near.look activeN owesN F.defined
  obtain ⟨held, pn, getN, putN, strandsN, endsN, addsN⟩ := releasedStep hstepN
  have existsN : n.store.placeExists p = true := ReplayRelease.existsOfGet F.frame.bound getN
  have need : MemberNeeds c env n y p :=
    ⟨t, near.look, releaseStorage (F.inv.owes t (List.mem_of_find?_eq_some near.look))
        (by rw [owesN]; exact List.mem_cons_self) program,
      .inr ⟨commit nn eN, stepN, .inl (consumed (src := .strand y) F.frame stepN getN putN addsN)⟩⟩
  have same := needs p need
  have getM : m.store.get? p = some held := (same.2 p (ov_covers_refl p)).trans getN
  have existsM : m.store.placeExists p = true := same.1.trans existsN
  obtain ⟨store, putM⟩ := clearRuns getM
  obtain ⟨n', e, hstepM⟩ := actualRelease facts mem member owesM getM putM
    { st with steps := st.steps + 1, pending := rest }
  obtain ⟨_, pm, _, putM', strandsM, endsM, _⟩ := releasedStep hstepM
  refine ⟨n', e, hstepM, fun stepM => ⟨pm ++ rest, commit nn eN,
    { t with steps := t.steps + 1, pending := pn ++ ts }, nextLook look rfl strandsM, ?_, activeN⟩⟩
  have countsM : ∀ o, (commit n' e).counts o = m.counts o :=
    fun o => ReplaySteps.pendingCounts (n := n') hstepM o
  have countsN : ∀ o, (commit nn eN).counts o = n.counts o :=
    fun o => ReplaySteps.pendingCounts (n := nn) hstepN o
  exact near.both stepM stepN inv F.inv look (actualHeld facts live mem active).2
    (soloHeld facts live birth near.alone near.look activeN).2 owesM owesN tails
    (nextLook near.look rfl strandsN) endsM endsN countsM countsN
    (fun q agree => ReplayRows.agreesPut agree putM' putN existsM existsN)

/-- Ending one activation in both stores keeps their agreement at a place: its
own bindings are gone from both, and every other root stays as it was. -/
theorem dropAgrees {s u : Store} (a : ActId) {p : Place} (agree : PlaceAgrees s u p) :
    PlaceAgrees (s.dropActivation a) (u.dropActivation a) p := by
  by_cases own : ∃ name, p.root = .binding a name
  · obtain ⟨name, root⟩ := own
    apply ReplayEdits.agrees_of_root
    · rw [root, FrameStep.root?_drop_self, FrameStep.root?_drop_self]
    · rw [root, ReplayEdits.rootExists_dropped, ReplayEdits.rootExists_dropped]
  · have other : ∀ name, p.root ≠ .binding a name := fun name root => own ⟨name, root⟩
    exact ReplayEdits.agrees_left (FrameStep.root?_drop_other _ _ other) (ReplayEdits.rootExists_drop _ _ other)
      (ReplayEdits.agrees_right (FrameStep.root?_drop_other _ _ other) (ReplayEdits.rootExists_drop _ _ other)
        agree)

/-- The drop at the head of both queues. -/
theorem dropGoes (facts : MemberFacts c env J V den T m) (live : m.ended = none)
    (hist : MemberHistory c env start m y k st) (look : m.strand? y = some st)
    (active : st.completed = false) (near : Near c env m y st start n t)
    {a : ActId} {rest ts : List Pending} (owesM : st.pending = .drop a :: rest)
    (owesN : t.pending = .drop a :: ts)
    (tails : rest.filter (Pending.programPlace m) = ts.filter (Pending.programPlace n)) :
    Goes c env m y st start (.drop a) rest := by
  have birth := hist.birth
  have mem := List.mem_of_find?_eq_some look
  have activeN : t.completed = false := near.completed.symm.trans active
  have F := ReplaySides.soloFacts facts birth live near.alone
  have inv : OtherStep.Inv m := OtherStep.Inv.path facts.reached (OtherStep.Inv.start c)
  have record := soloRecord birth near.alone near.look
  have own : y <+: a.1 := record.drops a (by rw [owesN]; exact List.mem_cons_self)
  have framesN : t.frames ≠ [] := record.frames activeN
  have framesM : st.frames ≠ [] := by rw [near.frames]; exact framesN
  have safeN := (ReplayCleanup.safeAlong near.alone (ReplayCleanup.birthSafe birth).1
    (ReplayCleanup.birthSafe birth).2).1
  obtain ⟨nn, eN, hstepN, stepN⟩ := ReplayCleanup.owedExists F.live near.look activeN owesN F.defined
  have clean := workAgrees (Reachability.reached facts.reached).1.1 safeN.1.1
    (fun name => (bindingAgrees hist near own name).2 _ (ov_covers_refl _)) (dropClean hstepN)
  obtain ⟨n', e, hstepM⟩ := dropRuns (st := { st with steps := st.steps + 1, pending := rest }) clean
  refine ⟨n', e, hstepM, fun stepM => ⟨[] ++ rest, commit nn eN,
    { t with steps := t.steps + 1, pending := [] ++ ts }, nextLook look rfl (dropStrands hstepM framesM), ?_,
    activeN⟩⟩
  have countsM : ∀ o, (commit n' e).counts o = m.counts o :=
    fun o => ReplaySteps.pendingCounts (n := n') hstepM o
  have countsN : ∀ o, (commit nn eN).counts o = n.counts o :=
    fun o => ReplaySteps.pendingCounts (n := nn) hstepN o
  refine near.both stepM stepN inv F.inv look (actualHeld facts live mem active).2
    (soloHeld facts live birth near.alone near.look activeN).2 owesM owesN tails
    (nextLook near.look rfl (dropStrands hstepN framesN)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    countsM countsN fun q agree => ?_
  show PlaceAgrees n'.store nn.store q
  rw [(ReplayCleanup.dropFacts hstepM).1, (ReplayCleanup.dropFacts hstepN).1]
  exact dropAgrees a agree

end

end PendingStep

open PendingStep in
/-- The step a member owes is defined and takes both executions to a next
position. -/
theorem memberPendingTransfers : MemberPendingTransfers := by
  intro C P Q _ c env J V den T m facts y k st queued start n member taken live pos active needs
  have owing : st.pending ≠ [] := queued
  obtain ⟨t, look, ⟨frames, done, reach, queue, head, mode, run, _, isMember, memberN, result, resultN⟩,
    agree⟩ := pos.control
  have near : Near c env m y st start n t :=
    ⟨pos.alone, look, pos.counts, frames, done, reach, queue, run, memberN, resultN, agree⟩
  have room : m.exhausted env = false := by
    simp [Machine.exhausted]
    exact fun x _ _ => facts.inexhaustible x.id x.steps
  cases owes : st.pending with
  | nil => exact absurd owes owing
  | cons x rest =>
    have goes : Goes c env m y st start x rest := by
      cases program : Pending.programPlace m x with
      | false => exact cleanupGoes facts live pos.strand active isMember near owes program
      | true =>
        rw [owes] at queue
        obtain ⟨ts, owesN, tails⟩ := sameHead queue program head
        cases x with
        | endOfLife o r => cases program
        | release p walk =>
          have programN : Pending.programPlace n (.release p walk) = true :=
            head _ (by rw [owesN]; rfl)
          exact releaseGoes facts live pos.birth pos.strand active isMember near needs owes owesN
            programN tails
        | drop a =>
          have hist := memberLineage C P Q c env J V den T m facts y k st start member taken live
            pos.strand active pos.birth
          exact dropGoes facts live hist pos.strand active near owes owesN tails
    obtain ⟨n', e, hstep, post⟩ := goes
    have raw := (stepStrand_pending (c := c) live pos.strand active room owes).trans hstep
    refine ⟨n', e, raw, fun turn => ?_⟩
    have step : stepBy c env m y = some (commit n' e) := by
      simp only [stepBy, raw, turn, ↓reduceIte]
    obtain ⟨pend, n₁, t₁, look₁, near₁, active₁⟩ := post step
    obtain ⟨n₂, t₂, near₂, head₂⟩ := PendingStep.settle facts live pos.birth (n₁.objects.map Prod.fst) _ n₁ t₁ near₁
      active₁ (fun _ ho => ReplayOwed.keyOf ho) (Nat.le_refl _)
    obtain ⟨before, s, reached, first, path, fresh, born, _⟩ := pos.birth
    exact ⟨_, .inl ⟨n₂, near₂.position
      ⟨before, s, reached, first, path.tail (s := .strand y) step, fresh, born, taken⟩ look₁ mode isMember
      result head₂⟩⟩

end Kernel
