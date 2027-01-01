module

public import Whitefoot.StampedRow
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberHandles
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.OwnProofs.Store
public import Whitefoot.OwnProofs.Handles
public import Whitefoot.RelProofs
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-! # Protection of frozen values and private words through their lifetimes (#1122)

The object record distinguishes an absent object from a dead object
whose value may still await release. The handle count can differ between
two executions, even when both still have a handle.
-/

@[expose] public section


namespace Kernel
namespace ObjectPlaces

variable {C P Q : Type} {m n u v : Machine P} {o : ObjId} {r : Root} {s y : StrandId}
  {L : Prop}

def Target (o : ObjId) (r : Root) := r = .frozen o ∨ r = .word o

/-- A root the step lemmas follow: the frozen root and the word of an object,
whatever its record, or its state, which they follow only while the object has
no record (`Abs`). -/
def RootTarget (o : ObjId) (r : Root) := Target o r ∨ r = .state o

/-- No object in `hs`, the objects a step's accesses are admitted under, has
the root as its state. -/
def Away (r : Root) (hs : List ObjId) : Prop := ∀ x, r = .state x → x ∉ hs

/-- The root is the state of an object that has no record. -/
def Abs (r : Root) (l : Option Bool) : Prop := ∀ x, r = .state x → l = none

def life (m : Machine P) (o : ObjId) := (m.obj? o).map Obj.live

def Frames (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, s <+: f.origin

/-- A program release cannot consume these roots. The machine queues
their consumption only after making the object dead. -/
def Owed (r : Root) (l : Option Bool) : Pending → Prop
  | .release p _ => r = p.root → l = some false
  | .endOfLife _ dest => ∀ p ∈ dest, r ≠ p.root
  | .drop _ => True

/-- While the state root's object has no record, no strand holds the object,
reaches it through the statement of a starter, or has begun a statement on it:
a strand holds only an object whose statement it has begun, and begins a
statement only on an object that has a record. The saved attempt must
also satisfy this property when restored. Its creation counter predates
every object index still absent at the current step. -/
def HeldAway (r : Root) (l : Option Bool) (t : Strand P) : Prop :=
  (∀ x, r = .state x → l = none → x ∉ t.holding ∧ x ∉ t.within ∧ Mode.begun x t.mode = false) ∧
  ∀ g, t.attempt = some g → l = none →
    (∀ x, r = .state x → x ∉ g.header.held g.target) ∧
    ∀ i, RootTarget i r → i.1 = g.origin → g.base.creations ≤ i.2

def Thread (r : Root) (l : Option Bool) (t : Strand P) :=
  Frames t.id t.frames ∧ (∀ p ∈ t.pending, Owed r l p) ∧ HeldAway r l t

/-- What is true of a machine for a tracked root, whatever the root: the
object's record and creation count, and the strands. -/
structure ValidAny (o : ObjId) (r : Root) (m : Machine P) : Prop where
  root : RootTarget o r
  records : m.record = true
  bound : life m o ≠ none → o.2 < (m.counts o.1).creations
  creation : life m o ≠ none → ∃ e ∈ m.trace.toList, e.kind = .create o ∧ e.origin = o.1
  threads : ∀ t ∈ m.strands, Thread r (life m o) t
  /-- An object index at or above its origin's creation counter has no record
  yet: with `bound`, an object has a record exactly when its index is below the
  counter. -/
  unborn : life m o = none → (m.counts o.1).creations ≤ o.2

/-- `ValidAny` of an object's frozen root or word, to which the one-step law
(`StepLaw`) applies. -/
structure Valid (o : ObjId) (r : Root) (m : Machine P) : Prop extends ValidAny o r m where
  target : Target o r

theorem initialAny [Code C P] (c : C) (root : RootTarget o r) :
    ValidAny o r (Machine.start c) := by
  have none : life (Machine.start c : Machine P) o = none ↔ (Machine.start c : Machine P).obj? o = none := by
    unfold life
    exact Option.map_eq_none_iff
  refine ⟨root, rfl,
    fun h => Nat.lt_of_not_le fun le => h (none.mpr (Machine.start_obj?_none.mpr le)),
    fun h => Machine.start_created fun e => h (none.mpr e), ?_,
    fun h => Machine.start_obj?_none.mp (none.mp h)⟩
  simp [Machine.start, Machine.startAt, Thread, Frames, HeldAway, Mode.begun]

theorem initial [Code C P] (c : C) (target : Target o r) :
    Valid o r (Machine.start c) :=
  ⟨initialAny c (Or.inl target), target⟩

theorem ValidAny.origin (h : ValidAny o r m) (s : StrandId) : s <+: m.originOf s := by
  unfold Machine.originOf
  cases ht : m.strand? s with
  | none => exact ⟨[], by simp⟩
  | some t =>
    have id : t.id = s := by simpa using List.find?_some ht
    cases hf : t.frames with
    | nil => simp [Strand.origin, hf, id]
    | cons f fs =>
      have pre := (h.threads t (List.mem_of_find?_eq_some ht)).1 f (by rw [hf]; simp)
      simpa [Strand.origin, hf, id] using pre

theorem appendPath [Code C P] {c : C} {env : Env} {a b d : Machine P}
    (ab : Reaches c env a b) (bd : Reaches c env b d) : Reaches c env a d := by
  induction ab with
  | refl => exact bd
  | step u v w s step _ ih => exact .step u v d s step (ih bd)

def Seen (m n : Machine P) (a : Access) : Prop :=
  ∃ e ∈ stepEvents m n, e.kind = .access a

/-- The row read its sources in this step. In particular a saved return
destination alone cannot justify a write to a word. -/
def RowUse [Code C P] (c : C) (m n : Machine P) (s : StrandId) (r : Root) : Prop :=
  ∃ t f fs store evs ctl a, m.strand? s = some t ∧ t.mode = .run ∧ t.pending = [] ∧
    t.frames = f :: fs ∧ execRow t.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs ctl ∧ a ∈ RowEvent.accesses evs ∧ a.place.root = r ∧
    ∀ b ∈ RowEvent.accesses evs, Seen m n ((rowStamp c m store t f fs ctl).access b)

/-- What a step of strand `s` does to the record and the root of an object,
apart from the machine it leaves being valid. -/
structure ChangeBody [Code C P] (c : C) (o : ObjId) (r : Root)
    (m n : Machine P) (s : StrandId) : Prop where
  stays : life m o ≠ none → life n o ≠ none
  dead : life m o = some false → life n o = some false
  born : life m o = none → life n o ≠ none → o.1 = m.originOf s
  changed : m.store.root? r ≠ n.store.root? r →
    (life m o = none ∧ o.1 = m.originOf s) ∨ life n o = some false ∨
    (r = .word o ∧ RowUse c m n s r)
  write : ∀ t, m.strand? s = some t → t.mode = .run → ∀ a, Seen m n a →
    a.place.root = r → a.kind = .write →
      (o = (m.originOf s, (m.counts (m.originOf s)).creations)) ∨ RowUse c m n s r
  /-- An object with no record keeps an empty root: only the creation, which
  gives the object its record, puts a value at a frozen or word root. -/
  empty : life m o = none → m.store.root? r = none → life n o = none → n.store.root? r = none
  /-- The step that gives an object its record is its creation, an event of
  the step. -/
  made : life m o = none → life n o ≠ none → ∃ e ∈ stepEvents m n, e.kind = .create o
  /-- A word root of an object that exists and is not dead afterwards changes
  only by a write the step makes at it. -/
  wrote : r = .word o → m.store.root? r ≠ n.store.root? r → life m o ≠ none →
    life n o ≠ some false → ∃ b, Seen m n b ∧ b.place.root = r ∧ b.kind = .write
  /-- The trace of the step extends the trace before it. -/
  extension : ∃ es, n.trace.toList = m.trace.toList ++ es
  /-- At a frozen root, an access that is not a read is the whole-root write
  that creates the object, or a consumption that is made only after the object
  is dead. No program row, and no step with another control, writes or
  consumes the frozen root of an object that is not dead. -/
  frozen : r = .frozen o → ∀ b, Seen m n b → b.place.root = r → b.kind ≠ .read →
    (b.kind = .write ∧ b.place.path = [] ∧
      o = (m.originOf s, (m.counts (m.originOf s)).creations)) ∨
    (b.kind = .consume ∧ life n o = some false)
  /-- At a word root that holds nothing, an access that is not a read is the
  write of the whole root that creates the object, or a consumption that is
  made only after the object is dead. No row reads, claims or consumes a root
  that holds nothing, so a claim of a part of the word comes only after the
  whole word was written. -/
  word : r = .word o → m.store.root? r = none → ∀ b, Seen m n b → b.place.root = r →
    b.kind ≠ .read → (b.kind = .write ∧ b.place.path = []) ∨
    (b.kind = .consume ∧ life n o = some false)

/-- A step's change to an object's record and a tracked root, and the machine
it leaves valid for that root. -/
structure ChangeAny [Code C P] (c : C) (o : ObjId) (r : Root)
    (m n : Machine P) (s : StrandId) : Prop extends ChangeBody c o r m n s where
  valid : ValidAny o r n

/-- A step's change to an object's frozen root or word, and the machine it
leaves valid for that root. -/
structure Change [Code C P] (c : C) (o : ObjId) (r : Root)
    (m n : Machine P) (s : StrandId) : Prop extends ChangeBody c o r m n s where
  valid : Valid o r n

theorem ChangeAny.narrow [Code C P] {c : C} (ch : ChangeAny c o r m n s)
    (target : Target o r) : Change c o r m n s :=
  ⟨ch.toChangeBody, ⟨ch.valid, target⟩⟩

def StepLaw [Code C P] (c : C) :=
  ∀ {env : Env} {m n : Machine P} {s : StrandId} {o : ObjId} {r : Root},
    Valid o r m → stepBy c env m s = some n → Change c o r m n s

/-! ## Operations on the store and trace -/

theorem Target.binding (h : Target o r) (act : ActId) (name : String) :
    r ≠ .binding act name := by
  rcases h with rfl | rfl <;> simp

theorem Target.identity {k : ObjKind} {x : ObjId} (h : Target o r)
    (eq : r = k.root x) : o = x := by
  subst r
  cases k <;> simp [Target, ObjKind.root] at h <;> exact h.symm

theorem Target.ofObject {i : ObjId} (h : Target o r)
    (eq : r = .frozen i ∨ r = .word i) : o = i := by
  rcases eq with eq | eq
  · exact h.identity (k := .frozen) eq
  · exact h.identity (k := .word) eq

theorem Target.other {a : Access} {hs : List ObjId} (h : Target o r)
    (ok : a.admitted hs = true) (write : a.kind ≠ .read) (plain : a.claim = false) :
    r ≠ a.place.root := by
  rintro rfl
  rcases h with root | root <;> simp [Access.admitted, root, write, plain] at ok

/-- A frozen root or a word is no state: nothing is admitted at it by an
object held. -/
theorem Target.away {hs : List ObjId} (h : Target o r) : Away r hs := by
  rintro x rfl
  rcases h with h | h <;> cases h

theorem RootTarget.binding (h : RootTarget o r) (act : ActId) (name : String) :
    r ≠ .binding act name := by
  rcases h with h | rfl
  · exact Target.binding h act name
  · simp

theorem RootTarget.identity {k : ObjKind} {x : ObjId} (h : RootTarget o r)
    (eq : r = k.root x) : o = x := by
  subst r
  cases k <;> simp [RootTarget, Target, ObjKind.root] at h <;> exact h.symm

/-- A shared object's state admits an access only under an object held. -/
private theorem admittedState {a : Access} {hs : List ObjId} {x : ObjId}
    (root : a.place.root = .state x) (ok : a.admitted hs = true) : x ∈ hs := by
  simp [Access.admitted, root] at ok
  simpa using ok

theorem RootTarget.other {a : Access} {hs : List ObjId} (h : RootTarget o r)
    (away : Away r hs) (ok : a.admitted hs = true) (write : a.kind ≠ .read)
    (plain : a.claim = false) : r ≠ a.place.root := by
  rcases h with h | root
  · exact Target.other h ok write plain
  · rintro rfl
    exact away o root (admittedState root ok)

/-- The strands' writes are admitted only under objects they hold. -/
theorem Away.write {reach : StrandReach} (h : Away r reach.holding) :
    Away r reach.writeHolding := by
  intro x hx mem
  unfold StrandReach.writeHolding at mem
  split at mem
  · simp at mem
  · exact h x hx (List.mem_of_mem_take mem)

private theorem putOther {p : Place} {w : Option Held} {a b : Store}
    (put : a.put p w = some b) (ne : r ≠ p.root) : b.root? r = a.root? r := by
  unfold Store.put at put
  split at put
  · cases put
    exact Store.root?_setRoot_other _ _ ne
  · split at put <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some put
      exact Store.root?_setRoot_other _ _ ne

theorem dropRoot (h : RootTarget o r) (a : Store) (act : ActId) :
    (a.dropActivation act).root? r = a.root? r := by
  unfold Store.dropActivation Store.root?
  simp only
  congr 1
  apply own_find?_filter_of_keeps
  intro x hx
  rw [beq_iff_eq.mp hx]
  rcases h with (rfl | rfl) | rfl <;> rfl

private theorem dropRoots (h : RootTarget o r) (a : Store) (acts : List ActId) :
    (acts.foldl Store.dropActivation a).root? r = a.root? r := by
  induction acts generalizing a with
  | nil => rfl
  | cons act rest ih => exact (ih _).trans (dropRoot h a act)

theorem bindRoot (h : RootTarget o r) (a : Store) (act : ActId) (args : List (String × Held)) :
    (bindArgs a act args).root? r = a.root? r := by
  suffices ∀ b : Store,
      (args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) b).root? r =
        b.root? r from this (a.beginActivation act)
  induction args with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons, ih]
    exact Store.root?_setRoot_other _ _ (h.binding _ _)

private theorem lifeUpdate {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (q : ObjId) :
    life (m.setObj x v) q = if q = x then some v.live else life m q := by
  have h : (m.setObj x v).obj? q =
      (m.obj? q).map (fun w => if q = x then v else w) :=
    ReleaseTrace.lookup_set m.objects x q v
  unfold life
  rw [h]
  by_cases eq : q = x
  · subst q
    simp [lookup]
  · simp [eq]

private theorem sameLife {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (same : v.live = ob.live) (q : ObjId) :
    life (m.setObj x v) q = life m q := by
  rw [lifeUpdate lookup]
  split
  · subst q
    simp [life, lookup, same]
  · rfl

private theorem countsSet (m : Machine P) (x : StrandId) (c : Counts) (z : StrandId) :
    (m.setCounts x c).counts z = if z = x then c else m.counts z := by
  by_cases eq : z = x
  · subst z
    simp [Machine.counts, Machine.setCounts]
  · have kept := own_find?_filter_of_keeps (fun e : StrandId × Counts => e.1 != x)
      (fun e => e.1 == z) (fun e he => by simp [beq_iff_eq.mp he, eq])
      m.origins
    simp [Machine.counts, Machine.setCounts, eq, Ne.symm eq, kept]

/-- The event is no plain or claiming write to the root, and no consumption of
it unless `L`, the object is dead. -/
def NoWrite (L : Prop) (r : Root) (k : EvKind) : Prop :=
  ∀ a : Access, k = .access a → a.place.root = r → a.kind ≠ .write ∧ (a.kind = .consume → L)

/-- The event is no write to the root other than the write of its whole value
that creates the object, and no consumption of it unless `L`. -/
def Creates (L : Prop) (r : Root) (k : EvKind) : Prop :=
  ∀ a : Access, k = .access a → a.place.root = r →
    a.kind = .read ∨ (a.kind = .write ∧ a.place.path = []) ∨ (a.kind = .consume ∧ L)

theorem NoWrite.mono {L' : Prop} {k : EvKind} (h : L → L') (n : NoWrite L r k) :
    NoWrite L' r k := fun a ha hr => ⟨(n a ha hr).1, fun c => h ((n a ha hr).2 c)⟩

theorem Creates.mono {L' : Prop} {k : EvKind} (h : L → L') (n : Creates L r k) :
    Creates L' r k := by
  intro a ha hr
  rcases n a ha hr with c | c | ⟨c, l⟩
  · exact .inl c
  · exact .inr (.inl c)
  · exact .inr (.inr ⟨c, h l⟩)

theorem Creates.of {k : EvKind} (n : NoWrite L r k) : Creates L r k := by
  intro a ha hr
  obtain ⟨no, cons⟩ := n a ha hr
  cases hk : a.kind with
  | read => exact .inl rfl
  | write => exact (no hk).elim
  | consume => exact .inr (.inr ⟨rfl, cons hk⟩)

private theorem lifeDead (eq : life n o = life m o) : life m o = some false → life n o = some false :=
  fun h => eq.trans h

private theorem lifeBack (eq : life n o = life m o) : life n o = some false → life m o = some false :=
  fun h => eq.symm.trans h

/-- The trace keeps its old events, and has no further plain or claiming
write to this root; a consumption of it only where `L`. -/
def Log (L : Prop) (r : Root) (m n : Machine P) : Prop :=
  ∃ es, n.trace.toList = m.trace.toList ++ es ∧ ∀ e ∈ es, NoWrite L r e.kind

theorem Log.refl (m : Machine P) : Log L r m m :=
  ⟨[], by simp, by simp⟩

theorem Log.mono {L' : Prop} (h : L → L') (a : Log L r m n) : Log L' r m n := by
  obtain ⟨es, eq, safe⟩ := a
  exact ⟨es, eq, fun e he => (safe e he).mono h⟩

theorem Log.trans (a : Log L r m n) (b : Log L r n v) : Log L r m v := by
  obtain ⟨xs, ex, hx⟩ := a
  obtain ⟨ys, ey, hy⟩ := b
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], ?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (hx e) (hy e)

theorem Log.keeps (a : Log L r m n) {e : Event} (h : e ∈ m.trace.toList) :
    e ∈ n.trace.toList := by
  obtain ⟨es, eq, _⟩ := a
  rw [eq]
  exact List.mem_append_left _ h

theorem Log.emit (s : StrandId) {ks : List EvKind} (safe : ∀ k ∈ ks, NoWrite L r k) :
    Log L r m (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => (⟨s, k, m.originOf s, false⟩ : Event)), by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact safe _ hk
  · exact .refl _

private theorem noWriteAt {a : Access} (ne : r ≠ a.place.root) :
    NoWrite L r (.access a) := by
  intro b eq root
  cases eq
  exact (ne root.symm).elim

private theorem noBindings (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, NoWrite L r k := by
  intro k hk
  obtain ⟨⟨name, h⟩, _, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := rel_map_some eq
  intro _ he
  cases he

private theorem noEnds (a : Machine P) (act : ActId) :
    ∀ k ∈ activationEnd a act, NoWrite L r k := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  simp [NoWrite]

/-- Changes that preserve the observation of a single root, including
frame changes and steps affecting the count of outstanding handles. -/
structure Quiet (o : ObjId) (r : Root) (m n : Machine P) : Prop where
  root : n.store.root? r = m.store.root? r
  live : life n o = life m o
  count : (n.counts o.1).creations = (m.counts o.1).creations
  record : n.record = m.record
  log : Log (life m o = some false) r m n
  members : ∀ z ∈ m.members, z ∈ n.members
  threads : ∀ t ∈ n.strands, t ∈ m.strands ∨ Thread r (life n o) t

theorem Quiet.refl (m : Machine P) : Quiet o r m m :=
  ⟨rfl, rfl, rfl, rfl, .refl _, fun _ h => h, fun _ h => .inl h⟩

theorem Quiet.noteLaunch (x : StrandId) (site : Nat) (pt : P) :
    Quiet o r m (m.noteLaunch x site pt) :=
  ⟨rfl, rfl, rfl, rfl, .refl _, fun _ h => h, fun _ h => .inl h⟩

theorem Quiet.trans (a : Quiet o r m n) (b : Quiet o r n v) : Quiet o r m v := by
  refine ⟨b.root.trans a.root, b.live.trans a.live, b.count.trans a.count,
    b.record.trans a.record, a.log.trans (b.log.mono (lifeBack a.live)),
    fun z hz => b.members z (a.members z hz), ?_⟩
  intro t ht
  rcases b.threads t ht with prev | new
  · rw [b.live]
    exact a.threads t prev
  · exact .inr new

theorem Quiet.validAny (h : Quiet o r m n) (good : ValidAny o r m) : ValidAny o r n := by
  refine ⟨good.root, h.record.trans good.records, ?_, ?_, ?_, ?_⟩
  · rw [h.count, h.live]
    exact good.bound
  · rw [h.live]
    intro present
    obtain ⟨e, he, eq⟩ := good.creation present
    exact ⟨e, h.log.keeps he, eq⟩
  · intro t ht
    rcases h.threads t ht with old | new
    · rw [h.live]
      exact good.threads t old
    · exact new
  · intro absent
    rw [h.count]
    exact good.unborn (h.live.symm.trans absent)

theorem Quiet.valid (h : Quiet o r m n) (good : Valid o r m) : Valid o r n :=
  ⟨h.validAny good.toValidAny, good.target⟩

theorem Quiet.emit (s : StrandId) {ks : List EvKind}
    (safe : ∀ k ∈ ks, NoWrite (life m o = some false) r k) :
    Quiet o r m (m.emit s ks) := by
  have log := Log.emit (m := m) s safe
  unfold Machine.emit at log ⊢
  split <;> rename_i test
  · rw [ite_eq_left test] at log
    exact ⟨rfl, rfl, rfl, rfl, log, fun _ h => h, fun _ h => .inl h⟩
  · rw [ite_eq_right test] at log
    exact ⟨rfl, rfl, rfl, rfl, log, fun _ h => h, fun _ h => .inl h⟩

theorem Quiet.store (b : Store) (eq : b.root? r = m.store.root? r) :
    Quiet o r m {m with store := b} :=
  ⟨eq, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ h => h, fun _ h => .inl h⟩

theorem Quiet.dropActivations (target : RootTarget o r) (acts : List ActId) :
    Quiet o r m (m.dropActivations acts) :=
  ⟨dropRoots target m.store acts, rfl, rfl, rfl, ⟨[], by simp [Machine.dropActivations], by simp⟩,
    fun _ h => h, fun _ h => .inl h⟩

theorem Quiet.update {x : ObjId} {ob : Obj} (lookup : m.obj? x = some ob)
    (v : Obj) (same : v.live = ob.live) : Quiet o r m (m.setObj x v) :=
  ⟨rfl, sameLife lookup v same o, rfl, rfl, ⟨[], by simp [Machine.setObj], by simp⟩,
    fun _ h => h, fun _ h => .inl h⟩

/-- A control takes its new counters from the state before it writes
its result or emits events. Only creation advances the object index. -/
theorem Quiet.counts (q : Quiet o r m n) (x : StrandId) (c : Counts)
    (same : c.creations = (m.counts x).creations) : Quiet o r m (n.setCounts x c) := by
  refine ⟨q.root, q.live, ?_, q.record, q.log, q.members, q.threads⟩
  rw [countsSet]
  split
  · rename_i eq
    rw [eq]
    exact same
  · exact q.count

theorem Quiet.strand (t : Strand P) (good : Thread r (life m o) t) :
    Quiet o r m (m.setStrand t) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨[], by simp [Machine.setStrand], by simp⟩,
    fun _ h => h, ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  split
  · exact .inr good
  · exact .inl hu

theorem Quiet.write {hs : List ObjId} {p : Place} {w : Held}
    (target : RootTarget o r) (away : Away r hs) (h : lifecycleWrite m s hs p w = .ok n) :
    Quiet o r m n := by
  simp only [lifecycleWrite] at h
  split at h <;> try contradiction
  rename_i store ok put
  cases h
  have ne : r ≠ p.root := target.other away (Bool.and_eq_true_iff.mp ok).2
    (by simp) rfl
  apply (Quiet.store store (putOther put ne)).trans
  apply Quiet.emit
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [NoWrite, RowEvent.toEvKind, Ne.symm ne]

theorem Quiet.writes {hs : List ObjId} {ps : List (Place × Held)}
    (target : RootTarget o r) (away : Away r hs) (h : writePairs m s hs ps = .ok n) :
    Quiet o r m n := by
  induction ps generalizing m with
  | nil => simp only [writePairs] at h; cases h; exact .refl _
  | cons pair ps ih =>
    rcases pair with ⟨p, w⟩
    simp only [writePairs] at h
    split at h <;> try contradiction
    rename_i u write
    exact (Quiet.write target away write).trans (ih h)

theorem Quiet.share {hs : List ObjId} {x : ObjId} {dest : Place}
    (target : RootTarget o r) (away : Away r hs) (h : Kernel.share m s hs x dest = .ok n) :
    Quiet o r m n := by
  unfold Kernel.share at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  exact (Quiet.update ho {ob with handles := ob.handles + 1} rfl).trans
    ((Quiet.emit s (ks := [.share x]) (by simp [NoWrite])).trans (Quiet.write target away h))

theorem Quiet.beginAtomic {x : ObjId} (h : beginStatement m s x = .ok n) :
    Quiet o r m n := by
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  cases h
  exact (Quiet.update ho {ob with handles := ob.handles + 1} rfl).trans
    (Quiet.emit s (by simp [NoWrite]))

theorem Quiet.beginAll {xs : List ObjId} (h : beginStatements m s xs = .ok n) : Quiet o r m n :=
  beginStatements_keeps (R := fun u => Quiet o r m u) (fun _ kept one => kept.trans (Quiet.beginAtomic one))
    (.refl m) h

def Queue (r : Root) (l : Option Bool) (ps : List Pending) :=
  ∀ p ∈ ps, Owed r l p

theorem Queue.append {l : Option Bool} {as bs : List Pending}
    (a : Queue r l as) (b : Queue r l bs) : Queue r l (as ++ bs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)

private theorem endOne {x : ObjId} {dest : Option Place} {ps : List Pending}
    (receive : ∀ p ∈ dest, r ≠ p.root) (h : endHandle m s x dest = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  simp only [endHandle] at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  have keep : Quiet o r m
      ((m.setObj x { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s [.handleEnd x]) :=
    (Quiet.update ho { ob with handles := ob.handles - 1, ended := ob.ended + 1 } rfl).trans
      (Quiet.emit s (ks := [.handleEnd x]) (by simp [NoWrite]))
  split at h <;> cases h
  · refine ⟨keep, ?_⟩
    intro l p hp
    simp only [List.mem_singleton] at hp
    subst p
    change ∀ p ∈ (if ob.kind == .shared then dest else none), r ≠ p.root
    split
    · exact receive
    · simp
  · exact ⟨keep, by simp [Queue]⟩

private theorem endMany {xs : List ObjId} {ps : List Pending}
    (h : endHandles m s xs = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  induction xs generalizing m ps with
  | nil =>
    simp only [endHandles, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Queue]⟩
  | cons x xs ih =>
    rw [endHandles] at h
    split at h <;> try contradiction
    rename_i u a ha
    split at h <;> try contradiction
    rename_i v b hb
    cases h
    obtain ⟨keep, qa⟩ := endOne (o := o) (r := r) (by simp) ha
    obtain ⟨rest, qb⟩ := ih hb
    exact ⟨keep.trans rest, fun l => (qa l).append (qb l)⟩

private theorem endAtomic {xs : List ObjId} {ps : List Pending}
    (h : completeStatement m s xs = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  induction xs generalizing m ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl _, by simp [Queue]⟩
  | cons x xs ih =>
    rw [completeStatement] at h
    split at h <;> try contradiction
    rename_i u a ha
    split at h <;> try contradiction
    rename_i v b hb
    cases h
    obtain ⟨keep, qa⟩ := endOne (o := o) (r := r) (by simp) ha
    obtain ⟨rest, qb⟩ := ih hb
    exact ⟨(Quiet.emit s (by simp [NoWrite])).trans (keep.trans rest),
      fun l => (qa l).append (qb l)⟩

private theorem closed {handle dest : Place} {hs : List ObjId} {ps : List Pending}
    (target : RootTarget o r) (away : Away r hs) (h : close m s hs handle dest = .ok (n, ps)) :
    Quiet o r m n ∧ ∀ l, Queue r l ps := by
  simp only [close] at h
  split at h <;> try contradiction
  rename_i x store ok adm get put
  have handleNe : r ≠ handle.root :=
    target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl
  have destNe : r ≠ dest.root := target.other away adm (by simp) rfl
  obtain ⟨keep, owed⟩ := endOne (o := o) (r := r) (by simpa using destNe) h
  exact ⟨(Quiet.store store (putOther put handleNe)).trans
    ((Quiet.emit s (by simp [NoWrite, Ne.symm handleNe])).trans keep), owed⟩

theorem Quiet.reduce {reach : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell} (target : RootTarget o r) (away : Away r reach.writeHolding)
    (h : reduceCells m s reach acts i cells = .ok n) : Quiet o r m n := by
  refine reduceCells_keeps (R := Quiet o r m) h (fun ks reads => Quiet.emit s ?_) (fun a b x _ before hu => ?_)
  · intro k hk
    obtain ⟨_, _, _, rfl⟩ := reads k hk
    simp [NoWrite]
  · refine before.trans ?_
    have copies : ∀ L : Prop, ∀ k ∈ acts.map
        (fun a => EvKind.access {kind := .read, place := x.copy a}), NoWrite L r k := by
      intro L k hk
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
      simp [NoWrite]
    simp only [reduceCell] at hu
    split at hu
    · split at hu <;> try contradiction
      split at hu <;> try contradiction
      refine Quiet.trans (Quiet.emit s ?_) (Quiet.write target away hu)
      intro k hk
      rcases List.mem_cons.mp hk with rfl | rest
      · simp [NoWrite]
      · exact copies _ k rest
    · split at hu
      · exact (Quiet.emit s (copies _)).trans (Quiet.write target away hu)
      · cases hu
        exact Quiet.emit s (copies _)

theorem Quiet.results {reach : StrandReach} {ids : List StrandId}
    (target : RootTarget o r) (away : Away r reach.writeHolding)
    (h : joinResults m s reach ids = .ok n) : Quiet o r m n := by
  induction ids generalizing m with
  | nil => simp only [joinResults, Except.ok.injEq] at h; subst n; exact .refl _
  | cons id rest ih =>
    rw [joinResults] at h
    split at h <;> try exact ih h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i u hu
      exact (Quiet.write target away hu).trans (ih h)
    · exact ih h

theorem Quiet.member (target : RootTarget o r) (id : StrandId) (key : MemberKey)
    (act : ActId) (args : List (String × Held)) (added : List (Strand P))
    (good : ∀ t ∈ added, Thread r (life m o) t) :
    Quiet o r m {m with
      store := bindArgs m.store act args, strands := m.strands ++ added,
      members := m.members ++ [(id, key)]} := by
  refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp, by simp⟩,
    fun _ h => List.mem_append_left _ h, ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with old | fresh
  · exact .inl old
  · exact .inr (good t fresh)

private theorem starts (target : RootTarget o r) (s x : StrandId) (site : Nat) (cells : List Cell)
    (reach : StrandReach) (away : Away r reach.holding) (i : Nat)
    (entries : List (P × List (String × Held))) :
    Quiet o r m (startMembers m s x site cells reach i entries).1 := by
  induction entries generalizing m i with
  | nil => exact .refl _
  | cons pair more ih =>
    obtain ⟨entry, args⟩ := pair
    simp only [startMembers]
    refine Quiet.trans ?_ (ih (i + 1))
    refine Quiet.trans ?_ (Quiet.emit s ?_)
    · refine Quiet.counts ?_ x _ rfl
      refine Quiet.member target _ _ _ _ _ ?_
      intro t ht
      have same := List.mem_singleton.mp ht
      subst same
      exact ⟨by simp [Frames], by simp, ⟨fun z hz _ => ⟨by simp, away z hz, rfl⟩, by simp⟩⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | bind
      · simp [NoWrite]
      · exact noBindings _ _ k bind

private theorem inOrder (target : RootTarget o r) (x : StrandId) (site i : Nat)
    (entries : List (P × List (String × Held))) (pre : s <+: x) :
    Quiet o r m (inOrderMembers m x site i entries).1 ∧
    Frames s (inOrderMembers m x site i entries).2 := by
  induction entries generalizing m i with
  | nil => exact ⟨.refl _, by simp [inOrderMembers, Frames]⟩
  | cons pair more ih =>
    obtain ⟨entry, args⟩ := pair
    let child := x ++ [(m.counts x).started]
    let key : MemberKey := {origin := x, site, index := i, taken := false}
    let u := ({m with
      store := bindArgs m.store (child, 0) args,
      members := m.members ++ [(child, key)]} : Machine P)
    have first : Quiet o r m u := by
      refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp [u], by simp⟩,
        fun _ h => List.mem_append_left _ h, fun _ h => .inl h⟩
    let c := {m.counts x with started := (m.counts x).started + 1}
    obtain ⟨tail, frames⟩ := ih (m := u.setCounts x c) (i + 1)
    simp only [inOrderMembers]
    refine ⟨(first.counts x c rfl).trans tail, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | prev
    · obtain ⟨suffix, he⟩ := pre
      exact ⟨suffix ++ [(m.counts x).started], by rw [← List.append_assoc, he]⟩
    · exact frames f prev

theorem Quiet.child (target : RootTarget o r) (act : ActId)
    (args : List (String × Held)) (t : Strand P) (good : Thread r (life m o) t) :
    Quiet o r m {m with store := bindArgs m.store act args, strands := m.strands ++ [t]} := by
  refine ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp, by simp⟩,
    fun _ h => h, ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with old | added
  · exact .inl old
  · rw [List.mem_singleton.mp added]
    exact .inr good

/-- Only a claim can change the protected root during a row. The
accumulator in execRow retains the access also when the row continues. -/
private theorem rowChanges (target : RootTarget o r) (reach : StrandReach)
    (away : Away r reach.writeHolding) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl) (diff : a.root? r ≠ b.root? r) :
    r = .word o ∧ ∃ x ∈ RowEvent.accesses evs, x.place.root = r ∧ x.kind = .write := by
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish => simp only [execRow, RowResult.ok.injEq] at run; exact (diff (by rw [run.1])).elim
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ run diff
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have eq := putOther put (target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    exact ih _ run (fun same => diff (eq.symm.trans same))
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have eq := putOther put (target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    exact ih run (fun same => diff (eq.symm.trans same))
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok _
    split at run
    · exact ih _ run diff
    · split at run <;> try contradiction
      rename_i store put
      by_cases atRoot : r = (p.redirectBy reach.redirect).root
      · have word : r = .word o := by
          rcases target with (frozen | word) | state
          · simp [Access.defined, Access.admitted, ← atRoot, frozen] at ok
          · exact word
          · exact (away o state (admittedState (x := o) (atRoot.symm.trans state)
              (Bool.and_eq_true_iff.mp ok).2)).elim
        obtain ⟨more, eq⟩ := own_execRow_extends reach (k old) _ _ _ _ _ run
        refine ⟨word, ⟨.write, p.redirectBy reach.redirect, true, false, []⟩, ?_, atRoot.symm, rfl⟩
        rw [eq]
        simp [RowEvent.accesses]
      · exact ih _ run (fun eq => diff ((putOther put atRoot).symm.trans eq))

/-- A place under a root that holds nothing holds no value. -/
private theorem getNone {s : Store} {p : Place} (h : s.root? p.root = none) : s.get? p = none := by
  unfold Store.get?
  rw [h]
  cases p.path <;> rfl

/-- A row whose store holds nothing at an object's root leaves it holding nothing: no
row writes or consumes a frozen root or a word without a claim, and a claim
needs a value there. -/
private theorem rowEmpty (target : RootTarget o r) (reach : StrandReach)
    (away : Away r reach.writeHolding) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl) (empty : a.root? r = none) :
    b.root? r = none := by
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.1]
    exact empty
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ run empty
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have eq := putOther put (target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    exact ih _ run (eq.trans empty)
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have eq := putOther put (target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl)
    exact ih run (eq.trans empty)
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok get
    split at run
    · exact ih _ run empty
    · split at run <;> try contradiction
      rename_i store put
      have atRoot : r ≠ (p.redirectBy reach.redirect).root := by
        intro same
        have held : a.get? (p.redirectBy reach.redirect) = some old := get
        have hn : a.get? (p.redirectBy reach.redirect) = none :=
          getNone (by rw [← same]; exact empty)
        rw [hn] at held
        cases held
      exact ih _ run ((putOther put atRoot).trans empty)

private theorem accesses_append (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp [RowEvent.accesses, List.filterMap_append]

private theorem accesses_ofWrite (a : Access) (p : Place) (v : Held) :
    RowEvent.accesses (RowEvent.ofWrite a p v) = [a] := by
  unfold RowEvent.ofWrite
  split <;> simp [RowEvent.accesses]

/-- The accesses a row records so far read the root `r` only, until the next
record `new`, whose single access reads it too if it names it. -/
private theorem rowAcc {acc new : List RowEvent} {a : Access}
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root = r → x.kind = .read)
    (news : RowEvent.accesses new = [a]) (here : a.place.root = r → a.kind = .read) :
    ∀ x ∈ RowEvent.accesses (acc ++ new), x.place.root = r → x.kind = .read := by
  intro x hx hr
  rw [accesses_append, news] at hx
  rcases List.mem_append.mp hx with old | fresh
  · exact prior x old hr
  · have same : x = a := List.mem_singleton.mp fresh
    subst same
    exact here hr

/-- No row writes or consumes the frozen root of an object: its accesses at it
are reads, because the root admits only reads. -/
private theorem rowReads (fr : r = .frozen o) (reach : StrandReach) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl)
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root = r → x.kind = .read) :
    ∀ x ∈ RowEvent.accesses evs, x.place.root = r → x.kind = .read := by
  have target : Target o r := Or.inl fr
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.2.1]
    exact prior
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    exact ih _ run (rowAcc prior rfl (fun _ => rfl))
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have ne := target.other (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl
    exact ih _ run (rowAcc prior rfl (fun hr => (ne hr.symm).elim))
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have ne := target.other (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl
    exact ih run (rowAcc prior (accesses_ofWrite _ _ _) (fun hr => (ne hr.symm).elim))
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok get
    have no : (p.redirectBy reach.redirect).root ≠ r := by
      intro hr'
      simp [Access.defined, Access.admitted, hr', fr] at ok
    split at run
    · exact ih _ run (rowAcc prior rfl (fun hr => (no hr).elim))
    · split at run <;> try contradiction
      rename_i store put
      exact ih _ run (rowAcc prior rfl (fun hr => (no hr).elim))

/-- The accesses a row records so far name no place under the root `r`, nor does the
next record `new`, whose single access names none if it is `a`. -/
private theorem rowAccNone {acc new : List RowEvent} {a : Access}
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root ≠ r)
    (news : RowEvent.accesses new = [a]) (here : a.place.root ≠ r) :
    ∀ x ∈ RowEvent.accesses (acc ++ new), x.place.root ≠ r := by
  intro x hx
  rw [accesses_append, news] at hx
  rcases List.mem_append.mp hx with old | fresh
  · exact prior x old
  · have same : x = a := List.mem_singleton.mp fresh
    subst same
    exact here

/-- A row whose store holds nothing at an object's root makes no access at it: a read, a
consumption and a claim need a value there, and a plain write is not admitted. -/
theorem rowNone (target : RootTarget o r) (reach : StrandReach)
    (away : Away r reach.writeHolding) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl) (empty : a.root? r = none)
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root ≠ r) :
    ∀ x ∈ RowEvent.accesses evs, x.place.root ≠ r := by
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.2.1]
    exact prior
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h ok get
    have no : (p.redirectBy reach.redirect).root ≠ r := by
      intro same
      have held : a.get? (p.redirectBy reach.redirect) = some h := get
      have hn : a.get? (p.redirectBy reach.redirect) = none :=
        getNone (by rw [same]; exact empty)
      rw [hn] at held
      cases held
    exact ih _ run empty (rowAccNone prior rfl no)
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    have ne := target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl
    exact ih _ run ((putOther put ne).trans empty) (rowAccNone prior rfl (fun hr => ne hr.symm))
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    have ne := target.other away (Bool.and_eq_true_iff.mp ok).2 (by simp) rfl
    exact ih run ((putOther put ne).trans empty)
      (rowAccNone prior (accesses_ofWrite _ _ _) (fun hr => ne hr.symm))
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok get
    have atRoot : r ≠ (p.redirectBy reach.redirect).root := by
      intro same
      have held : a.get? (p.redirectBy reach.redirect) = some old := get
      have hn : a.get? (p.redirectBy reach.redirect) = none :=
        getNone (by rw [← same]; exact empty)
      rw [hn] at held
      cases held
    have no : (p.redirectBy reach.redirect).root ≠ r := fun hr => atRoot hr.symm
    split at run
    · exact ih _ run empty (rowAccNone prior rfl no)
    · split at run <;> try contradiction
      rename_i store put
      exact ih _ run ((putOther put atRoot).trans empty) (rowAccNone prior rfl no)

/-- The accesses a row records so far, at a word, are shared effects, as is the next
record `new`'s single access `a` where it names the word. -/
private theorem rowAccShared {acc new : List RowEvent} {a : Access}
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root = .word o → x.shared = true)
    (news : RowEvent.accesses new = [a]) (here : a.place.root = .word o → a.shared = true) :
    ∀ x ∈ RowEvent.accesses (acc ++ new), x.place.root = .word o → x.shared = true := by
  intro x hx
  rw [accesses_append, news] at hx
  rcases List.mem_append.mp hx with old | fresh
  · exact prior x old
  · have same : x = a := List.mem_singleton.mp fresh
    subst same
    exact here

/-- A row's access at a word is a read or a claim, a shared effect: a plain write or a
consumption is not admitted at a word. -/
private theorem rowShared (reach : StrandReach) (row : Row P)
    {a b : Store} {acc evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row a acc = .ok b evs ctl)
    (prior : ∀ x ∈ RowEvent.accesses acc, x.place.root = .word o → x.shared = true) :
    ∀ x ∈ RowEvent.accesses evs, x.place.root = .word o → x.shared = true := by
  induction row generalizing a acc with
  | outside => simp [execRow] at run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.2.1]
    exact prior
  | read p k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    refine ih _ run (rowAccShared prior rfl (fun hr => ?_))
    have h : (p.redirectBy reach.redirect).root = .word o := hr
    simp [Access.shared, h]
  | consume p k mark ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i h store ok _ put
    refine ih _ run (rowAccShared prior rfl (fun hr => ?_))
    have h' : (p.redirectBy reach.redirect).root = .word o := hr
    have adm := (Bool.and_eq_true_iff.mp ok).2
    simp [Access.admitted, h'] at adm
  | write p w next ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i store ok put
    refine ih run (rowAccShared prior (accesses_ofWrite _ _ _) (fun hr => ?_))
    have h' : (p.redirectBy reach.redirect).root = .word o := hr
    have adm := (Bool.and_eq_true_iff.mp ok).2
    simp [Access.admitted, h'] at adm
  | claim p update k ih =>
    rw [execRow] at run
    split at run <;> try contradiction
    rename_i old ok get
    have shared : (p.redirectBy reach.redirect).root = .word o →
        ({ kind := .write, place := p.redirectBy reach.redirect, claim := true } : Access).shared =
          true := by
      intro h
      simp [Access.shared, h]
    split at run
    · exact ih _ run (rowAccShared prior rfl shared)
    · split at run <;> try contradiction
      rename_i store put
      exact ih _ run (rowAccShared prior rfl shared)

/-- A row that uses a word made an access at it that is a read or a claim, a shared effect of
the step. -/
theorem RowUse.shared [Code C P] {c : C} {s : StrandId} {o : ObjId}
    (h : RowUse c m n s (.word o)) :
    ∃ a, Seen m n a ∧ a.place.root = .word o ∧ a.shared = true := by
  obtain ⟨t, f, fs, store, evs, ctl, a, lookup, run, pending, frames, row, access, root, seen⟩ := h
  exact ⟨(rowStamp c m store t f fs ctl).access a, seen a access, root,
    rowShared _ _ row (by intro x hx; simp [RowEvent.accesses] at hx) a access root⟩

private theorem noted (accs : List Access) :
    Quiet o r m (m.noteClaims accs) ∧ (m.noteClaims accs).trace = m.trace ∧
    (m.noteClaims accs).strands = m.strands ∧ (m.noteClaims accs).origins = m.origins := by
  induction accs generalizing m with
  | nil => exact ⟨.refl _, rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [Machine.noteClaims, List.foldl_cons] at ih ⊢
    split
    · split
      · rename_i ob ho
        suffices ∀ x, m.obj? x = some ob →
            let u := m.setObj x {ob with claims := ob.claims + 1}
            Quiet o r m (u.noteClaims rest) ∧ (u.noteClaims rest).trace = m.trace ∧
            (u.noteClaims rest).strands = m.strands ∧ (u.noteClaims rest).origins = m.origins from
          this _ ho
        intro x lookup
        obtain ⟨keep, eq⟩ := ih (m := m.setObj x {ob with claims := ob.claims + 1})
        exact ⟨(Quiet.update lookup {ob with claims := ob.claims + 1} rfl).trans keep, eq⟩
      · exact ih
    · exact ih


/-! ## Creation and cleanup

A control or a pending step can change the protected root only at
creation or when it is dead. Record the trace extension so a row's
earlier reads remain available after its control executes. -/

def nextId (m : Machine P) (x : StrandId) : ObjId := (x, (m.counts x).creations)

structure Action (o : ObjId) (r : Root) (x : StrandId) (m n : Machine P) : Prop where
  valid : ValidAny o r n
  stays : life m o ≠ none → life n o ≠ none
  dead : life m o = some false → life n o = some false
  born : life m o = none → life n o ≠ none → o.1 = x
  changed : m.store.root? r ≠ n.store.root? r →
    (life m o = none ∧ o.1 = x) ∨ life n o = some false
  tail : ∃ es, n.trace.toList = m.trace.toList ++ es ∧
    ((o = nextId m x ∧ ∀ e ∈ es, Creates (life n o = some false) r e.kind) ∨
      ∀ e ∈ es, NoWrite (life n o = some false) r e.kind)
  empty : life m o = none → m.store.root? r = none → life n o = none → n.store.root? r = none
  made : life m o = none → life n o ≠ none →
    ∃ es, n.trace.toList = m.trace.toList ++ es ∧ ∃ e ∈ es, e.kind = .create o

variable {x : StrandId}

theorem Quiet.action (q : Quiet o r m n) (ok : ValidAny o r m) : Action o r x m n := by
  refine ⟨q.validAny ok, by rw [q.live]; exact id, by rw [q.live]; exact id,
    fun absent present => (present (q.live.trans absent)).elim,
    fun diff => (diff q.root.symm).elim, ?_, fun _ h2 _ => q.root.trans h2,
    fun absent present => (present (q.live.trans absent)).elim⟩
  obtain ⟨es, eq, safe⟩ := q.log
  exact ⟨es, eq, .inr fun e he => (safe e he).mono (lifeDead q.live)⟩

theorem Action.post (a : Action o r x m n) (q : Quiet o r n v) : Action o r x m v := by
  refine ⟨q.validAny a.valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q.live]; exact a.stays
  · rw [q.live]; exact a.dead
  · rw [q.live]; exact a.born
  · rw [q.live, q.root]; exact a.changed
  · obtain ⟨es, he, safe⟩ := a.tail
    obtain ⟨more, hm, safe'⟩ := q.log
    have up := lifeDead q.live
    refine ⟨es ++ more, by rw [hm, he, List.append_assoc], ?_⟩
    rcases safe with ⟨born, cr⟩ | quiet
    · left
      refine ⟨born, fun e hmem => ?_⟩
      rcases List.mem_append.mp hmem with h | h
      · exact (cr e h).mono up
      · exact Creates.of ((safe' e h).mono up)
    · right
      intro e hmem
      rcases List.mem_append.mp hmem with h | h
      · exact (quiet e h).mono up
      · exact (safe' e h).mono up
  · intro h1 h2 h3
    rw [q.root]
    exact a.empty h1 h2 (q.live.symm.trans h3)
  · intro absent present
    obtain ⟨es, he, e, mem, kind⟩ := a.made absent (fun h => present (q.live.trans h))
    obtain ⟨more, hm, _⟩ := q.log
    exact ⟨es ++ more, by rw [hm, he, List.append_assoc], e, List.mem_append_left _ mem, kind⟩

theorem Action.store (a : Action o r x m n) (store : Store)
    (allowed : store.root? r = n.store.root? r ∨ life n o = some false) :
    Action o r x m {n with store} := by
  refine ⟨⟨a.valid.root, a.valid.records, a.valid.bound, a.valid.creation, a.valid.threads,
      a.valid.unborn⟩,
    a.stays, a.dead, a.born, ?_, a.tail, ?_, a.made⟩
  · change m.store.root? r ≠ store.root? r → _
    rcases allowed with eq | dead
    · rw [eq]; exact a.changed
    · exact fun _ => .inr dead
  · intro h1 h2 h3
    change life n o = none at h3
    change store.root? r = none
    rcases allowed with eq | dead
    · rw [eq]; exact a.empty h1 h2 h3
    · rw [h3] at dead; cases dead

theorem Queue.later {l l' : Option Bool} {ps : List Pending} (q : Queue r l ps)
    (dead : l = some false → l' = some false) : Queue r l' ps := by
  intro p hp
  cases p with
  | release => exact fun eq => dead (q _ hp eq)
  | endOfLife => exact q _ hp
  | drop => trivial

theorem HeldAway.later {l l' : Option Bool} {t : Strand P} (h : HeldAway r l t)
    (back : l' = none → l = none) : HeldAway r l' t :=
  ⟨fun x hx hl => h.1 x hx (back hl), fun g hg hl => h.2 g hg (back hl)⟩

/-- A strand that keeps what it holds and reaches, and whose mode begins no
statement, is away from the state as the strand was. -/
theorem HeldAway.mode {l : Option Bool} {t t' : Strand P} (h : HeldAway r l t)
    (same : t'.attempt = t.attempt) (hold : t'.holding = t.holding) (inside : t'.within = t.within)
    (nb : ∀ x, Mode.begun x t'.mode = false) : HeldAway r l t' := by
  refine ⟨?_, fun g hg => h.2 g (same.symm.trans hg)⟩
  intro x hx hl
  obtain ⟨a, b, _⟩ := h.1 x hx hl
  exact ⟨by rw [hold]; exact a, by rw [inside]; exact b, nb x⟩

/-- A strand whose mode is an atomic statement keeps its relation to the state
as the statement goes on. -/
theorem HeldAway.atomic {l : Option Bool} {t t' : Strand P} {i : ObjId} {hd : Atomic}
    {seen seen' : List (Held × Nat)} {next next' : P} (h : HeldAway r l t)
    (mode : t.mode = .atomic i hd seen next) (hold : t'.holding = t.holding)
    (same : t'.attempt = t.attempt) (inside : t'.within = t.within) (mode' : t'.mode = .atomic i hd seen' next') :
    HeldAway r l t' := by
  refine ⟨?_, fun g hg => h.2 g (same.symm.trans hg)⟩
  intro x hx hl
  obtain ⟨a, b, c⟩ := h.1 x hx hl
  refine ⟨by rw [hold]; exact a, by rw [inside]; exact b, ?_⟩
  rw [mode] at c
  rw [mode']
  exact c

theorem Action.back (a : Action o r x m n) : life n o = none → life m o = none :=
  fun h => Classical.byContradiction fun ne => a.stays ne h

theorem RootTarget.stateEq {x : ObjId} (h : RootTarget o r) (hx : r = .state x) : x = o := by
  rcases h with h | h
  · rcases h with h | h <;> rw [h] at hx <;> cases hx
  · rw [h] at hx
    cases hx
    rfl

theorem Target.abs {l : Option Bool} (h : Target o r) : Abs r l := by
  rintro x rfl
  rcases h with h | h <;> cases h

/-- No strand holds or reaches the state of an object that has no record. -/
theorem Thread.reachAway {l : Option Bool} {t : Strand P} (good : Thread r l t)
    (abs : Abs r l) : Away r t.reach.holding := by
  intro x hx mem
  have h := good.2.2.1 x hx (abs x hx)
  unfold Strand.reach at mem
  split at mem
  · exact h.2.1 mem
  · exact h.1 mem

/-- An atomic statement begins only on an object that has a record. -/
private theorem beginStatement_ne {x z : ObjId} (h : beginStatement m s x = .ok n)
    (absent : life m z = none) : x ≠ z := by
  intro eq
  subst eq
  unfold beginStatement at h
  split at h <;> try contradiction
  rename_i ob ho
  simp [life, ho] at absent

/-- A statement begins only on objects that were created. -/
private theorem beginStatements_ne {xs : List ObjId} {z : ObjId} (h : beginStatements m s xs = .ok n)
    (absent : life m z = none) : z ∉ xs := by
  intro named
  induction xs generalizing m with
  | nil => cases named
  | cons x xs ih =>
    simp only [beginStatements] at h
    split at h
    · cases h
    · rename_i u first
      rcases List.mem_cons.mp named with rfl | later
      · exact beginStatement_ne first absent rfl
      · exact ih h ((Quiet.beginAtomic (o := z) (r := .state z) first).live.trans absent) later

private theorem retire (ok : ValidAny o r m) {i : ObjId} {ob : Obj} (found : m.obj? i = some ob) :
    Action o r x m (m.setObj i {ob with live := false}) := by
  have eq := lifeUpdate found {ob with live := false} o
  by_cases same : o = i
  · subst i
    have old : life m o ≠ none := by simp [life, found]
    have dead : life (m.setObj o {ob with live := false}) o = some false := by
      rw [eq, ite_eq_left rfl]
    refine ⟨⟨ok.root, ok.records, fun _ => ok.bound old, fun _ => ok.creation old, ?_,
        fun h => absurd (h.symm.trans dead) (by simp)⟩,
      fun _ => by rw [dead]; simp, fun _ => dead,
      fun h => (old h).elim, fun h => (h rfl).elim, ⟨[], by simp [Machine.setObj], .inr (by simp)⟩,
      fun h => (old h).elim, fun h => (old h).elim⟩
    intro t ht
    obtain ⟨fr, owed, held⟩ := ok.threads t ht
    exact ⟨fr, Queue.later owed (fun _ => dead), held.later (fun h => by rw [dead] at h; cases h)⟩
  · rw [ite_eq_right same] at eq
    have q : Quiet o r m (m.setObj i {ob with live := false}) :=
      ⟨rfl, eq, rfl, rfl, ⟨[], by simp [Machine.setObj], by simp⟩,
        fun _ h => h, fun _ h => .inl h⟩
    exact q.action ok

private theorem cleanup (ok : ValidAny o r m) {i : ObjId} {dest : Option Place} {ps : List Pending}
    (receive : ∀ p ∈ dest, r ≠ p.root) (h : endOfLife m s i dest = .ok (n, ps)) :
    Action o r x m n ∧ Queue r (life n o) ps := by
  simp only [endOfLife] at h
  split at h <;> try contradiction
  rename_i ob ho
  split at h <;> try contradiction
  let u := (m.setObj i {ob with live := false}).emit s [.endOfLife i dest.isSome]
  have q : Quiet o r (m.setObj i {ob with live := false}) u := Quiet.emit s (by simp [NoWrite])
  have first : Action o r x m u := (retire ok ho).post q
  have death : r = ob.kind.root i → life u o = some false := by
    intro root
    rw [q.live, lifeUpdate ho, ite_eq_left (ok.root.identity root)]
  cases dest with
  | none =>
    simp only at h
    split at h <;> try contradiction
    cases h
    refine ⟨first, ?_⟩
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact death
  | some p =>
    simp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i store put
    cases h
    have ne := receive p rfl
    have allowed : store.root? r = u.store.root? r ∨ life u o = some false := by
      by_cases root : r = ob.kind.root i
      · exact .inr (death root)
      · exact .inl ((putOther put ne).trans (Store.root?_setRoot_other _ _ root))
    refine ⟨(first.store store allowed).post (Quiet.emit s ?_), by simp [Queue]⟩
    simp [NoWrite, Ne.symm ne]
    exact fun h => death h.symm

private theorem released (ok : ValidAny o r m) {p : Place} {walk : Owned → List ObjId}
    {ps : List Pending} (owed : r = p.root → life m o = some false)
    (h : release walk m s p = .ok (n, ps)) : Action o r x m n ∧ ∀ l, Queue r l ps := by
  simp only [release] at h
  split at h <;> try contradiction
  rename_i held store get put
  have allowed : store.root? r = m.store.root? r ∨ life m o = some false := by
    by_cases root : r = p.root
    · exact .inr (owed root)
    · exact .inl (putOther put root)
  let u := ({m with store} : Machine P).emit s [.access {kind := .consume, place := p}]
  have first : Action o r x m u :=
    (((Quiet.refl m).action ok).store store allowed).post (Quiet.emit s (by
      intro k hk a ha hroot
      rw [List.mem_singleton] at hk
      subst hk
      cases ha
      exact ⟨by simp, fun _ => owed hroot.symm⟩))
  cases held with
  | ref | range => cases h; exact ⟨first, by simp [Queue]⟩
  | owned v =>
    obtain ⟨q, queue⟩ := endMany (o := o) (r := r) h
    refine ⟨first.post (Quiet.trans ?_ q), queue⟩
    split
    · exact .refl _
    · exact Quiet.emit s (by simp [NoWrite])

theorem Quiet.set (q : Quiet o r m n) (t : Strand P) (good : Thread r (life m o) t) :
    Quiet o r m (n.setStrand t) :=
  q.trans (.strand t (by rw [q.live]; exact good))

private theorem pending (ok : ValidAny o r m) {t : Strand P} {p : Pending} {eff : List Effect}
    (good : Thread r (life m o) t) (owed : Owed r (life m o) p)
    (h : pendingStep m t p = .next n eff) : Action o r x m n := by
  cases p with
  | release p walk =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps run
    cases h
    obtain ⟨a, q⟩ := released (x := x) ok owed run
    exact a.post (.strand _ ⟨good.1, (q _).append (Queue.later good.2.1 a.dead),
      good.2.2.later a.back⟩)
  | endOfLife i dest =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps run
    cases h
    obtain ⟨a, q⟩ := cleanup (x := x) ok owed run
    exact a.post (.strand _ ⟨good.1, q.append (Queue.later good.2.1 a.dead),
      good.2.2.later a.back⟩)
  | drop act =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    cases h
    refine Quiet.action (Quiet.set ?_ _ good) ok
    exact (Quiet.emit t.id (noEnds m act)).trans (Quiet.dropActivations ok.root [act])

theorem Quiet.setBoth (q : Quiet o r m n) (x : StrandId) (c : Counts) :
    Quiet o r (m.setCounts x c) (n.setCounts x c) := by
  refine ⟨q.root, q.live, ?_, q.record, q.log, q.members, q.threads⟩
  rw [countsSet, countsSet]
  split
  · rfl
  · exact q.count

def addObject (m : Machine P) (i : ObjId) (kind : ObjKind)
    (walk : Owned → List ObjId) (value : Owned) : Machine P :=
  {m with
    store := m.store.setRoot (kind.root i) (some (.owned value))
    objects := m.objects ++ [(i, {kind, handles := 1})]
    walks := m.walks ++ [(i, walk)]}

private theorem created (ok : ValidAny o r m) (origin : m.originOf s = x)
    {hs : List ObjId} (away : Away r hs) {kind : ObjKind} {walk : Owned → List ObjId}
    {value : Owned} {dest : Place}
    (h : create m s hs (nextId m x) kind walk value dest = .ok n) :
    Action o r x m (n.setCounts x {m.counts x with creations := (m.counts x).creations + 1}) := by
  let i := nextId m x
  let w : Access := {kind := .write, place := ⟨kind.root i, []⟩}
  let b := addObject m i kind walk value
  let u := b.emit s [.create i, .access w]
  let c := {m.counts x with creations := (m.counts x).creations + 1}
  have write : Quiet o r u n := Quiet.write ok.root away h
  refine Action.post ?_ (write.setBoth x c)
  have orig : b.originOf s = x := origin
  have recd : b.record = true := ok.records
  let es : List Event := [⟨s, .create i, x, false⟩, ⟨s, .access w, x, false⟩]
  have shape : u = { b.noteBindings [.create i, .access w] with trace := b.trace ++ es.toArray } := by
    simp [u, Machine.emit, Machine.noteBindings, recd, orig, es]
  rw [shape]
  let a := ({ b.noteBindings [.create i, .access w] with trace := b.trace ++ es.toArray }).setCounts x c
  change Action o r x m a
  have trace : a.trace.toList = m.trace.toList ++ es := by
    simp [a, Machine.setCounts, b, addObject]
  have lookup : life a o = if o = i then some true else life m o := by
    have fresh : o = i → life m o = none := by
      intro same
      apply Classical.byContradiction
      intro old
      have bad := ok.bound old
      rw [same] at bad
      exact Nat.lt_irrefl _ bad
    change life b o = _
    by_cases same : o = i
    · have absent := fresh same
      have miss : m.objects.find? (·.1 == o) = none := by
        unfold life Machine.obj? at absent
        cases hfind : m.objects.find? (·.1 == o) with
        | none => rfl
        | some pair => rw [hfind] at absent; contradiction
      simp [life, b, addObject, Machine.obj?, List.find?_append, ← same, miss]
    · simp [life, b, addObject, Machine.obj?, List.find?_append, same, Ne.symm same]
  have old : life m o ≠ none → o ≠ i := by
    intro present same
    have bad := ok.bound present
    rw [same] at bad
    exact Nat.lt_irrefl _ bad
  have unchanged : life m o ≠ none → life a o = life m o := by
    intro present
    rw [lookup, ite_eq_right (old present)]
  have dead : life m o = some false → life a o = some false := by
    intro ended
    exact (unchanged (by rw [ended]; simp)).trans ended
  have back : life a o = none → life m o = none := by
    intro absent
    by_cases same : o = i
    · rw [lookup, ite_eq_left same] at absent
      cases absent
    · rw [lookup, ite_eq_right same] at absent
      exact absent
  have count : a.counts o.1 = if o.1 = x then c else m.counts o.1 := countsSet _ _ _ _
  refine ⟨⟨ok.root, ok.records, ?_, ?_, ?_, ?_⟩, ?_, dead, ?_, ?_, ⟨es, trace, ?_⟩,
    ?_, ?_⟩
  · intro existsNow
    rw [count]
    by_cases same : o = i
    · rw [same, ite_eq_left (show i.1 = x from rfl)]
      exact Nat.lt_succ_self _
    · rw [lookup, ite_eq_right same] at existsNow
      have lt := ok.bound existsNow
      split
      · rename_i eq
        rw [eq] at lt
        exact Nat.lt_succ_of_lt lt
      · exact lt
  · intro existsNow
    rw [trace]
    by_cases same : o = i
    · subst o
      exact ⟨⟨s, .create i, x, false⟩, List.mem_append_right _ (by simp [es]), rfl, rfl⟩
    · rw [lookup, ite_eq_right same] at existsNow
      obtain ⟨e, he, eq⟩ := ok.creation existsNow
      exact ⟨e, List.mem_append_left _ he, eq⟩
  · intro t ht
    obtain ⟨fr, owed, held⟩ := ok.threads t ht
    exact ⟨fr, Queue.later owed dead, held.later back⟩
  · intro absent
    rw [count]
    by_cases same : o = i
    · rw [lookup, ite_eq_left same] at absent
      cases absent
    · rw [lookup, ite_eq_right same] at absent
      have le := ok.unborn absent
      split
      · rename_i eq
        have le' : (m.counts x).creations ≤ o.2 := by rw [← eq]; exact le
        have ne2 : o.2 ≠ (m.counts x).creations := fun h => same (Prod.ext eq h)
        show (m.counts x).creations + 1 ≤ o.2
        omega
      · exact le
  · intro present
    rw [unchanged present]
    exact present
  · intro absent present
    by_cases same : o = i
    · exact congrArg Prod.fst same
    · rw [lookup, ite_eq_right same] at present
      exact (present absent).elim
  · intro diff
    by_cases root : r = kind.root i
    · have same := ok.root.identity root
      exact .inl ⟨Classical.byContradiction (fun present => old present same), congrArg Prod.fst same⟩
    · exact (diff (Store.root?_setRoot_other _ _ root).symm).elim
  · by_cases root : r = kind.root i
    · left
      refine ⟨ok.root.identity root, ?_⟩
      simp only [es, List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl)
      · simp [Creates]
      · intro a' ha hr
        cases ha
        exact .inr (.inl ⟨rfl, rfl⟩)
    · right
      simp only [es, List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl)
      · simp [NoWrite]
      · exact noWriteAt root
  · intro h1 h2 h3
    by_cases root : r = kind.root i
    · have same := ok.root.identity root
      rw [lookup, ite_eq_left same] at h3
      cases h3
    · exact (Store.root?_setRoot_other _ _ root).trans h2
  · intro absent present
    by_cases same : o = i
    · exact ⟨es, trace, ⟨s, .create i, x, false⟩, by simp [es], by rw [same]⟩
    · rw [lookup, ite_eq_right same] at present
      exact (present absent).elim

/-! ## Row controls -/

theorem Frames.cons {f : Frame P} {fs : List (Frame P)}
    (first : s <+: f.origin) (rest : Frames s fs) : Frames s (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | prev
  · exact first
  · exact rest g prev

theorem Thread.goto {t : Strand P} {l : Option Bool} (good : Thread r l t) (next : P) :
    Thread r l (t.goto next) := by
  cases eq : t.frames with
  | cons f fs =>
    simp only [Strand.goto, eq]
    refine ⟨Frames.cons ?_ ?_, good.2⟩
    · exact good.1 f (by rw [eq]; simp)
    · exact fun g hg => good.1 g (by rw [eq]; exact List.mem_cons_of_mem _ hg)
  | nil => simpa only [Strand.goto, eq] using good

theorem Quiet.endRun (status : List Held) (s : StrandId) :
    Quiet o r m (({m with ended := some status} : Machine P).emit s [.ended]) := by
  refine Quiet.trans ?_ (Quiet.emit s (by simp [NoWrite]))
  exact ⟨rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ h => h, fun _ h => .inl h⟩

/-- A retry discards only origins without objects. The saved counter
bounds every absent index because it was captured on entry. -/
private theorem rollback {g : GuardAttempt P} (q : Quiet o r m u) (ok : ValidAny o r m)
    (ready : g.canRetire u s = true)
    (saved : life m o = none → o.1 = g.origin → g.base.creations ≤ o.2) :
    Action o r x m (g.retire u) := by
  have valid := q.validAny ok
  have after : ValidAny o r (g.retire u) := by
    refine ⟨ok.root, valid.records, ?_, valid.creation, ?_, ?_⟩
    · intro present
      have outside : g.privateObject o = false := by
        change life u o ≠ none at present
        unfold life Machine.obj? at present
        cases found : u.objects.find? (·.1 == o) with
        | none => simp [found] at present
        | some pair =>
          have eq : pair.1 = o := by simpa using List.find?_some found
          apply Bool.eq_false_iff.mpr
          intro hit
          have bad : u.objects.any (fun e => g.privateObject e.1) = true :=
            List.any_eq_true.mpr ⟨pair, List.mem_of_find?_eq_some found, by rw [eq, hit]⟩
          simp [GuardAttempt.canRetire, bad] at ready
      simp only [GuardAttempt.privateObject, Bool.or_eq_false_iff] at outside
      rw [StepWalk.counts_retire, outside.1]
      by_cases eq : o.1 = g.origin
      · simpa [eq] using outside.2
      · simpa [eq] using valid.bound present
    · intro t ht
      exact valid.threads t (List.mem_filter.mp ht).1
    · intro absent
      rw [StepWalk.counts_retire]
      split
      · exact Nat.zero_le _
      split
      · exact saved (q.live.symm.trans absent) (by assumption)
      · exact valid.unborn absent
  have a : Action o r x m u := q.action ok
  exact ⟨after, a.stays, a.dead, a.born, a.changed, a.tail, a.empty, a.made⟩

private theorem resumed {order : List StrandId} {eff e : List Effect} {ds : List Place}
    {t : Strand P} (ok : ValidAny o r m) (q : Quiet o r m u) (good : Thread r (life m o) t)
    (move : resumeCaller order eff u t ds = .next n e) : Action o r x m n := by
  unfold resumeCaller at move
  split at move
  · rename_i g active
    split at move
    · rename_i test
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
      have origins : t.frames.map Frame.origin = g.frames.map Frame.origin := test.1.2.2
      split at move <;> try contradiction
      unfold finishGuard at move
      split at move
      · cases move
      · rename_i answer reads evaluated
        let v := ({u with store := u.store.setRoot g.result none} : Machine P).emit t.id
          (g.resultEvents reads)
        have cut : Quiet o r m v := by
          refine (q.trans (Quiet.store (u.store.setRoot g.result none)
            (Store.root?_setRoot_other _ _ (ok.root.binding g.receiver g.name)))).trans (Quiet.emit t.id ?_)
          intro k hk
          rcases List.mem_append.mp hk with access | cleanup
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp access
            have read := StepWalk.evalTest_reads evaluated (by simp) a ha
            simp [NoWrite, read]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at cleanup
            rcases cleanup with rfl | rfl
            · intro b hb eq
              cases hb
              exact (ok.root.binding g.receiver g.name eq.symm).elim
            · simp [NoWrite]
        simp only [settleGuard] at move
        split at move
        · cases move
          refine Quiet.action (Quiet.set (cut.trans (Quiet.emit t.id ?_)) _
            ⟨good.1, good.2.1, good.2.2.1, by simp⟩) ok
          intro k hk
          obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
          simp [NoWrite]
        · split at move
          · rename_i ready
            cases move
            have saved := good.2.2.2 g active
            have a : Action o r x m (g.retire v) :=
              rollback cut ok ready (fun absent => (saved absent).2 o ok.root)
            refine a.post (Quiet.strand _ ?_)
            change Thread r (life v o) _
            rw [cut.live]
            refine ⟨?_, good.2.1, ?_, by simp⟩
            · intro f hf
              have mem : f.origin ∈ g.frames.map Frame.origin := List.mem_map.mpr ⟨f, hf, rfl⟩
              rw [← origins] at mem
              obtain ⟨d, hd, eq⟩ := List.mem_map.mp mem
              rw [← eq]
              exact good.1 d hd
            · intro z hz absent
              exact ⟨by simp, (good.2.2.1 z hz absent).2.1,
                Bool.eq_false_iff.mpr fun hit => (saved absent).1 z hz (List.contains_iff_mem.mp hit)⟩
          · cases move
    · cases move
      exact (q.set _ good).action ok
  · cases move
    exact (q.set _ good).action ok

private theorem returned {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {result : List Owned}
    (ok : ValidAny o r m) (away : Away r t.writes) (rest : Frames t.id fs)
    (owed : Queue r (life m o) t.pending) (held : HeldAway r (life m o) t)
    (move : applyControl env m t f fs (.ret result) accs eff = .next n e) :
    Action o r x m n := by
  have target := ok.root
  cases fs with
  | nil =>
    refine Quiet.action ?_ ok
    simp only [applyControl] at move
    repeat' split at move
    all_goals first
      | (cases move; done)
      | (cases move; exact Quiet.endRun _ _)
      | (rename_i write; obtain q := Quiet.write target away write; cases move
         refine q.set _ ⟨rest, ?_, held⟩
         intro p hp
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl
         · exact fun eq => (target.binding f.act "%spawn-result" eq).elim
         · trivial)
      | (cases move; exact Quiet.strand _ ⟨rest, owed, held⟩)
      | (cases move
         have q : Quiet o r m (m.lastReturn t.id f.act) := by
           rcases Machine.lastReturn_cases m t.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
           · exact Quiet.refl m
           · exact (Quiet.emit t.id (noEnds m f.act)).trans (Quiet.dropActivations target [f.act])
         exact q.set _ ⟨rest, owed, held⟩)
  | cons g gs =>
    let b := m.emit t.id (activationEnd m f.act)
    have q : Quiet o r m (b.dropActivation f.act) :=
      (Quiet.emit t.id (noEnds m f.act)).trans (Quiet.dropActivations target [f.act])
    simp only [applyControl] at move
    repeat' split at move
    all_goals first
      | (cases move; done)
      | (cases move; exact (Quiet.endRun _ _).action ok)
      | (rename_i _ write
         exact resumed (t := {t with frames := g :: gs}) ok
           (q.trans (Quiet.writes target away write)) ⟨rest, owed, held⟩ move)

private theorem launches {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {entries : List (P × List (String × Held))}
    {cells : List Cell} {next : P} (target : RootTarget o r) (away : Away r t.reach.holding)
    (good : Thread r (life m o) t) (head : t.id <+: f.origin) (rest : Frames t.id fs)
    (move : applyControl env m t f fs (.overlap entries cells next) accs eff = .next n e) :
    Quiet o r m n := by
  let c := m.counts f.origin
  let u := m.setCounts f.origin {c with sites := c.sites + 1}
  have count : Quiet o r m u := (Quiet.refl m).counts _ _ rfl
  simp only [applyControl] at move
  split at move <;> cases move
  · exact ((count.trans (starts target t.id f.origin c.sites cells t.reach away 0 entries)).trans
      (.noteLaunch _ _ _)).set _
      ⟨good.1, good.2.1, good.2.2.mode rfl rfl rfl (fun _ => rfl)⟩
  · obtain ⟨q, frames⟩ := inOrder (m := u) target f.origin c.sites 0 entries head
    refine Quiet.set (((count.trans q).trans (Quiet.emit t.id ?_)).trans (.noteLaunch _ _ _)) _ ⟨?_, good.2.1, good.2.2⟩
    · intro k hk
      obtain ⟨⟨g, _, args⟩, _, mem⟩ := List.mem_flatMap.mp hk
      exact noBindings g.act args k mem
    · have here : Frames t.id ({f with point := next} :: fs) := Frames.cons head rest
      intro g hg
      exact (List.mem_append.mp hg).elim (frames g) (here g)

private theorem releasesAllowed {t : Strand P} {l : Option Bool}
    {rel : List (Place × (Owned → List ObjId))} (target : RootTarget o r) (away : Away r t.writes)
    (ok : (rel.all fun (p, _) => ({kind := .consume, place := p} : Access).admitted t.writes) = true) :
    Queue r l (rel.map fun (p, w) => Pending.release p w) := by
  intro p hp
  obtain ⟨⟨q, walk⟩, listed, rfl⟩ := List.mem_map.mp hp
  have adm := List.all_eq_true.mp ok _ listed
  have ne : r ≠ q.root := target.other (a := {kind := .consume, place := q}) away adm (by simp) rfl
  exact fun eq => (ne eq).elim

private theorem control {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
    {accs : List Access} {eff e : List Effect} {ctl : Control P}
    (ok : ValidAny o r m) (abs : Abs r (life m o)) (origin : m.originOf t.id = f.origin)
    (good : Thread r (life m o) t) (frames : t.frames = f :: fs)
    (move : applyControl env m t f fs ctl accs eff = .next n e) :
    Action o r f.origin m n := by
  have head := good.1 f (by rw [frames]; simp)
  have rest : Frames t.id fs := fun g hg => good.1 g (by rw [frames]; exact List.mem_cons_of_mem _ hg)
  have here : ∀ next, Frames t.id ({f with point := next} :: fs) := fun _ => Frames.cons head rest
  have owed : Queue r (life m o) t.pending := good.2.1
  have reachAway : Away r t.reach.holding := good.reachAway abs
  have away : Away r t.writes := reachAway.write
  cases ctl with
  | create kind walk value dest next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i u create
    cases move
    have a := created ok origin away create
    exact a.post (.strand _ ⟨here next, owed.later a.dead, good.2.2.later a.back⟩)
  | ret result => exact returned ok away rest owed good.2.2 move
  | overlap => exact (launches ok.root reachAway good head rest move).action ok
  | goto next =>
    simp only [applyControl] at move
    cases move
    refine Quiet.action ?_ ok
    exact Quiet.strand _ ⟨here next, owed, good.2.2⟩
  | call entry args dest next =>
    simp only [applyControl] at move
    cases move
    refine Quiet.action ?_ ok
    refine Quiet.set ?_ _ ⟨Frames.cons head (here next), owed, good.2.2⟩
    refine Quiet.counts ?_ _ _ rfl
    exact (Quiet.store _ (bindRoot ok.root _ _ _)).trans (Quiet.emit t.id (noBindings _ _))
  | tail entry args rel =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    split at move <;> try contradiction
    rename_i denied
    cases move
    refine Quiet.action ?_ ok
    have releases := releasesAllowed (t := t) (l := life m o)
      (rel := rel.map fun (p, w) => (t.reached p, w)) ok.root away (by simpa using denied)
    have drop : Queue r (life m o) [.drop f.act] := by simp [Queue, Owed]
    refine Quiet.set ?_ _ ⟨Frames.cons head rest, by
      simpa only [Queue] using (owed.append releases).append drop, good.2.2⟩
    refine Quiet.counts ?_ _ _ rfl
    exact (Quiet.store _ (bindRoot ok.root _ _ _)).trans (Quiet.emit t.id (noBindings _ _))
  | start entry args dest next walk =>
    simp only [applyControl] at move
    cases move
    refine Quiet.action ?_ ok
    refine Quiet.set ?_ _ ⟨Frames.cons head rest, owed, good.2.2⟩
    refine Quiet.trans ?_ (Quiet.emit t.id ?_)
    · refine Quiet.counts ?_ _ _ rfl
      refine Quiet.child ok.root _ _ _ ?_
      exact ⟨by simp [Frames], by simp, ⟨fun _ _ _ => ⟨by simp, by simp, rfl⟩, by simp⟩⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | bind
      · simp [NoWrite]
      · exact noBindings _ _ k bind
  | join | joinOne =>
    simp only [applyControl] at move
    try split at move <;> try contradiction
    cases move
    refine Quiet.action ?_ ok
    exact Quiet.strand _ ⟨Frames.cons head rest, owed, good.2.2.mode rfl rfl rfl (fun _ => rfl)⟩
  | share obj dest next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i u h
    cases move
    refine Quiet.action ?_ ok
    exact (Quiet.share ok.root away h).set _ ⟨here next, owed, good.2.2⟩
  | close handle dest next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i u ps h
    cases move
    obtain ⟨q, queue⟩ := closed ok.root away h
    refine Quiet.action ?_ ok
    exact q.set _ ⟨here next, (queue _).append owed, good.2.2⟩
  | scopeExit ends rel next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i adm
    cases move
    refine Quiet.action ?_ ok
    refine Quiet.set ?_ _ ⟨here next, owed.append (releasesAllowed (t := t) ok.root away adm),
      good.2.2⟩
    split
    · exact .refl _
    · exact Quiet.emit t.id (by simp [NoWrite])
  | atomicBegin =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    split at move <;> try contradiction
    rename_i u h
    cases move
    refine Quiet.action ?_ ok
    refine (Quiet.beginAll h).set _ ⟨good.1, good.2.1, ?_⟩
    refine ⟨?_, good.2.2.2⟩
    intro z hz hl
    obtain ⟨a, b, _⟩ := good.2.2.1 z hz hl
    refine ⟨a, b, ?_⟩
    have same : z = o := ok.root.stateEq hz
    exact Bool.eq_false_iff.mpr fun named =>
      beginStatements_ne h (z := z) (by rw [same]; exact hl) (List.contains_iff_mem.mp named)
  | atomicEnd next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i u ps h
    cases move
    obtain ⟨q, queue⟩ := endAtomic (o := o) (r := r) h
    refine Quiet.action ?_ ok
    refine q.set _ ⟨here next, (queue _).append owed, ?_⟩
    refine ⟨?_, good.2.2.2⟩
    intro z hz hl
    obtain ⟨_, b, c⟩ := good.2.2.1 z hz hl
    exact ⟨by simp, b, c⟩
  | host fn args waits dest writes next =>
    simp only [applyControl] at move
    split at move
    · split at move <;> try contradiction
      cases move
      refine Quiet.action (Quiet.set ?_ _
        ⟨here next, good.2.1, good.2.2.mode rfl rfl rfl (fun _ => rfl)⟩) ok
      refine Quiet.trans ?_ (Quiet.emit t.id (by simp [NoWrite]))
      exact (Quiet.refl m).counts _ _ rfl
    · split at move <;> try contradiction
      rename_i u hw
      split at move <;> try contradiction
      rename_i v hv
      cases move
      refine Quiet.action (Quiet.set ?_ _ ⟨here next, owed, good.2.2⟩) ok
      refine Quiet.trans ?_ ((Quiet.writes ok.root away hw).trans (Quiet.write ok.root away hv))
      refine Quiet.trans ?_ (Quiet.emit t.id (by simp [NoWrite]))
      exact (Quiet.refl m).counts _ _ rfl
  | input dest next =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    rename_i u h
    cases move
    refine Quiet.action ?_ ok
    refine Quiet.set ?_ _ ⟨here next, owed, good.2.2⟩
    exact (Quiet.write ok.root away h).counts _ _ rfl
  | endExecution =>
    simp only [applyControl] at move
    split at move <;> try contradiction
    cases move
    refine Quiet.action ?_ ok
    refine Quiet.counts ?_ _ _ rfl
    refine Quiet.trans ?_ (Quiet.emit t.id (by simp [NoWrite]))
    exact ⟨rfl, rfl, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ h => h, fun _ h => .inl h⟩

/-! ## Steps outside a row -/

private theorem atomic {t : Strand P} {i : ObjId} {header : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (ok : ValidAny o r m) (good : Thread r (life m o) t)
    (mode : t.mode = .atomic i header seen next)
    (move : atomicStep m t i header seen next = .next n e) : Quiet o r m n := by
  simp only [atomicStep] at move
  split at move
  · split at move <;> try contradiction
    cases move
    exact (Quiet.emit t.id (by simp [NoWrite])).set _
      ⟨good.1, good.2.1, good.2.2.atomic mode rfl rfl rfl rfl⟩
  · split at move <;> try contradiction
    split at move <;> try contradiction
    · split at move <;> try contradiction
      split at move <;> try contradiction
      cases move
      apply Quiet.strand
      apply Thread.goto
      refine ⟨good.1, good.2.1, ?_⟩
      refine ⟨?_, ?_⟩
      · intro z hz hl
        obtain ⟨_, b, c⟩ := good.2.2.1 z hz hl
        rw [mode] at c
        exact ⟨fun mem => Bool.false_ne_true (c.symm.trans (List.contains_iff_mem.mpr mem)), b, rfl⟩
      intro g hg hl
      cases hg
      constructor
      · intro z hz
        obtain ⟨_, _, c⟩ := good.2.2.1 z hz hl
        rw [mode] at c
        exact fun mem => Bool.false_ne_true (c.symm.trans (List.contains_iff_mem.mpr mem))
      · intro j target eq
        have same : j = o := by
          rcases target with (h | h) | h
          · exact (ok.root.identity (k := .frozen) h).symm
          · exact (ok.root.identity (k := .word) h).symm
          · exact ok.root.stateEq h
        subst j
        have le := ok.unborn hl
        rw [eq] at le
        exact le
    · split at move <;> try contradiction
      · rename_i reads test
        cases move
        have good' : Thread r (life m o)
            {t with mode := .run, holding := header.held i, readOnly := header.readOnly} := by
          refine ⟨good.1, good.2.1, ?_⟩
          refine ⟨?_, good.2.2.2⟩
          intro z hz hl
          obtain ⟨_, b, c⟩ := good.2.2.1 z hz hl
          rw [mode] at c
          exact ⟨fun mem => Bool.false_ne_true (c.symm.trans (List.contains_iff_mem.mpr mem)), b, rfl⟩
        refine Quiet.set (Quiet.emit t.id ?_) _ (Thread.goto good' next)
        intro k hk
        rcases List.mem_append.mp hk with effect | access
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of effect
          simp [NoWrite]
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp access
        have read := StepWalk.evalTest_reads test (by simp) a ha
        simp [NoWrite, read]
      · split at move <;> try contradiction
        cases move
        exact Quiet.strand _ ⟨good.1, good.2.1, good.2.2.atomic mode rfl rfl rfl rfl⟩

private theorem joined {t : Strand P} {ids : List StrandId} {cells : List Cell}
    {u v : Machine P} (next : P) (target : RootTarget o r) (away : Away r t.reach.writeHolding)
    (good : Thread r (life m o) t)
    (reduce : reduceCells (m.emit s (ids.map EvKind.join)) s t.reach
      (ids.map fun i => (i, 0)) 0 cells = .ok u)
    (results : joinResults u s t.reach ids = .ok v) :
    let acts := ids.map fun i => (i, 0)
    let b := v.emit s (acts.flatMap (activationEnd v))
    let w := b.dropActivations acts
    Quiet o r m (w.setStrand (Strand.goto {t with mode := .run} next)) := by
  intro acts b w
  have joins : ∀ k ∈ ids.map EvKind.join, NoWrite (life m o = some false) r k := by
    intro k hk
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    simp [NoWrite]
  have ends : Quiet o r v b := by
    apply Quiet.emit
    intro k hk
    obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
    exact noEnds _ act _ hk
  have q := ((Quiet.emit (m := m) (o := o) s joins).trans
    (Quiet.reduce target away reduce)).trans (Quiet.results target away results)
  exact ((q.trans ends).trans (Quiet.dropActivations target acts)).set _
    (Thread.goto (t := {t with mode := .run})
      ⟨good.1, good.2.1, good.2.2.mode rfl rfl rfl (fun _ => rfl)⟩ next)

theorem newEvents {es : List Event} (trace : n.trace.toList = m.trace.toList ++ es) :
    stepEvents m n = es := by
  unfold stepEvents
  rw [trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left]

theorem Action.change [Code C P] {c : C} (a : Action o r (m.originOf s) m n) :
    ChangeAny c o r m n s := by
  refine ⟨⟨a.stays, a.dead, a.born, fun diff => ?_, ?_, a.empty, ?_, ?_, ?_, ?_, ?_⟩,
    a.valid⟩
  · exact (a.changed diff).imp_right Or.inl
  · rintro t lookup mode b ⟨ev, mem, kind⟩ root write
    obtain ⟨es, trace, ⟨born, _⟩ | safe⟩ := a.tail
    · exact .inl born
    · rw [newEvents trace] at mem
      exact ((safe ev mem b kind root).1 write).elim
  · intro absent present
    obtain ⟨es, trace, e, mem, kind⟩ := a.made absent present
    exact ⟨e, by rw [newEvents trace]; exact mem, kind⟩
  · intro _ diff present notdead
    rcases a.changed diff with ⟨absent, _⟩ | dead
    · exact (present absent).elim
    · exact (notdead dead).elim
  · obtain ⟨es, trace, _⟩ := a.tail
    exact ⟨es, trace⟩
  · rintro _ b ⟨ev, mem, kind⟩ root notRead
    obtain ⟨es, trace, tail⟩ := a.tail
    rw [newEvents trace] at mem
    rcases tail with ⟨born, cr⟩ | quiet
    · rcases cr ev mem b kind root with rd | ⟨wr, path⟩ | ⟨cs, dead⟩
      · exact (notRead rd).elim
      · exact .inl ⟨wr, path, born⟩
      · exact .inr ⟨cs, dead⟩
    · obtain ⟨no, cons⟩ := quiet ev mem b kind root
      cases hk : b.kind with
      | read => exact (notRead hk).elim
      | write => exact (no hk).elim
      | consume => exact .inr ⟨rfl, cons hk⟩
  · rintro _ _ b ⟨ev, mem, kind⟩ root notRead
    obtain ⟨es, trace, tail⟩ := a.tail
    rw [newEvents trace] at mem
    rcases tail with ⟨born, cr⟩ | quiet
    · rcases cr ev mem b kind root with rd | ⟨wr, path⟩ | ⟨cs, dead⟩
      · exact (notRead rd).elim
      · exact .inl ⟨wr, path⟩
      · exact .inr ⟨cs, dead⟩
    · obtain ⟨no, cons⟩ := quiet ev mem b kind root
      cases hk : b.kind with
      | read => exact (notRead hk).elim
      | write => exact (no hk).elim
      | consume => exact .inr ⟨rfl, cons hk⟩

/-- A step that is quiet for the tracked root changes an object's record and
frozen root or word as the one-step law says. -/
theorem Quiet.change [Code C P] (c : C) (q : Quiet o r m n) (ok : Valid o r m)
    (s : StrandId) : Change c o r m n s :=
  (Action.change (c := c) (s := s) (q.action ok.toValidAny)).narrow ok.target

/-! ## The row's trace and the single-step law -/

def events (s x : StrandId) (w : WindowStamp) (evs : List RowEvent) : List Event :=
  (w.kinds evs).map fun k => ⟨s, k, x, false⟩

private theorem accessEvent (w : WindowStamp) {a : Access} {evs : List RowEvent}
    (mem : a ∈ RowEvent.accesses evs) :
    ∃ e ∈ events s x w evs, e.kind = .access (w.access a) :=
  ⟨_, List.mem_map_of_mem (w.mem.mpr ⟨a, mem, rfl⟩), rfl⟩

private theorem rawAccess {w : WindowStamp} {a : Access} {evs : List RowEvent} {e : Event}
    (mem : e ∈ events s x w evs) (kind : e.kind = .access a) :
    ∃ raw ∈ RowEvent.accesses evs, w.access raw = a := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  change k = .access a at kind
  subst k
  exact w.mem.mp hk

private theorem rowState (ok : ValidAny o r m) (s : StrandId) (store : Store) (evs : List RowEvent)
    (w : WindowStamp) :
    let u := m.afterStampedRow s store evs w
    ValidAny o r u ∧ life u o = life m o ∧ u.store.root? r = store.root? r ∧
      (∀ x, u.counts x = m.counts x) ∧ u.originOf s = m.originOf s ∧
      (∀ z ∈ m.members, z ∈ u.members) ∧
      u.trace.toList = m.trace.toList ++ events s (m.originOf s) w evs := by
  rw [Machine.afterStampedRow_eq]
  let b := ({m with store} : Machine P).emit s (w.kinds evs)
  have shape : b = {m with
      store, trace := m.trace ++ (events s (m.originOf s) w evs).toArray
      endedBindings := (m.noteBindings (w.kinds evs)).endedBindings
      memberWindows := (m.noteBindings (w.kinds evs)).memberWindows } := by
    simp [b, Machine.emit, Machine.noteBindings, ok.records, events,
      Machine.originOf, Machine.strand?]
  have valid : ValidAny o r b := by
    rw [shape]
    refine ⟨ok.root, ok.records, ok.bound, ?_, ok.threads, ok.unborn⟩
    intro present
    obtain ⟨e, he, eq⟩ := ok.creation present
    exact ⟨e, by simp [he], eq⟩
  obtain ⟨q, trace, strands, counts⟩ := noted (m := b) (o := o) (r := r) (RowEvent.accesses evs)
  refine ⟨q.validAny valid, q.live.trans ?_, q.root.trans ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape] <;> rfl
  · rw [shape]
  · intro x
    change (b.noteClaims (RowEvent.accesses evs)).counts x = m.counts x
    unfold Machine.counts
    rw [counts, shape]
  · change (b.noteClaims (RowEvent.accesses evs)).originOf s = _
    unfold Machine.originOf Machine.strand?
    rw [strands, shape]
  · intro z hz
    apply q.members
    rw [shape]
    exact hz
  · change (b.noteClaims (RowEvent.accesses evs)).trace.toList = _
    rw [trace, shape]
    simp

private theorem rowMove [Code C P] {c : C} {env : Env} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {accs : List Access} {eff e : List Effect} (ok : ValidAny o r m) (abs : Abs r (life m o))
    (lookup : m.strand? t.id = some t) (run : t.mode = .run) (empty : t.pending = [])
    (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (move : applyControl env (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand {t with steps := t.steps + 1} fs ctl (windowBoundary c m.store store t f fs ctl))
      f fs ctl accs eff = .next n e) : ChangeAny c o r m n t.id := by
  let stamp := rowStamp c m store t f fs ctl
  let running := windowStrand {t with steps := t.steps + 1} fs ctl (windowBoundary c m.store store t f fs ctl)
  let u := m.afterStampedRow t.id store evs stamp
  obtain ⟨valid, live, root, count, orig, _, trace⟩ := rowState ok t.id store evs stamp
  have origin : m.originOf t.id = f.origin := by
    simp [Machine.originOf, lookup, Strand.origin, frames]
  have good := ok.threads t (List.mem_of_find?_eq_some lookup)
  have away : Away r t.reach.writeHolding := (good.reachAway abs).write
  have thread : Thread r (life u o) running := by
    unfold u
    rw [live]; exact good
  have a : Action o r (m.originOf t.id) u n := by
    rw [origin]
    exact control (t := running) valid
      (fun x hx => live.trans (abs x hx)) (orig.trans origin) thread frames move
  unfold u at a
  obtain ⟨es, extension, safe⟩ := a.tail
  rw [trace, List.append_assoc] at extension
  have added := newEvents extension
  have use : ∀ b ∈ RowEvent.accesses evs, b.place.root = r → RowUse c m n t.id r := by
    intro b mem atRoot
    refine ⟨t, f, fs, store, evs, ctl, b, lookup, run, empty, frames, row, mem, atRoot, ?_⟩
    intro d hd
    obtain ⟨event, he, kind⟩ := accessEvent (s := t.id) (x := m.originOf t.id) stamp hd
    exact ⟨event, by rw [added]; exact List.mem_append_left _ he, kind⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨_, extension⟩, ?_, ?_⟩, a.valid⟩
  · rw [← live]; exact a.stays
  · rw [← live]; exact a.dead
  · rw [← live]; exact a.born
  · intro diff
    by_cases same : m.store.root? r = store.root? r
    · have changed := a.changed (fun eq => diff (same.trans (root.symm.trans eq)))
      rw [live] at changed
      exact changed.imp_right Or.inl
    · obtain ⟨word, b, mem, atRoot, _⟩ := rowChanges ok.root _ away _ row same
      exact .inr (.inr ⟨word, use b mem atRoot⟩)
  · rintro _ _ _ b ⟨ev, mem, kind⟩ atRoot write
    rw [added] at mem
    rcases List.mem_append.mp mem with fromRow | later
    · obtain ⟨raw, mem, rfl⟩ := rawAccess fromRow kind
      exact .inr (use raw mem atRoot)
    · rcases safe with ⟨born, _⟩ | safe
      · left
        unfold nextId at born
        rw [count] at born
        exact born
      · exact ((safe ev later b kind atRoot).1 write).elim
  · intro h1 h2 h3
    exact a.empty (by rw [live]; exact h1)
      (by rw [root]; exact rowEmpty ok.root _ away _ row h2) h3
  · intro absent present
    obtain ⟨es2, ext2, e, mem, kind⟩ := a.made (by rw [live]; exact absent) present
    rw [trace, List.append_assoc] at ext2
    exact ⟨e, by rw [newEvents ext2]; exact List.mem_append_right _ mem, kind⟩
  · intro _ diff present notdead
    by_cases same : m.store.root? r = store.root? r
    · rcases a.changed (fun eq => diff (same.trans (root.symm.trans eq))) with
        ⟨absent, _⟩ | dead
      · rw [live] at absent
        exact (present absent).elim
      · exact (notdead dead).elim
    · obtain ⟨_, b, mem, atRoot, kind⟩ := rowChanges ok.root _ away _ row same
      obtain ⟨event, he, kd⟩ := accessEvent (s := t.id) (x := m.originOf t.id) stamp mem
      exact ⟨stamp.access b, ⟨event, by rw [added]; exact List.mem_append_left _ he, kd⟩, atRoot, kind⟩
  · rintro fr b ⟨ev, mem, kind⟩ atRoot notRead
    rw [added] at mem
    rcases List.mem_append.mp mem with fromRow | later
    · obtain ⟨raw, mem, rfl⟩ := rawAccess fromRow kind
      exact (notRead (rowReads fr _ _ row (by intro x hx; simp [RowEvent.accesses] at hx) raw mem atRoot)).elim
    · rcases safe with ⟨born, cr⟩ | quiet
      · rcases cr ev later b kind atRoot with rd | ⟨wr, path⟩ | ⟨cs, dead⟩
        · exact (notRead rd).elim
        · left
          unfold nextId at born
          rw [count] at born
          exact ⟨wr, path, born⟩
        · exact .inr ⟨cs, dead⟩
      · obtain ⟨no, cons⟩ := quiet ev later b kind atRoot
        cases hk : b.kind with
        | read => exact (notRead hk).elim
        | write => exact (no hk).elim
        | consume => exact .inr ⟨rfl, cons hk⟩
  · rintro wd hempty b ⟨ev, mem, kind⟩ atRoot notRead
    rw [added] at mem
    rcases List.mem_append.mp mem with fromRow | later
    · obtain ⟨raw, mem, rfl⟩ := rawAccess fromRow kind
      exact (rowNone ok.root _ away _ row hempty
        (by intro x hx; simp [RowEvent.accesses] at hx) raw mem atRoot).elim
    · rcases safe with ⟨born, cr⟩ | quiet
      · rcases cr ev later b kind atRoot with rd | ⟨wr, path⟩ | ⟨cs, dead⟩
        · exact (notRead rd).elim
        · exact .inl ⟨wr, path⟩
        · exact .inr ⟨cs, dead⟩
      · obtain ⟨no, cons⟩ := quiet ev later b kind atRoot
        cases hk : b.kind with
        | read => exact (notRead hk).elim
        | write => exact (no hk).elim
        | consume => exact .inr ⟨rfl, cons hk⟩

/-- The control of a row leaves what the row stored at the root of an object
that had a record, unless the step leaves the object dead. -/
theorem rowLeaves [Code C P] {c : C} {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)} {store : Store}
    {evs : List RowEvent} {ctl : Control P} {accs : List Access} {eff e : List Effect} (ok : Valid o r m)
    (lookup : m.strand? t.id = some t) (frames : t.frames = f :: fs)
    (move : applyControl env (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand {t with steps := t.steps + 1} fs ctl (windowBoundary c m.store store t f fs ctl))
      f fs ctl accs eff = .next n e) (there : life m o ≠ none) (alive : life n o ≠ some false) :
    n.store.root? r = store.root? r := by
  let stamp := rowStamp c m store t f fs ctl
  let running := windowStrand {t with steps := t.steps + 1} fs ctl (windowBoundary c m.store store t f fs ctl)
  let u := m.afterStampedRow t.id store evs stamp
  obtain ⟨valid, live, root, _, orig, _⟩ := rowState ok.toValidAny t.id store evs stamp
  have origin : m.originOf t.id = f.origin := by
    simp [Machine.originOf, lookup, Strand.origin, frames]
  have good := ok.threads t (List.mem_of_find?_eq_some lookup)
  have thread : Thread r (life u o) running := by
    unfold u
    rw [live]; exact good
  have a : Action o r f.origin u n :=
    control (t := running) valid
      (fun x hx => live.trans (Target.abs ok.target x hx)) (orig.trans origin) thread frames move
  refine Classical.byContradiction fun diff => ?_
  rcases a.changed (fun eq => diff (eq.symm.trans root)) with ⟨absent, _⟩ | dead
  · exact there (live.symm.trans absent)
  · exact alive dead

private theorem runRow [Code C P] {c : C} {env : Env} {t : Strand P} {e : List Effect}
    (ok : ValidAny o r m) (abs : Abs r (life m o)) (lookup : m.strand? s = some t)
    (run : t.mode = .run) (empty : t.pending = [])
    (move : rowStep c env m {t with steps := t.steps + 1} = .next n e) :
    ChangeAny c o r m n s := by
  have id : t.id = s := by simpa using List.find?_some lookup
  subst s
  have reach : ({t with steps := t.steps + 1} : Strand P).reach = t.reach := rfl
  unfold rowStep at move
  rw [reach] at move
  cases frames : t.frames with
  | nil => simp [frames] at move
  | cons f fs =>
    cases row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck why => simp [frames, row] at move
    | ok store evs ctl =>
      simp only [frames, row] at move
      rw [← frames] at move
      rw [← Machine.afterStampedRow_eq m t.id store evs
        (rowStamp c m store {t with steps := t.steps + 1} f fs ctl)] at move
      exact rowMove ok abs lookup run empty frames row move

/-- A launch step creates no object and no creation count: its row, then its
control, which starts the members, change neither the records nor the
creations an origin has made. -/
private theorem launchLife [Code C P] {_c : C} {env : Env} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent}
    {entries : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {accs : List Access} {eff e : List Effect} (ok : ValidAny o r m) (abs : Abs r (life m o))
    (lookup : m.strand? t.id = some t) (frames : t.frames = f :: fs)
    (move : applyControl env (m.afterRow t.id store evs) {t with steps := t.steps + 1}
      f fs (.overlap entries cells next) accs eff = .next n e) :
    life n o = life m o ∧ (n.counts o.1).creations = (m.counts o.1).creations := by
  obtain ⟨valid, live, _, count, _, _, _⟩ := rowState ok t.id store evs ⟨none, [], none⟩
  change life (m.afterRow t.id store evs) o = life m o at live
  have good := ok.threads t (List.mem_of_find?_eq_some lookup)
  have thread : Thread r (life (m.afterRow t.id store evs) o) {t with steps := t.steps + 1} := by
    rw [live]
    exact good
  have head : t.id <+: f.origin := good.1 f (by rw [frames]; simp)
  have rest : Frames t.id fs := fun g hg =>
    good.1 g (by rw [frames]; exact List.mem_cons_of_mem _ hg)
  have q := launches (t := {t with steps := t.steps + 1}) ok.root (good.reachAway abs) thread head
    rest move
  refine ⟨q.live.trans live, ?_⟩
  rw [q.count]
  exact congrArg Counts.creations (count o.1)

/-- The step that reaches an overlap site, the row of whose strand gives an overlap
control, keeps every object's life and every origin's creation count. -/
theorem launchStep [Code C P] {c : C} {env : Env} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {store : Store} {evs : List RowEvent}
    {entries : List (P × List (String × Held))} {cells : List Cell} {next : P}
    (ok : Valid o r m) (lookup : m.strand? t.id = some t) (run : t.mode = .run)
    (empty : t.pending = []) (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs (.overlap entries cells next))
    (step : stepBy c env m t.id = some n) :
    life n o = life m o ∧ (n.counts o.1).creations = (m.counts o.1).creations := by
  obtain ⟨v, e, move⟩ := stepBy_next step
  simp only [stepBy, move] at step
  split at step <;> try contradiction
  cases step
  obtain ⟨running, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape move
  obtain rfl : t = x := Option.some.inj (lookup.symm.trans hs)
  rw [stepStrand_row running hs active room empty run] at move
  have reach : ({t with steps := t.steps + 1} : Strand P).reach = t.reach := rfl
  unfold rowStep at move
  rw [reach] at move
  simp only [frames, row] at move
  rw [← frames] at move
  simp only [rowStamp_overlap, windowBoundary, WindowStamp.kinds_none] at move
  have h := launchLife (_c := c) (store := store) (evs := evs) ok.toValidAny (Target.abs ok.target)
    lookup frames move
  exact h

private theorem strandStep [Code C P] {c : C} {env : Env} {e : List Effect}
    (ok : ValidAny o r m) (abs : Abs r (life m o)) (move : stepStrand c env m s = .next n e) :
    ChangeAny c o r m n s := by
  obtain ⟨running, ⟨t, lookup, active⟩, room⟩ := stepStrand_next_shape move
  have good := ok.threads t (List.mem_of_find?_eq_some lookup)
  have away : Away r t.writes := (good.reachAway abs).write
  cases queue : t.pending with
  | cons p rest =>
    rw [stepStrand_pending running lookup active room queue] at move
    refine Action.change (pending ok ?_ ?_ move)
    · exact ⟨good.1, fun q hq => good.2.1 q (by rw [queue]; exact List.mem_cons_of_mem _ hq),
        good.2.2⟩
    · exact good.2.1 p (by rw [queue]; simp)
  | nil =>
    let t' := {t with steps := t.steps + 1, completed := false, pending := []}
    have thread : Thread r (life m o) t' := ⟨good.1, by simp [t'], good.2.2⟩
    cases mode : t.mode with
    | run =>
      rw [stepStrand_row running lookup active room queue mode] at move
      exact runRow ok abs lookup mode queue move
    | atomic i header seen next =>
      simp [stepStrand, running, lookup, active, room, queue, mode] at move
      have good' : Thread r (life m o) {t' with mode := .atomic i header seen next} :=
        ⟨thread.1, thread.2.1, thread.2.2.atomic mode rfl rfl rfl rfl⟩
      have q := atomic (t := {t' with mode := .atomic i header seen next}) ok good' rfl move
      exact Action.change (q.action ok)
    | host k dest writes next produced =>
      simp [stepStrand, running, lookup, active, room, queue, mode] at move
      split at move <;> try contradiction
      split at move <;> try contradiction
      rename_i u write
      cases move
      refine Action.change (Quiet.action (Quiet.set ?_ _ ?_) ok)
      · exact (Quiet.emit s (ks := [.hostResume k]) (by simp [NoWrite])).trans
          (Quiet.write ok.root away write)
      · exact Thread.goto (t := {t' with mode := .run})
          ⟨thread.1, thread.2.1, thread.2.2.mode rfl rfl rfl (fun _ => rfl)⟩ next
    | joining ids cells next =>
      simp [stepStrand, running, lookup, active, room, queue, mode] at move
      split at move <;> try contradiction
      split at move <;> try contradiction
      rename_i u reduce
      split at move <;> try contradiction
      rename_i v results
      cases move
      exact Action.change ((joined (t := t') next ok.root away thread reduce results).action ok)

/-- The machine a step leaves counts the effects the step took (`commit`),
which changes no record, root or strand. -/
theorem ChangeAny.committed [Code C P] {c : C} {v : Machine P} (e : List Effect)
    (h : ChangeAny c o r m v s) : ChangeAny c o r m (commit v e) s :=
  ⟨⟨h.stays, h.dead, h.born, h.changed, h.write, h.empty, h.made, h.wrote,
    h.extension, h.frozen, h.word⟩,
    ⟨h.valid.root, h.valid.records, h.valid.bound, h.valid.creation, h.valid.threads,
      h.valid.unborn⟩⟩

theorem stepLaw [Code C P] (c : C) : StepLaw (P := P) c := by
  intro env m n s o r ok step
  obtain ⟨v, e, move⟩ := stepBy_next step
  simp only [stepBy, move] at step
  split at step <;> try contradiction
  cases step
  exact ((strandStep ok.toValidAny (Target.abs ok.target) move).committed e).narrow ok.target

/-- The one-step law for the state of an object that has no record: no step
changes the state root's emptiness except the creation that gives the object
its record, because no strand holds an object that has none. -/
theorem stateStepLaw [Code C P] (c : C) {env : Env} {m n : Machine P} {s : StrandId} {o : ObjId}
    (ok : ValidAny o (.state o) m) (absent : life m o = none)
    (step : stepBy c env m s = some n) : ChangeAny c o (.state o) m n s := by
  obtain ⟨v, e, move⟩ := stepBy_next step
  simp only [stepBy, move] at step
  split at step <;> try contradiction
  cases step
  exact (strandStep ok (fun x hx => by cases hx; exact absent) move).committed e

/-! ## Handle selection and confinement -/

/-- An object confined to the subtree of `y` is not one that the route of a
strand outside it keeps alive: the route starts at a binding or a state that
the subtree does not have. -/
theorem keptOutside {s : StrandId} {os : List ObjId} {ls : List FrozenBorrow.Link}
    (closed : m.handlesConfined y os = true) (apart : ¬ y <+: s) (chain : FrozenBorrow.Chain ls o) :
    (∀ l ∈ ls, l.atStore m.store) →
    (∀ l ∈ ls, ∀ u, l.place.root = .state u → ∃ x, m.strand? s = some x ∧ u ∈ x.reach.holding) →
    (∀ l ∈ ls, ∀ a name, l.place.root = .binding a name → ¬ y <+: a.1) → o ∉ os := by
  unfold Machine.handlesConfined at closed
  have entry {l : FrozenBorrow.Link} (at_ : l.atStore m.store) (listed : l.obj ∈ os) :
      (∀ a name, l.place.root = .binding a name → y <+: a.1) ∧
        ∀ u, l.place.root = .state u ∨ l.place.root = .frozen u → u ∈ os := by
    have has : l.obj ∈ (Held.owned (.handle l.obj)).handleList := List.mem_cons_self
    obtain ⟨w, stored, contains⟩ := Store.handleAtRoot at_ has
    have info := List.all_eq_true.mp closed l.obj listed
    simp only [Bool.and_eq_true] at info
    have here := List.all_eq_true.mp info.1.1.2 (l.place.root, w) stored
    constructor
    · intro a name r
      simpa [contains, r, ownRootB, List.isPrefixOf_iff_prefix] using here
    · rintro u (r | r) <;> simpa [contains, r] using here
  induction chain with
  | first l base =>
    intro stored holds near listed
    have here := entry (stored l List.mem_cons_self) listed
    rcases base with ⟨a, name, root⟩ | ⟨u, root⟩
    · exact near l List.mem_cons_self a name root (here.1 a name root)
    · obtain ⟨x, look, held⟩ := holds l List.mem_cons_self u root
      have id : x.id = s := by simpa using List.find?_some look
      have out : ¬ y <+: x.id := by rw [id]; exact apart
      have container := List.all_eq_true.mp closed u (here.2 u (.inl root))
      simp only [Bool.and_eq_true] at container
      have none := List.all_eq_true.mp container.1.2 x (List.mem_of_find?_eq_some look)
      simp [held, List.isPrefixOf_iff_prefix, out] at none
  | inner l _ root ih =>
    intro stored holds near listed
    exact ih (fun x h => stored x (List.mem_cons_of_mem _ h)) (fun x h => holds x (List.mem_cons_of_mem _ h))
      (fun x h => near x (List.mem_cons_of_mem _ h))
      ((entry (stored l List.mem_cons_self) listed).2 _ (.inr root))

/-- `keptOutside` for the route of a strand that is not at work under `y`. -/
theorem keepsOutside {s : StrandId} {os : List ObjId} (closed : m.handlesConfined y os = true)
    (apart : ¬ y <+: s) (above : ¬ y <+: m.originOf s) (keeps : FrozenBorrow.Order.Keeps m s o) : o ∉ os := by
  obtain ⟨ls, route⟩ := keeps
  refine keptOutside closed apart route.path.chain (fun l h => (route.path.links l h).1)
    (fun l h u root => ?_) (fun l h a name root inside => ?_)
  · obtain ⟨x, look, _, held⟩ := route.holding l h u root
    exact ⟨x, look, held⟩
  · exact above (inside.trans ((route.origin l h).near a name root))

private theorem chain {t : Strand P} {f : Frame P} {kept : ObjId → Prop} {src : Place → Prop} {os : List ObjId}
    (closed : m.handlesConfined y os = true)
    (apart : ¬ y <+: t.id)
    (mem : t ∈ m.strands)
    (noRead : ∀ p, src p → ∀ act label, p.root = .binding act label → ¬ y <+: act.1)
    (borrowed : ∀ i, kept i → i ∉ os)
    (sel : SelectsHandle kept m.store t f src o) (listed : o ∈ os) : False := by
  unfold Machine.handlesConfined at closed
  induction sel with
  | @selected p h x source _ get has root =>
    obtain ⟨w, entry, contains⟩ := Store.handleAtRoot get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    rcases root with ⟨act, label, atBind⟩ | ⟨obj, atState, held⟩
    · apply noRead p source act label atBind
      simpa [contains, atBind, ownRootB, List.isPrefixOf_iff_prefix] using fromRoot
    · have inside : obj ∈ os := by simpa [contains, atState] using fromRoot
      have container := List.all_eq_true.mp closed obj inside
      simp only [Bool.and_eq_true_iff] at container
      have localOnly := List.all_eq_true.mp container.1.2 t mem
      simp [held, List.isPrefixOf_iff_prefix, apart] at localOnly
  | @frozen obj p h x _ source root get has ih =>
    obtain ⟨w, entry, contains⟩ := Store.handleAtRoot get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    apply ih
    simpa [contains, root] using fromRoot
  | @field obj p h x here source root get has =>
    obtain ⟨w, entry, contains⟩ := Store.handleAtRoot get has
    have info := List.all_eq_true.mp closed x listed
    simp only [Bool.and_eq_true_iff] at info
    have fromRoot := List.all_eq_true.mp info.1.1.2 (p.root, w) entry
    apply borrowed obj here
    simpa [contains, root] using fromRoot

private theorem sourceAt {t : Strand P} {f : Frame P} {kept : ObjId → Prop} {prior : List Access} {p : Place}
    (source : HandleSource kept m t f prior p) (target : Target o p.root) :
    (SelectsHandle kept m.store t f (ReadIn prior) o ∨ kept o) ∧ m.liveRoot o p.root = true := by
  rcases target with root | root <;> simp only [HandleSource, root] at source ⊢
  · exact source
  · exact ⟨.inl source.1, source.2⟩

private theorem selectAt {t : Strand P} {f : Frame P} {kept : ObjId → Prop} {evs : List RowEvent}
    {a : Access} {words : List Place}
    (sources : HandleSources kept m t f (RowEvent.accesses evs) words)
    (access : a ∈ RowEvent.accesses evs) (target : Target o a.place.root) :
    (SelectsHandle kept m.store t f (ReadIn (RowEvent.accesses evs)) o ∨ kept o) ∧
      m.liveRoot o a.place.root = true := by
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem access
  have hs := sources.1 prior a rest eq
  have h := sourceAt hs target
  refine ⟨?_, h.2⟩
  have widen : ∀ p, ReadIn prior p → ReadIn (RowEvent.accesses evs) p := by
    intro p hp
    rw [eq]
    exact List.mem_append_left _ hp
  exact h.1.imp (.mono (fun _ => id) widen) id

private theorem presentLive (live : m.liveAt o = true) : life m o ≠ none := by
  unfold Machine.liveAt at live
  cases h : m.obj? o <;> simp [life, h] at *

private theorem present (live : m.liveRoot o r = true) : life m o ≠ none := by
  cases h : m.obj? o <;> simp [life, Machine.liveRoot, h] at *

variable [Code C P] {c : C} {env : Env} {start : Machine P} {k : MemberKey} {st : Strand P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

private theorem unbarred (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) :
    ((V k.origin k.site).member k.index).barred J = false := by
  obtain ⟨b, launch, _, fromOrigin, site, _, hi, _⟩ := hist.launch
  rw [site, fromOrigin]
  exact MemberSite.unbarred launch facts.faithful.sites facts.permitted hi

private theorem noClaim (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (ok : Valid o (.word o) u)
    (path : Reaches c env start u) (step : stepBy c env u s = some v)
    (rest : Reaches c env v m) (outside : ¬ y <+: u.originOf s)
    (member : (y, k) ∈ u.members) (own : y <+: o.1)
    (use : RowUse c u v s (.word o)) : False := by
  obtain ⟨t, f, fs, store, evs, ctl, a, lookup, run, pending, frames, row, access, root, seen⟩ := use
  obtain ⟨_, starter, before, launch, _⟩ := hist.birth
  have toU := appendPath (before.tail (s := .strand starter) launch) path
  have taken : StepTaken c env m u s := ⟨toU, v, step, rest⟩
  have mem : t ∈ u.strands := List.mem_of_find?_eq_some lookup
  have id : t.id = s := by simpa using List.find?_some lookup
  have sources := facts.faithful.stayLocal.1 u t f fs store evs ctl (id.symm ▸ taken)
    mem run pending frames row
  obtain ⟨sel, live⟩ := selectAt sources.2.2.1 access (Or.inr root : Target o a.place.root)
  obtain ⟨e, recd, kind, origin⟩ := ok.creation (present live)
  have calls := facts.faithful.sites.2.2 u ⟨toU, .step _ _ _ (.strand s) step rest⟩
  unfold wordCallsIn at calls
  have atCreation := List.all_eq_true.mp calls e recd
  have word : (u.obj? o).any (·.kind == .word) = true := by
    rw [root] at live
    cases ho : u.obj? o with
    | none => simp [Machine.liveRoot, ho] at live
    | some ob => cases hk : ob.kind <;> simp [Machine.liveRoot, ho, hk, ObjKind.root] at *
  simp only [kind, word, Bool.not_true, Bool.false_or] at atCreation
  have atMember := List.all_eq_true.mp atCreation (y, k) member
  have free : J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
    have unbar := unbarred facts hist
    cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
    | false => rfl
    | true => simp [Member.barred, h] at unbar
  have priv : u.privateWord y (.word o) = true := by
    have pref : y.isPrefixOf e.origin = true :=
      List.isPrefixOf_iff_prefix.mpr (by rw [origin]; exact own)
    simpa [pref, free] using atMember
  simp only [Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem] at priv
  have other : ¬ y <+: t.id := by
    rw [id]
    rintro ⟨xs, hs⟩
    obtain ⟨ys, hy⟩ := ok.origin s
    exact outside ⟨xs ++ ys, by rw [← List.append_assoc, hs, hy]⟩
  have above : ¬ y <+: u.originOf t.id := by rw [id]; exact outside
  have borrowed (i : ObjId) := keepsOutside (o := i) priv.2 other above
  refine sel.elim (fun sel => ?_) fun keeps => borrowed o keeps priv.1.2
  refine chain priv.2 other mem ?_ borrowed sel priv.1.2
  intro p src act label atBind inside
  obtain ⟨ev, he, heq⟩ := seen { kind := .read, place := p } src
  change ev.kind = .access { kind := .read, place := p } at heq
  have na := ((hist.outside u v (.strand s) path step rest outside).2 act inside).2 ev he _ heq label
  simp [Place.overlaps, Place.covers, Place.binding, atBind] at na

/-- Production marks just the new events. Their access kinds and the
creation event in the earlier trace are unchanged. -/
theorem Quiet.mark (q : Quiet o r m n) :
    Quiet o r m (n.markHost m.trace.size) := by
  obtain ⟨es, tr, safe⟩ := q.log
  refine ⟨q.root, q.live, q.count, q.record,
    ⟨es.map fun e => { e with byHost := true }, ?_, ?_⟩, q.members, q.threads⟩
  · exact Machine.markHost_append tr
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact safe a ha

theorem Quiet.committed (q : Quiet o r m n) (eff : List Effect) :
    Quiet o r m (commit n eff) :=
  ⟨q.root, q.live, q.count, q.record, q.log, q.members, q.threads⟩

private theorem production (ok : ValidAny o r m) (abs : Abs r (life m o))
    (step : produceStep env m s = some n) : Quiet o r m n := by
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i t lookup
  split at step <;> try contradiction
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i u made
  cases step
  refine Quiet.committed ?_ _
  have good := ok.threads t (List.mem_of_find?_eq_some lookup)
  have away : Away r t.writes := (good.reachAway abs).write
  refine Quiet.set ?_ _ ⟨good.1, good.2.1, good.2.2.mode rfl rfl rfl (fun _ => rfl)⟩
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok b =>
    change (Except.ok (b.markHost m.trace.size) : Except String (Machine P)) = .ok u at made
    cases made
    refine Quiet.mark ?_
    refine Quiet.trans ?_ (Quiet.writes ok.root away hw)
    exact Quiet.emit s (by simp [NoWrite])

private theorem termination (ok : ValidAny o r m)
    (step : terminateStep env m = some n) : Quiet o r m n := by
  unfold terminateStep at step
  split at step <;> try contradiction
  rename_i k status _
  split at step <;> try contradiction
  cases step
  refine Quiet.committed ?_ _
  refine ⟨rfl, rfl, rfl, rfl,
    ⟨[⟨[], .hostTermination status, [], true⟩], ?_, ?_⟩, fun _ h => h, fun _ h => .inl h⟩
  · simp [ok.records]
  · simp [NoWrite]

/-- A step of any source is a strand's step or a host step that is quiet for
the tracked root. -/
theorem stepCasesAny {src : StepSource} (ok : ValidAny o r m) (abs : Abs r (life m o))
    (step : stepAt c env m src = some n) :
    stepBy c env m src.concerns = some n ∨ Quiet o r m n := by
  cases src with
  | strand => exact .inl step
  | host =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact .inr (production ok abs step)
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact .inr (termination ok step)

theorem stepCases {src : StepSource} (ok : Valid o r m)
    (step : stepAt c env m src = some n) :
    stepBy c env m src.concerns = some n ∨ Quiet o r m n :=
  stepCasesAny ok.toValidAny (Target.abs ok.target) step

/-- A step of any source is a strand's step or, whatever object is tracked,
a host step that is quiet for it. -/
theorem stepSplit {src : StepSource} (step : stepAt c env m src = some n) :
    stepBy c env m src.concerns = some n ∨
      ∀ {o : ObjId} {r : Root}, Valid o r m → Quiet o r m n := by
  cases src with
  | strand => exact .inl step
  | host =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact .inr (fun ok => production ok.toValidAny (Target.abs ok.target) step)
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    exact .inr (fun ok => termination ok.toValidAny step)

/-- Object validity and death persist throughout a run. The key of a
member persists while it is active at each cut, including across a retry
that removes completed siblings. -/
theorem along (law : StepLaw c) (ok : Valid o r u) (path : Reaches c env u v) :
    Valid o r v ∧ (FrameStep.Inv u → ∀ z ∈ u.members,
      (∀ a, Reaches c env u a → Reaches c env a v →
        ∃ t, a.strand? z.1 = some t ∧ t.completed = false) → z ∈ v.members) ∧
    (life u o ≠ none → life v o ≠ none) ∧
    (life u o = some false → life v o = some false) := by
  induction path with
  | refl => exact ⟨ok, fun _ _ h _ => h, id, id⟩
  | step m n v s step rest ih =>
    have ch : Change c o r m n s.concerns :=
      (stepCases ok step).elim (fun h => law ok h) (fun q => Quiet.change c q ok s.concerns)
    obtain ⟨valid, members, stays, dead⟩ := ih ch.valid
    refine ⟨valid, ?_, stays ∘ ch.stays, dead ∘ ch.dead⟩
    intro inv z hz live
    have rel := FrameStep.stepAt_rel inv step
    obtain ⟨t, found, active⟩ := live m (.refl _) (.step _ _ _ s step rest)
    exact members rel.now z (rel.records.activeKey hz found active)
      fun a pre post => live a (.step _ _ _ s step pre) post

/-- An object that already exists keeps the member keys above it
through all later steps, including after its last handle ends. -/
theorem keyOfObject (reach : Reaches c env (Machine.start c) u)
    (path : Reaches c env u v) (key : (y, k) ∈ u.members)
    (under : y <+: o.1) (present : u.obj? o ≠ none) : (y, k) ∈ v.members := by
  induction path with
  | refl => exact key
  | step a b d src step _ ih =>
    have law : StepLaw (P := P) c := stepLaw c
    have ok := (along law (initial c (o := o) (r := .frozen o) (.inl rfl)) reach).1
    have stays := (along law ok (.step _ _ _ src step (.refl _))).2.2.1
    have now : b.obj? o ≠ none := by
      intro gone
      apply stays (fun absent => present (Option.map_eq_none_iff.mp absent))
      exact Option.map_eq_none_iff.mpr gone
    have records := (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).records
    exact ih (reach.tail step) (records.objectKey key under now) now

/-- The frame invariant also holds when a prefix of the actual execution
is followed by steps in a different environment, as in a solo replay.
Its origin conclusion is independent of the object being tracked. -/
theorem originAlong {env' : Env} (reach : Reaches c env (Machine.start c) u)
    (path : Reaches c env' u v) (s : StrandId) : s <+: v.originOf s := by
  have law : StepLaw (P := P) c := stepLaw c
  have first := initial (P := P) c (o := (s, 0)) (r := .frozen (s, 0)) (Or.inl rfl)
  exact (along law (along law first reach).1 path).1.origin s

/-- Along a member's run alone, an object present at its end was present at
its start or was created by the member's subtree. -/
theorem solo (law : StepLaw c) (ok : Valid o r start)
    (path : StepsAlone c env.solo y (fun _ => True) start n) :
    Valid o r n ∧ (life n o ≠ none → life start o ≠ none ∨ y <+: o.1) := by
  induction path with
  | refl => exact ⟨ok, Or.inl⟩
  | step u v w _ step _ ih =>
    have ch := law ok step
    obtain ⟨valid, back⟩ := ih ch.valid
    refine ⟨valid, fun present => ?_⟩
    rcases back present with earlier | own
    · by_cases absent : life u o = none
      · right
        rw [ch.born absent earlier]
        exact ok.origin y
      · exact .inl absent
    · exact .inr own

private theorem bornSteps (law : StepLaw c) {env' : Env} {inside : Machine P → Prop} {a d : Machine P}
    (ok : Valid o r a) (path : StepsAlone c env' s inside a d) :
    life d o ≠ none → life a o ≠ none ∨ ∃ x, inside x ∧ o.1 = x.originOf s := by
  induction path with
  | refl => exact Or.inl
  | step u w d' here move _ ih =>
    intro present
    have ch := law ok move
    rcases ih ch.valid present with earlier | born
    · by_cases absent : life u o = none
      · exact .inr ⟨u, here, ch.born absent earlier⟩
      · exact .inl absent
    · exact .inr born

private theorem life_ne_none {m : Machine P} : life m o ≠ none ↔ m.obj? o ≠ none := by
  unfold life
  cases m.obj? o <;> simp

/-- An object present at the end of a strand's run alone was present at its
start, or a step of the run created it, at a machine the run's condition
holds of and with that machine's origin of the strand: the run starts after
a path from a machine an execution reaches. -/
theorem bornAlong {env' : Env} {inside : Machine P → Prop} {a d₀ d : Machine P}
    (reach : Reaches c env (Machine.start c) a) (pre : Reaches c env' a d₀)
    (path : StepsAlone c env' s inside d₀ d) (present : d.obj? o ≠ none) :
    d₀.obj? o ≠ none ∨ ∃ x, inside x ∧ o.1 = x.originOf s := by
  have law : StepLaw (P := P) c := stepLaw c
  have first := initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)
  have ok := (along law (along law first reach).1 pre).1
  rcases bornSteps law ok path (life_ne_none.mpr present) with earlier | born
  · exact .inl (life_ne_none.mp earlier)
  · exact .inr born

private theorem launchValid (law : StepLaw c) (hist : MemberHistory c env start m y k st)
    (target : Target o r) : Valid o r start := by
  obtain ⟨_, starter, path, step, _⟩ := hist.birth
  exact (along law (initial c target) (path.tail (s := .strand starter) step)).1

/-- Even a creation in the isolated next step is a prospective access.
For that case the actual endpoint still has no record of this object. -/
private theorem protect (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    {p : Place} (target : Target o p.root)
    (source : life start o ≠ none ∨ y <+: o.1)
    (endLife : life m o ≠ some false)
    (word : p.root = .word o → y <+: o.1) :
    OutsidePreserves c env start m y p := by
  intro u v s path step rest outside
  obtain ⟨ok, members, stays, _⟩ := along law (launchValid law hist target) path
  apply agreesRoot target
  rcases stepCases ok step with strand | host
  case inr => exact host.root.symm
  have ch := law ok strand
  apply Classical.byContradiction
  intro diff
  rcases ch.changed diff with ⟨absent, origin⟩ | death | ⟨root, row⟩
  · rcases source with prior | own
    · exact stays prior absent
    · exact outside (origin ▸ own)
  · exact endLife ((along law ch.valid rest).2.2.2 death)
  · obtain ⟨_, starter, before, launch, _, _, member, _⟩ := hist.birth
    have good : Valid o (.word o) u := root ▸ ok
    have inv := FrameStep.inv_reaches (before.tail (s := .strand starter) launch) (FrameStep.inv_start c)
    refine noClaim facts hist good path strand rest outside (members inv _ member ?_) (word root) (root ▸ row)
    intro a pre post
    obtain ⟨t, get, active, _⟩ := hist.live a pre (appendPath post (.step _ _ _ s step rest))
    exact ⟨t, get, active⟩

theorem Valid.absent (ok : Valid o r m) (index : o.2 = (m.counts o.1).creations) :
    m.obj? o = none := by
  cases h : m.obj? o with
  | none => rfl
  | some ob =>
    have lt := ok.bound (by simp [life, h])
    rw [index] at lt
    exact (Nat.lt_irrefl _ lt).elim

private theorem fresh (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {p : Place} (target : Target o p.root)
    (good : Valid o p.root n)
    (own : y <+: o.1) (index : o.2 = (n.counts o.1).creations) :
    OutsidePreserves c env start m y ⟨p.root, []⟩ ∧
      ∀ i, (p.root = .frozen i ∨ p.root = .word i) → ObjectRetained m n i := by
  have actual := (along law (initial c target) facts.reached).1
  have absent := actual.absent (by rw [pos.counts _ own]; exact index)
  refine ⟨protect law facts hist (p := ⟨p.root, []⟩) target (.inr own) (by simp [life, absent]) (fun _ => own), ?_⟩
  intro i root
  rw [← target.ofObject root]
  simp [ObjectRetained, absent, good.absent index]

/-- Protection of a frozen field depends on the two lifetimes.
It does not require a read of the containing handle. -/
theorem frozenOutside (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {p : Place} {obj : ObjId}
    (root : p.root = .frozen obj) (live : n.liveAt obj = true)
    (alive : (m.obj? obj).map Obj.live = some true) :
    OutsidePreserves c env start m y p := by
  have target : Target obj p.root := .inl root
  have fromStart := (solo law (launchValid law hist target) pos.alone).2 (presentLive live)
  exact protect law facts hist target fromStart (by unfold life; rw [alive]; simp)
    (fun w => by rw [root] at w; contradiction)

theorem frozenAgreement (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {p : Place} {obj : ObjId}
    (root : p.root = .frozen obj) (live : n.liveAt obj = true)
    (actual : ∃ ob, m.obj? obj = some ob ∧ ob.live = true ∧ 0 < ob.handles) :
    PlaceAgrees m.store n.store p := by
  obtain ⟨_, _, _, agree⟩ := pos.control
  refine agree p ?_ (frozenOutside (stepLaw c) facts hist pos root live ?_)
  · simpa only [MemberRetained, root] using ObjectRetained.of_handle actual live
  · obtain ⟨ob, lookup, alive, _⟩ := actual
    simp [lookup, alive]

/-! ### A route at the two runs -/

/-- Agreement on a retained holder does not require a read of it. -/
theorem layersAgree {p : Place} (h : Ordinary.HolderLayers c env V den start m n y st p)
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) : PlaceAgrees m.store n.store p := by
  obtain ⟨_, starter, path, step, _⟩ := hist.birth
  have through := Ordinary.onPath facts (Ordinary.advances facts hist.running)
  have apart := h.protect facts through hist
  have outside : OutsidePreserves c env start m y p := fun u v s before step' after outside =>
    memberPlaceFrame C P c env u v s p (appendPath (path.tail (s := .strand starter) step) before) step'
      (apart u v s before step' after outside)
  obtain ⟨t, _, ctrl, agree⟩ := pos.control
  refine agree p ?_ outside
  have ordinary := h.ordinary
  cases root : p.root with
  | state o =>
    have held := h.held o root
    rw [ctrl.2.2.1] at held
    simpa only [MemberRetained, MemberStorage, root] using held
  | frozen _ | word _ => rw [root] at ordinary; exact False.elim ordinary
  | _ => simp [MemberRetained, MemberStorage, root]

/-- The layers of a holder speak of the strand only through what it reaches. -/
theorem layersStrand {t : Strand P} {p : Place} (h : Ordinary.HolderLayers c env V den start m n y t p)
    (same : st.reach = t.reach) : Ordinary.HolderLayers c env V den start m n y st p where
  localRoot := h.localRoot
  ordinary := h.ordinary
  held o root := by rw [same]; exact h.held o root
  layer b z w k l occ path left right ne hz hw above := by
    have eq : ∀ q, st.reached q = t.reached q := fun q => by unfold Strand.reached; rw [same]
    simpa only [eq] using h.layer b z w k l occ path left right ne hz hw above

/-- The two runs agree on the place of a route's handle, which counts a live
object of the actual machine. -/
def _root_.Kernel.FrozenBorrow.Link.agreed (l : FrozenBorrow.Link) (m n : Machine P) : Prop :=
  PlaceAgrees m.store n.store l.place ∧ l.atStore m.store ∧
    ∃ ob, m.obj? l.obj = some ob ∧ ob.live = true ∧ 0 < ob.handles

private theorem transferLink (facts : MemberFacts c env J V den T m)
    (pos : MemberPosition c env m y k st start n) {l : FrozenBorrow.Link}
    (get : l.atStore n.store) (same : PlaceAgrees m.store n.store l.place) :
    l.agreed m n := by
  have has : l.obj ∈ (Held.owned (.handle l.obj)).handleList := List.mem_cons_self
  exact ⟨same, (same.2 _ (ov_covers_refl _)).trans get,
    pos.handleOfAgreement facts same get has⟩

/-- The route of the run alone is one of the actual machine: the views around
its first holder protect that place, and each object on it the next. -/
theorem _root_.Kernel.FrozenBorrow.Chain.agreement {ls : List FrozenBorrow.Link}
    (chain : FrozenBorrow.Chain ls o) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (links : ∀ l ∈ ls, l.atStore n.store ∧ n.liveAt l.obj = true)
    (layers : ∀ l ∈ ls, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den start m n y st l.place) :
    ∀ l ∈ ls, l.agreed m n := by
  induction chain with
  | first l base =>
    have ord : OrdinaryRoot l.place.root := by
      rcases base with ⟨_, _, root⟩ | ⟨_, root⟩ <;> rw [root] <;> trivial
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact transferLink facts pos (links _ List.mem_cons_self).1
      (layersAgree (layers _ List.mem_cons_self ord) facts hist pos)
  | @inner tail u l outer root ih =>
    have prior := ih (fun x hx => links x (List.mem_cons_of_mem _ hx))
      (fun x hx => layers x (List.mem_cons_of_mem _ hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · obtain ⟨container, hc, eq⟩ := outer.last
      subst u
      have live := (links container (List.mem_cons_of_mem _ hc)).2
      exact transferLink facts pos (links _ List.mem_cons_self).1
        (frozenAgreement facts hist pos root live (prior container hc).2.2)
    · exact prior x mem

/-- What a row of the run alone reads through no handle has a route whose
layers the views declare. -/
theorem soloRoutes (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {t : Strand P} {f : Frame P} {fs : List (Frame P)}
    {evs : List RowEvent} {store : Store} {ctl : Control P}
    (lookup : n.strand? y = some t) (frames : t.frames = f :: fs) (pending : t.pending = [])
    (row : execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl) :
    RowHandles (Ordinary.SoloSupported c env V den start m n y t) n t f evs ctl := by
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have free := unbarred facts hist
  simp [Member.barred] at free
  exact (facts.obligations y k start pos.birth free.2 n pos.alone).2.2.2.2 t f fs store evs ctl lookup
    ctrl.2.2.2.2.2.2.1 pending frames row

/-- An object that the run alone keeps by such a route has a handle in the
actual machine. -/
theorem supportedCounted (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n) {t : Strand P} (lookup : n.strand? y = some t)
    (keeps : Ordinary.SoloSupported c env V den start m n y t o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  obtain ⟨ls, route, layers⟩ := keeps
  obtain ⟨l, mem, rfl⟩ := route.path.chain.last
  exact (route.path.chain.agreement facts hist pos route.path.links
    (fun x h ord => layersStrand (layers x h ord) ctrl.2.2.1) l mem).2.2

/-- A handle the isolated row selects through what it read is live and
counted in the actual machine. -/
theorem coverReads (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {evs : List RowEvent}
    {prior : List Access} {words : List Place}
    (lookup : n.strand? y = some t)
    (sources : HandleSources (Ordinary.SoloSupported c env V den start m n y t) n t f (RowEvent.accesses evs)
      words)
    (needed : ∀ p, ReadIn prior p → MemberStorage n t p → MemberNeeds c env n y p)
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle (Ordinary.SoloSupported c env V den start m n y t) n.store t f (ReadIn prior) o ∨
      Ordinary.SoloSupported c env V den start m n y t o) :
    ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ 0 < ob.handles := by
  have borrowed (i : ObjId) := supportedCounted (o := i) facts hist pos lookup
  refine sel.elim (fun sel => ?_) (borrowed o)
  refine pos.selectedHandleOfReads facts lookup sources (fun _ h => included _ h) borrowed ?_ ?_ sel
  · intro p src storage kind
    exact base p (needed p src storage) kind
  · intro p _ obj root live alive
    exact frozenOutside law facts hist pos root live alive

private theorem wordOrigin {p : Place} (pos : MemberPosition c env m y k st start n)
    (need : MemberNeeds c env n y p) (root : p.root = .word o) : y <+: o.1 := by
  obtain ⟨t, lookup, storage, _⟩ := need
  obtain ⟨t', ht', ctrl, _⟩ := pos.control
  have same := Option.some.inj (ht'.symm.trans lookup)
  subst t'
  have id : st.id = t.id := ctrl.2.2.2.2.2.2.2.1
  rw [← pos.id, id]
  simp only [MemberStorage, root, Machine.privateWord, Bool.and_eq_true_iff, List.contains_iff_mem,
    Machine.handlesConfined] at storage
  have info := List.all_eq_true.mp storage.1.2 o storage.1.1.2
  simp only [Bool.and_eq_true_iff, List.isPrefixOf_iff_prefix] at info
  exact info.1.1.1

private theorem byHandle (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (base : OrdinaryNeedsAgree c env m n y)
    {t : Strand P} {f : Frame P} {fs : List (Frame P)} {next : Machine P}
    {evs : List RowEvent} {prior : List Access} {store : Store} {ctl : Control P} {p : Place}
    (need : MemberNeeds c env n y p) (target : Target o p.root)
    (lookup : n.strand? y = some t) (frames : t.frames = f :: fs)
    (pending : t.pending = []) (move : stepBy c env.solo n y = some next)
    (row : execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl)
    (seen : ∀ a ∈ prior, Seen n next ((rowStamp c n store t f fs ctl).access a))
    (included : ∀ a ∈ prior, a ∈ RowEvent.accesses evs)
    (sel : SelectsHandle (Ordinary.SoloSupported c env V den start m n y t) n.store t f (ReadIn prior) o ∨
      Ordinary.SoloSupported c env V den start m n y t o)
    (live : n.liveRoot o p.root = true) :
    OutsidePreserves c env start m y ⟨p.root, []⟩ ∧
      ∀ i, (p.root = .frozen i ∨ p.root = .word i) → ObjectRetained m n i := by
  have src := soloRoutes facts hist pos lookup frames pending row
  have handle := coverReads law facts hist pos base lookup src.1 (fun q read storage => by
    obtain ⟨e, he, eq⟩ := seen { kind := .read, place := q } read
    exact ⟨t, lookup, storage, .inr ⟨next, move, .inl ⟨e, he, _, eq, rfl⟩⟩⟩) included sel
  constructor
  · obtain ⟨ob, found, alive, _⟩ := handle
    exact protect law facts hist (p := ⟨p.root, []⟩) target
      ((solo law (launchValid law hist target) pos.alone).2 (present live))
      (by simp [life, found, alive]) (fun h => wordOrigin pos need h)
  · intro i root
    have eq := target.ofObject root
    subst i
    exact ObjectRetained.of_handle handle (Machine.liveAt_of_root live)

/-- The earlier scope exit checks every queued program release, even if
the current solo step has not run on the actual strand. -/
private theorem savedAccess {t : Strand P} {a : Access} (target : Target o a.place.root)
    (saved : MemberSavedPlace c env start m y t a) : a.kind = .write := by
  obtain ⟨u, x, f, fs, store, evs, ctl, p, _, taken, hx, frames, mode, pending, row, _, eq,
    branch⟩ := saved
  rcases branch with ⟨_, _, _, _, _, _, _, _, _, _, write⟩ | ⟨rel, walk, _, ctlKind, listed, _⟩
  · exact write
  obtain ⟨_, v, step, _⟩ := taken
  obtain ⟨w, e, move⟩ := stepBy_next step
  obtain ⟨running, ⟨x', hx', active⟩, room⟩ := stepStrand_next_shape move
  have same := Option.some.inj (hx'.symm.trans hx)
  subst x'
  rw [stepStrand_row running hx active room pending mode] at move
  have reach : ({x with steps := x.steps + 1} : Strand P).reach = x.reach := rfl
  unfold rowStep at move
  rw [reach] at move
  have admitted : ((rel.map fun (p, w) => (x.reached p, w)).all fun (p, _) =>
      ({kind := .consume, place := p} : Access).admitted x.writes) = true := by
    rcases ctlKind with ⟨ends, next, rfl⟩ | ⟨entry, args, rfl⟩
    · simp only [frames, row, applyControl] at move
      split at move <;> try contradiction
      assumption
    · simp only [frames, row, applyControl] at move
      split at move <;> try contradiction
      split at move <;> try contradiction
      rename_i denied
      simpa [windowStrand, Strand.reached, Strand.writes, Strand.reach] using denied
  have ok := List.all_eq_true.mp admitted _ (List.mem_map_of_mem listed)
  rw [eq] at target
  exact (target.other (a := {kind := .consume, place := x.reached p})
    (hs := x.writes) ok (by simp) rfl rfl).elim

private theorem objectPlaces (law : StepLaw c) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (src : MemberSources c env V den start m n y) (base : OrdinaryNeedsAgree c env m n y)
    (p : Place) (need : MemberNeeds c env n y p) (target : Target o p.root) :
    OutsidePreserves c env start m y ⟨p.root, []⟩ ∧
      ∀ i, (p.root = .frozen i ∨ p.root = .word i) → ObjectRetained m n i := by
  obtain ⟨t, lookup, loc⟩ := src p need
  rcases loc with ⟨_, _, _, _, rfl⟩ | ⟨next, move, event⟩
  · rcases target with h | h <;> cases h
  rcases event with ⟨_, _, rfl, _⟩ | ⟨e, he, a, kind, rfl, _, _, fromPlace⟩
  · rcases target with h | h <;> cases h
  have good := (solo law (launchValid law hist target) pos.alone).1
  rcases fromPlace with ⟨f, fs, store, evs, ctl, frames, pending, row, atRow⟩ | saved
  · rcases atRow with ⟨_, prior, rest, _, _, raw, splitRow, rfl, _, seen⟩ |
        ⟨_, _, _, _, write, plain, ok⟩ | ⟨obj, _, _, _, _, _, init, _⟩
    · have pair := sourceAt ((soloRoutes facts hist pos lookup frames pending row).1.1 prior raw rest splitRow)
        target
      exact byHandle law facts hist pos base need target lookup frames pending move row seen
        (fun b hb => by rw [splitRow]; exact List.mem_append_left _ hb) pair.1 pair.2
    · exact (target.other ok (by rw [write]; simp) plain rfl).elim
    · have own := (good.threads t (List.mem_of_find?_eq_some lookup)).1 f
        (by rw [frames]; simp)
      have id : t.id = y := by simpa using List.find?_some lookup
      rw [id] at own
      have eq : o = (f.origin, (n.counts f.origin).creations) := by
        rw [init] at target
        cases obj <;> simp [Target, ObjKind.root] at target <;> exact target.symm
      apply fresh law facts hist pos target good
      · rw [eq]; exact own
      · rw [eq]
  · obtain ⟨t', ht', ctrl, _⟩ := pos.control
    have same := Option.some.inj (ht'.symm.trans lookup)
    subst t'
    have written := (law good move).write t lookup ctrl.2.2.2.2.2.2.1 a ⟨e, he, kind⟩ rfl
      (savedAccess target saved)
    rcases written with born | used
    · apply fresh law facts hist pos target good
      · rw [born]; exact good.origin y
      · rw [born]
    · obtain ⟨z, f, fs, store, evs, ctl, b, hz, run, pending, frames, row, access, eq, seen⟩ := used
      have sources := (soloRoutes facts hist pos hz frames pending row).1
      obtain ⟨sel, live⟩ := selectAt sources access (show Target o b.place.root by rw [eq]; exact target)
      rw [eq] at live
      exact byHandle law facts hist pos base need target hz frames pending move row seen
        (fun _ h => h) sel live

/-! ## A frozen root along any path (#1130) -/

/-- From a machine at which the object exists, a step changes its frozen
root only by the object's death, which lasts to the end of the path. A
host step keeps the root, and a frozen root is no word. -/
private theorem kept (law : StepLaw c) {env' : Env} (ok : Valid o (.frozen o) u)
    (path : Reaches c env' u v) (present : life u o ≠ none) (alive : life v o ≠ some false) :
    v.store.root? (.frozen o) = u.store.root? (.frozen o) := by
  induction path with
  | refl => rfl
  | step a a' _ _ step rest ih =>
    rcases stepCases ok step with strand | quiet
    · have ch := law ok strand
      rw [ih ch.valid (ch.stays present) alive]
      apply Classical.byContradiction
      intro diff
      rcases ch.changed (fun same => diff same.symm) with ⟨absent, _⟩ | death | ⟨root, _⟩
      · exact present absent
      · exact alive ((along law ch.valid rest).2.2.2 death)
      · cases root
    · rw [ih (quiet.valid ok) (by rw [quiet.live]; exact present) alive, quiet.root]

private theorem frozenKept (reached : Reaches c env (Machine.start c) n) {env' : Env}
    (before : Reaches c env' n u) (after : Reaches c env' u v)
    (present : u.obj? o ≠ none) (alive : (v.obj? o).all Obj.live = true) :
    v.store.root? (.frozen o) = u.store.root? (.frozen o) := by
  have law : StepLaw (P := P) c := stepLaw c
  have target : Target o (.frozen o) := .inl rfl
  have atU := (along law (along law (initial c target) reached).1 before).1
  refine kept law atU after ?_ ?_
  · cases h : u.obj? o with
    | none => exact absurd h present
    | some _ => simp [life, h]
  · cases h : v.obj? o with
    | none => simp [life, h]
    | some ob =>
      rw [h] at alive
      simp only [Option.all_some] at alive
      simp [life, h, alive]

end ObjectPlaces

/-- #1130. A frozen root keeps its value while its object lives, along every
path from a machine at which the object exists. -/
theorem frozenRootKept : FrozenRootKept := by
  intro C P _ c env env' a m m' o reached before after present alive
  exact ObjectPlaces.frozenKept reached before after present alive

/-- #1130. [SHARE-1] is the instance of `FrozenRootKept` whose paths run
under one environment from a machine the execution reaches. -/
theorem frozenNeverChanges : FrozenNeverChanges := by
  intro C P _ c env m m' o ob ob' reached path found found' _ alive
  exact frozenRootKept C P c env env m m m' o reached (.refl _) path (by simp [found])
    (by simp [found', alive])

/-- Outside steps preserve the whole root of each needed frozen place and
private word, whatever path of it the need names. Neither execution has
retired the identity of a needed frozen place or word. -/
theorem memberObjectRoots {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
    {V : Views Q} {den : Denotes Q} {T : CellDomain} {start m n : Machine P}
    {y : StrandId} {k : MemberKey} {st : Strand P} (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (src : MemberSources c env V den start m n y) (base : OrdinaryNeedsAgree c env m n y)
    {p : Place} (need : MemberNeeds c env n y p)
    (object : ∃ o, p.root = .frozen o ∨ p.root = .word o) :
    OutsidePreserves c env start m y ⟨p.root, []⟩ ∧
      ∀ o, (p.root = .frozen o ∨ p.root = .word o) → ObjectRetained m n o := by
  obtain ⟨o, root⟩ := object
  exact ObjectPlaces.objectPlaces (ObjectPlaces.stepLaw c) facts hist pos src base p need
    (o := o) root

theorem memberObjectPlaces : MemberObjectPlaces := by
  intro C P Q code c env J V den T m facts y k st start n hist pos src base p need object
  obtain ⟨kept, retained⟩ := memberObjectRoots facts hist pos src base need object
  exact ⟨fun u v s before step after outside =>
    PlaceFrame.agrees_below (kept u v s before step after outside)
      (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩), retained⟩

end Kernel
