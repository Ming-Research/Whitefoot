import Whitefoot.RowPlaceParts
import Whitefoot.ConcurrencyProof.HandleCells
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.StartTyped

/-! # Frozen reads at an access prefix

The source supplies the evaluation of the particular operand. A row alone
loses that information when it emits a read of the resulting place. The
data below are proof inputs only. They add no access to the machine.
-/

namespace Kernel.FrozenBorrow

variable {P : Type} {m : Machine P}

/-- A handle occurrence, including the identity reached at this crossing. -/
structure Link where
  place : Place
  obj : ObjId
  deriving DecidableEq

def Link.atStore (l : Link) (s : Store) : Prop :=
  s.get? l.place = some (.owned (.handle l.obj))

/-- Innermost first. Every intermediate occurrence has its own path. -/
inductive Chain : List Link → ObjId → Prop where
  | first (l : Link) (base : (∃ a n, l.place.root = .binding a n) ∨
      ∃ o, l.place.root = .state o) : Chain [l] l.obj
  | inner {ls i} (l : Link) : Chain ls i → l.place.root = .frozen i → Chain (l :: ls) l.obj

/-- Entry formation fixes the exact occurrences, even when another path
would also witness the object-level retention condition. -/
inductive EntryChain (s : EntryStart) (writes : List Place) : List Link → ObjId → Prop where
  | caller {x v path o} : (x, v) ∈ s.caller → v.at? path = some (.handle o) →
      (∀ w ∈ writes, w.covers ⟨.binding ([], 0) x, path⟩ = false) →
      EntryChain s writes [⟨⟨.binding ([], 0) x, path⟩, o⟩] o
  | inner {ls i z path o} : EntryChain s writes ls ([], i) → s.objects[i]? = some z →
      z.kind = .frozen → z.value.at? path = some (.handle o) → o ∈ z.value.handles →
      EntryChain s writes (⟨⟨.frozen ([], i), path⟩, o⟩ :: ls) o

theorem EntryChain.kept {s ws ls o} (h : EntryChain s ws ls o) : HandleKept s ws o := by
  induction h with
  | caller mem get apart => exact .caller mem get apart
  | inner _ get kind _ mem ih => exact .frozen ih get kind mem

theorem EntryChain.chain {s ws ls o} (h : EntryChain s ws ls o) : Chain ls o := by
  induction h with
  | caller => exact .first _ (.inl ⟨_, _, rfl⟩)
  | inner _ _ _ _ _ ih => exact .inner _ ih rfl

/-- The history starts at the formation boundary, even if the value was
subsequently passed to a new binding. -/
structure Loan where
  links : List Link
  selected : Place
  value : Held
  formed : Store
  since : Nat

def Loan.formedAt (b : Loan) (o : ObjId) : Prop :=
  Chain b.links o ∧ (∀ l ∈ b.links, l.atStore b.formed) ∧
    (b.selected ∈ b.value.targets.getD [] ∨ b.selected ∈ b.value.support.places) ∧
    b.selected.root = .frozen o

structure Entry {Ty : Type} [DecidableEq Ty] (body : Body Ty) (s : EntryStart)
    (name : String) (b : Loan) (o : ObjId) : Prop where
  param : ∃ t, (name, t, BindMode.ref) ∈ body.params
  passed : (name, b.value) ∈ s.args
  saved : (entryName name, b.value) ∈ s.args
  initial : b.since = 0
  binding : b.formed.get? (.binding s.act name) = some b.value
  copy : b.formed.get? (.binding s.act (entryName name)) = some b.value
  path : EntryChain s (if body.row.any (·.path.param == name) then startWrites body s else []) b.links o
  lookup : ∀ l ∈ b.links, l.atStore b.formed
  target : b.selected ∈ b.value.targets.getD [] ∨ b.selected ∈ b.value.support.places
  root : b.selected.root = .frozen o

theorem Entry.formation {Ty : Type} [DecidableEq Ty] {body : Body Ty} {s x b o}
    (e : Entry body s x b o) : b.formedAt o :=
  ⟨e.path.chain, e.lookup, e.target, e.root⟩

/-- Even replacement with another handle of the same object breaks this
path. The end store alone cannot distinguish replacement and restoration. -/
def Link.survives (l : Link) (e : Event) : Bool :=
  match invEvOf (fun _ => none) e with
  | some (.write w) | some (.consume w) => !(w.covers l.place)
  | some (.scopeEnd rs) => !(rs.contains l.place.root)
  | _ => true

def Intact (ls : List Link) (events : List Event) : Prop :=
  ∀ l ∈ ls, ∀ e ∈ events, l.survives e = true

theorem Intact.append {ls a b} (left : Intact ls a) (right : Intact ls b) : Intact ls (a ++ b) := by
  intro l hl e he
  exact (List.mem_append.mp he).elim (left l hl e) (right l hl e)

theorem Intact.prefix {ls a b} (h : Intact ls (a ++ b)) : Intact ls a :=
  fun l hl e he => h l hl e (List.mem_append_left _ he)

/-- Formation remains fixed through a call, pre-read or handback. -/
structure Retained (b : Loan) (s : Store) (h : History) : Prop where
  past : b.since ≤ h.size
  continuous : Intact b.links (h.toList.drop b.since)
  lookup : ∀ l ∈ b.links, l.atStore s

theorem Retained.transfer {b s h} (old : Retained b s h) {t : Store} {events : List Event}
    (safe : Intact b.links events)
    (agree : ∀ l ∈ b.links, t.get? l.place = s.get? l.place) :
    Retained b t (h ++ events.toArray) := by
  refine ⟨by have := old.past; simp only [Array.size_append]; omega, ?_, ?_⟩
  · have bound : b.since ≤ h.toList.length := by simpa using old.past
    rw [Array.toList_append, List.toList_toArray, List.drop_append_of_le_length bound]
    exact old.continuous.append safe
  · intro l hl
    unfold Link.atStore
    rw [agree l hl]
    exact old.lookup l hl

/-- The kind is supplied by typing. Existence, the live bit and the
positive count follow from this very occurrence. -/
def Kind (m : Machine P) (o : ObjId) (k : ObjKind) : Prop :=
  ∀ ob, m.obj? o = some ob → ob.kind = k

structure Resources (m : Machine P) : Prop where
  stored : StoredHandlesLive m
  counted : HandlesCountedIn m

theorem Resources.live (res : Resources m) {l : Link} (at_ : l.atStore m.store)
    (kind : Kind m l.obj .frozen) : m.liveRoot l.obj (.frozen l.obj) = true := by
  have has : l.obj ∈ (Held.owned (.handle l.obj)).handleList := List.mem_cons_self
  obtain ⟨w, mem, there⟩ := Store.handleAtRoot at_ has
  obtain ⟨ob, get, live⟩ := res.stored _ mem _ there
  have count : 0 < (m.store.roots.flatMap fun x => x.2.handleList).count l.obj :=
    HandleCells.count_pos at_ has
  have pos : 0 < ob.handles := by
    rw [res.counted _ _ get live]
    unfold handlesHeld
    omega
  simp [Machine.liveRoot, get, kind ob get, ObjKind.root, live, pos]

/-- One actual read instruction. The records before it distinguish even
two reads of the same place in the same row. -/
structure Read where
  prior : List RowEvent
  store : Store
  raw : Place
  access : Access
  result : Held

structure Context (P : Type) where
  machine : Machine P
  strand : Strand P
  frame : Frame P
  row : Row P

variable {c : Context P}

structure Occurs (c : Context P) (r : Read) : Prop where
  instruction : ∃ k, RowPrefix c.strand.reach c.row c.machine.store (.read r.raw k) r.store r.prior
  actual : r.access = { kind := .read, place := r.raw.redirectBy c.strand.reach.redirect }
  defined : r.access.defined r.store c.strand.reach.holding = true
  returns : r.store.get? r.access.place = some r.result

def Read.before (r : Read) (es : List RowEvent) : Prop :=
  ∃ rest, es = r.prior ++ .access r.access none :: rest

theorem Occurs.earlier {r es} (h : Occurs c r) (before : r.before es) :
    ReadIn (RowEvent.accesses es) r.access.place := by
  obtain ⟨rest, rfl⟩ := before
  rw [RowEvent.accesses_append]
  apply List.mem_append_right
  have eq : ({ kind := .read, place := r.access.place } : Access) = r.access := by rw [h.actual]; rfl
  rw [eq]
  exact List.mem_cons_self

def history (c : Context P) (es : List RowEvent) : History :=
  c.machine.trace ++ (es.map fun e =>
    ({ strand := c.strand.id, kind := e.toEvKind, origin := c.machine.originOf c.strand.id } : Event)).toArray

/-- A new crossing consumes the result of a particular read. Its parent,
if any, supplied the frozen value containing that handle. -/
inductive Route where
  | direct (read : Read)
  | borrowed (read : Read) (loan : Loan) (bound : Nat)
  | nested (parent : Route) (container : ObjId) (read : Read)

/-- The caller supplies this evaluation for the written operand at the
given ordinal. Reading a reference does not read its retaining handle. -/
structure Evaluation where
  use : Read
  route : Route

def Binding (c : Context P) (r : Read) (b : Loan) (bound : Nat) (es : List RowEvent) : Prop :=
  (∃ name, r.access.place = .binding c.frame.act name) ∧ r.result = b.value ∧
  (∃ ts, b.value.targets = some ts ∧
    lastBind (history c es) r.access.place.root = some (bound, ts, b.value.support)) ∧
  b.since ≤ bound ∧ bound < (history c r.prior).size ∧
  refValid (history c es) r.access.place.root = true

structure Crossing (c : Context P) (es : List RowEvent) (r : Read) (o : ObjId) : Prop where
  occurs : Occurs c r
  earlier : r.before es
  handle : r.result = .owned (.handle o)
  same : c.machine.store.get? r.access.place = r.store.get? r.access.place

theorem Crossing.lookup {es r o} (h : Crossing c es r o) :
    c.machine.store.get? r.access.place = some (.owned (.handle o)) :=
  h.same.trans (h.occurs.returns.trans (congrArg some h.handle))

/-- The route is an input, including every occurrence and the inherited
chain. No constructor searches other reads for an equal object. -/
inductive Source (c : Context P) : List RowEvent → Store → Place → Route → ObjId → Prop where
  | direct {es : List RowEvent} {s : Store} {p : Place} {r : Read} {o : ObjId} (read : Crossing c es r o)
      (local_ : LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect r.access.place)
      (root : (∃ a n, r.access.place.root = .binding a n) ∨
        ∃ t, r.access.place.root = .state t ∧ t ∈ c.strand.reach.holding)
      (kept : s.get? r.access.place = some (.owned (.handle o)))
      (intact : Intact [⟨r.access.place, o⟩] ((history c es).toList.drop
        (history c r.prior).size))
      (target : p.root = .frozen o) (kind : Kind c.machine o .frozen) :
      Source c es s p (.direct r) o
  | borrowed {es : List RowEvent} {s : Store} {p : Place} {r : Read} {b : Loan} {bound : Nat} {o : ObjId} (read : Occurs c r) (earlier : r.before es)
      (formed : b.formedAt o) (binding : Binding c r b bound es)
      (base : ∀ l ∈ b.links, l.atStore c.machine.store)
      (kept : Retained b s (history c es))
      (kinds : ∀ l ∈ b.links, Kind c.machine l.obj .frozen)
      (covers : b.selected.covers p = true) :
      Source c es s p (.borrowed r b bound) o
  | nested {es : List RowEvent} {s : Store} {p : Place} {parent : Route} {i : ObjId} {r : Read} {o : ObjId} (read : Crossing c es r o)
      (prior : Source c r.prior r.store r.access.place parent i)
      (kept : s.get? r.access.place = some (.owned (.handle o)))
      (target : p.root = .frozen o) (kind : Kind c.machine o .frozen) :
      Source c es s p (.nested parent i r) o

/-- Proof of the frozen component for this evaluation, without any
whole-execution locality or safety premise. -/
structure Checked (c : Context P) (ev : Evaluation) (o : ObjId) : Prop where
  use : Occurs c ev.use
  source : Source c ev.use.prior ev.use.store ev.use.access.place ev.route o

theorem Chain.last {ls o} (h : Chain ls o) : ∃ l ∈ ls, l.obj = o := by
  cases h <;> exact ⟨_, List.mem_cons_self, rfl⟩

theorem Source.root {es s p route o} (h : Source c es s p route o) : p.root = .frozen o := by
  cases h with
  | direct _ _ _ _ _ target _ | nested _ _ _ target _ => exact target
  | borrowed _ _ formed _ _ _ _ covers =>
    exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp covers).1).trans formed.2.2.2

theorem Source.live {es s p route o} (h : Source c es s p route o)
    (res : Resources c.machine) : c.machine.liveRoot o (.frozen o) = true := by
  cases h with
  | @direct _ _ _ r _ read _ _ _ _ _ kind | @nested _ _ _ _ _ r _ read _ _ _ kind =>
    exact res.live (l := ⟨r.access.place, o⟩) read.lookup kind
  | borrowed _ _ formed _ base _ kinds _ =>
    obtain ⟨l, hl, rfl⟩ := formed.1.last
    exact res.live (base l hl) (kinds l hl)

theorem Checked.live {ev o} (h : Checked c ev o) (res : Resources c.machine) :
    RowPlaces.Live c.machine (RowEvent.accesses ev.use.prior) ev.use.access.place := by
  simp [RowPlaces.Live, h.source.root, h.source.live res]

end Kernel.FrozenBorrow
