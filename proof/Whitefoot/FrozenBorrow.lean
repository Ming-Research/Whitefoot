module

public import Whitefoot.RowPlaceParts
public import Whitefoot.ConcurrencyProof.HandleCells
public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.StartTyped
public import Whitefoot.EntryHandleTypes
public import Whitefoot.SafetyProof.SourceBirth

/-! # Frozen reads at an access prefix

The source supplies the evaluation of the particular operand. A row alone
loses that information when it emits a read of the resulting place. The
data below are proof inputs only. They add no access to the machine.
-/

@[expose] public section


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

private theorem link_at {s : Store} {r : Root} {v : Owned} {path : Path} {o : ObjId}
    (held : s.root? r = some (.owned v)) (get : v.at? path = some (.handle o)) :
    Link.atStore ⟨⟨r, path⟩, o⟩ s := by
  cases path with
  | nil =>
    change some v = some (.handle o) at get
    rw [Option.some.inj get] at held
    exact held
  | cons i rest => simp only [Link.atStore, Store.get?, held, get, Option.map_some]

/-- A retained handle supplies a chain at entry. The caller path is fixed
by the retention proof. Inside each frozen value choose an occurrence and
keep its exact path for subsequent checks. -/
theorem EntryChain.of_kept {start : EntryStart} {ws : List Place} {o : ObjId} {s : Store}
    (roots : ∀ r h, start.Holds r h → s.root? r = some h) (kept : HandleKept start ws o) :
    ∃ ls, EntryChain start ws ls o ∧ ∀ l ∈ ls, l.atStore s := by
  induction kept with
  | caller mem get free =>
    refine ⟨_, .caller mem get free, ?_⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact link_at (roots _ _ (.caller mem)) get
  | @frozen i z o _ obj kind mem ih =>
    obtain ⟨ls, chain, lookup⟩ := ih
    obtain ⟨path, get⟩ := HandlePlaces.owned_path z.value mem
    refine ⟨_, .inner chain obj kind get mem, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | tail
    · have held := roots _ _ (.object obj)
      rw [kind] at held
      exact link_at held get
    · exact lookup l tail

/-- The strand that opened a state can differ from the member using
its reference. The index identifies the particular statement. -/
structure Opening where
  owner : StrandId
  index : Nat

def inScope (ls : List Link) (opening : Option Opening) (since : Nat) (h : History) : Bool :=
  ls.all fun l => match l.place.root with
    | .state o =>
      match opening with
      | none => false
      | some a =>
        decide (a.index < since) &&
        (h[a.index]?).any (fun e => e.strand == a.owner && e.kind == .atomicBegin o) &&
        !(h.toList.drop (a.index + 1)).any (fun e => e.strand == a.owner && e.kind == .atomicEnd o)
    | _ => true

/-- An inherited selector can have been formed before this reference.
Keep its own formation and scope, even for repeated physical places. -/
structure Dependency where
  place : Place
  links : List Link
  formed : Store
  since : Nat
  opening : Option Opening

/-- The history starts at the formation boundary, even if the value was
subsequently passed to a new binding. -/
structure Loan where
  links : List Link
  selected : Place
  value : Held
  formed : Store
  since : Nat
  opening : Option Opening := none
  index : Nat := 0
  others : List Dependency := []

def Loan.parts (b : Loan) : List Place :=
  b.value.places.filter fun p => match p.root with | .frozen _ => true | _ => false

def Loan.complete (b : Loan) : Prop :=
  b.parts[b.index]? = some b.selected ∧ b.others.map (·.place) = b.parts.eraseIdx b.index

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
  complete : b.complete
  otherPaths : ∀ d ∈ b.others, ∃ i, d.place.root = .frozen i ∧ d.since = 0 ∧ d.formed = b.formed ∧
    EntryChain s (if body.row.any (·.path.param == name) then startWrites body s else []) d.links i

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

/-- An independent write transports the original occurrences, even when
another field of the same root changes. -/
theorem Retained.put {b s h} (old : Retained b s h) {t : Store} {p : Place} {v : Option Held}
    (write : s.put p v = some t) (apart : ∀ l ∈ b.links, p.overlaps l.place = false)
    {events : List Event} (safe : Intact b.links events) :
    Retained b t (h ++ events.toArray) :=
  old.transfer safe fun l hl => StateProof.get?_put_apart write (apart l hl)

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

theorem Chain.headLink {ls : List Link} {o : ObjId} (chain : Chain ls o) :
    ∃ l ∈ ls, l.obj = o := by
  cases chain with
  | first l _ => exact ⟨l, List.mem_cons_self, rfl⟩
  | inner l _ _ => exact ⟨l, List.mem_cons_self, rfl⟩

/-- Follow the chosen entry occurrences through a direct execution prefix.
The caller place is protected by the used formal's writes. Each nested
lookup uses the frozen value only after proving its parent live. -/
theorem EntryChain.prefix {C T : Type} [Code C P] [DecidableEq T] {R : SeqRun C P T}
    {b : Body T} {ls : List Link} {o : ObjId} {rt : Root → Option T}
    (chain : EntryChain (Code.entryStart R.code) (startWrites b (Code.entryStart R.code)) ls o)
    (body : R.prog[0]? = some b) (reach : R.Reached m) (running : m.ended = none)
    (path : CallWrites.RunDirectPath R [] 0 (Machine.start R.code) m)
    (address : ∀ l ∈ ls, ∀ a x, l.place.root = .binding a x →
      ∃ e, RowEdit.addressTy R.tc (Machine.start R.code : Machine P).store rt l.place = some e)
    (resources : Resources m) (kinds : ∀ l ∈ ls, Kind m l.obj .frozen)
    (stable : ∀ i z, (Code.entryStart (P := P) R.code).objects[i]? = some z → z.kind = .frozen →
      m.liveRoot ([], i) (.frozen ([], i)) = true → m.store.root? (.frozen ([], i)) = some (.owned z.value)) :
    ∀ l ∈ ls, l.atStore m.store ∧ m.liveRoot l.obj (.frozen l.obj) = true := by
  induction chain with
  | @caller x v q k mem get free =>
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨e, typed⟩ := address _ List.mem_cons_self ([], 0) x rfl
    have here := (HandleOrigin.caller_prefix (q := ⟨.binding ([], 0) x, q⟩)
      body reach running path mem rfl free get typed).1
    exact ⟨here, resources.live here (kinds _ List.mem_cons_self)⟩
  | @inner tail i z q k outer obj frozen get _ ih =>
    have prior := ih (fun l hl => address l (List.mem_cons_of_mem _ hl))
      (fun l hl => kinds l (List.mem_cons_of_mem _ hl))
    intro l hl
    rcases List.mem_cons.mp hl with rfl | rest
    · obtain ⟨parent, mem, eq⟩ := outer.chain.headLink
      have live := (prior parent mem).2
      rw [eq] at live
      have here := link_at (stable i z obj frozen live) get
      exact ⟨here, resources.live here (kinds _ List.mem_cons_self)⟩
    · exact prior l rest

/-- All the other targets, range bases and selecting sets have to
survive together with the path being used [PRE-1, SHARE-2]. -/
structure Protected (m : Machine P) (s : Store) (h : History) (b : Loan) : Prop where
  complete : b.complete
  scope : inScope b.links b.opening b.since h = true
  dependencies : ∀ d ∈ b.others, (∃ o, d.place.root = .frozen o ∧ Chain d.links o) ∧
    d.since ≤ b.since ∧ inScope d.links d.opening d.since h = true ∧
    Intact d.links (h.toList.drop d.since) ∧
    ∀ l ∈ d.links, l.atStore d.formed ∧ l.atStore m.store ∧ l.atStore s ∧ Kind m l.obj .frozen

theorem Protected.single {s h b} (complete : Loan.complete b)
    (scope : inScope b.links b.opening b.since h = true) (empty : b.others = []) :
    Protected m s h b :=
  ⟨complete, scope, by simp [empty]⟩

theorem Protected.live {s h b} (safe : Protected m s h b) (res : Resources m)
    {d} (hd : d ∈ b.others) {l} (hl : l ∈ d.links) : m.liveRoot l.obj (.frozen l.obj) = true := by
  have link := (safe.dependencies d hd).2.2.2.2 l hl
  exact res.live link.2.1 link.2.2.2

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
  have eq : ({ kind := .read, place := r.access.place } : Access) = r.access := by rw [h.actual]
  rw [eq]
  exact List.mem_cons_self

theorem Occurs.storeBefore {r} (h : Occurs c r) :
    c.row.storeBefore c.strand.reach c.frame.point c.machine.store
      (RowEvent.accesses r.prior).length = some r.store := by
  obtain ⟨_, path⟩ := h.instruction
  exact path.storeBefore

def history (c : Context P) (es : List RowEvent) : History :=
  c.machine.trace ++ (es.map fun e =>
    ({ strand := c.strand.id, kind := e.toEvKind, origin := c.machine.originOf c.strand.id } : Event)).toArray

/-- A new crossing consumes the result of a particular read. Its parent,
if any, supplied the frozen value containing that handle. -/
inductive Route where
  | direct (read : Read)
  | borrowed (read : Read) (loan : Loan) (bound : Nat)
  | nested (parent : Route) (container : ObjId) (read : Read)

def Route.links : Route → ObjId → List Link
  | .direct r, o => [⟨r.access.place, o⟩]
  | .borrowed _ b _, _ => b.links
  | .nested parent i r, o => ⟨r.access.place, o⟩ :: parent.links i

def Route.protectedAt (m : Machine P) (s : Store) (h : History) : Route → Prop
  | .direct _ => True
  | .borrowed _ b _ => Protected m s h b
  | .nested parent _ _ => parent.protectedAt m s h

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
      (safe : Protected c.machine s (history c es) b)
      (covers : b.selected.covers p = true) :
      Source c es s p (.borrowed r b bound) o
  | nested {es : List RowEvent} {s : Store} {p : Place} {parent : Route} {i : ObjId} {r : Read} {o : ObjId} (read : Crossing c es r o)
      (prior : Source c r.prior r.store r.access.place parent i)
      (safe : parent.protectedAt c.machine s (history c es))
      (kept : ∀ l ∈ (Route.nested parent i r).links o, l.atStore s)
      (intact : Intact ((Route.nested parent i r).links o)
        ((history c es).toList.drop (history c r.prior).size))
      (target : p.root = .frozen o) (kind : Kind c.machine o .frozen) :
      Source c es s p (.nested parent i r) o

/-- The direct case still supplies the original concrete selection. -/
theorem Crossing.selects {es r o} (read : Crossing c es r o)
    (local_ : LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect r.access.place)
    (root : (∃ a n, r.access.place.root = .binding a n) ∨
        ∃ t, r.access.place.root = .state t ∧ t ∈ c.strand.reach.holding) :
    SelectsHandle c.machine.store c.strand c.frame (ReadIn (RowEvent.accesses es)) o :=
  .selected (read.occurs.earlier read.earlier) local_ read.lookup List.mem_cons_self root

theorem Crossing.extend {es r o} (h : Crossing c es r o) (tail : List RowEvent) :
    Crossing c (es ++ tail) r o := by
  obtain ⟨rest, eq⟩ := h.earlier
  exact { h with earlier := ⟨rest ++ tail, by rw [eq, List.append_assoc, List.cons_append]⟩ }

/-- Proof of the frozen component for this evaluation, without any
whole-execution locality or safety premise. -/
structure Checked (c : Context P) (ev : Evaluation) (o : ObjId) : Prop where
  use : Occurs c ev.use
  source : Source c ev.use.prior ev.use.store ev.use.access.place ev.route o

theorem Chain.last {ls o} (h : Chain ls o) : ∃ l ∈ ls, l.obj = o := by
  cases h <;> exact ⟨_, List.mem_cons_self, rfl⟩

theorem Source.root {es s p route o} (h : Source c es s p route o) : p.root = .frozen o := by
  cases h with
  | direct _ _ _ _ _ target _ | nested _ _ _ _ _ target _ => exact target
  | borrowed _ _ formed _ _ _ _ _ covers =>
    exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp covers).1).trans formed.2.2.2

theorem Source.live {es s p route o} (h : Source c es s p route o)
    (res : Resources c.machine) : c.machine.liveRoot o (.frozen o) = true := by
  cases h with
  | @direct _ _ _ r _ read _ _ _ _ _ kind | @nested _ _ _ _ _ r _ read _ _ _ _ _ kind =>
    exact res.live (l := ⟨r.access.place, o⟩) read.lookup kind
  | borrowed _ _ formed _ base _ kinds _ _ =>
    obtain ⟨l, hl, rfl⟩ := formed.1.last
    exact res.live (base l hl) (kinds l hl)

theorem Checked.live {ev o} (h : Checked c ev o) (res : Resources c.machine) :
    RowPlaces.Live c.machine (RowEvent.accesses ev.use.prior) ev.use.access.place := by
  simp [RowPlaces.Live, h.source.root, h.source.live res]


/-- Every inherited and newly crossed object has a live record at the
machine supplying this prefix, including the outermost one. -/
theorem Source.chain {es s p route o} (h : Source c es s p route o) :
    Chain (route.links o) o ∧ ∀ l ∈ route.links o,
      l.atStore c.machine.store ∧ l.atStore s ∧ Kind c.machine l.obj .frozen := by
  induction h with
  | direct read _ root kept _ _ kind =>
    refine ⟨.first _ (root.imp_right fun ⟨i, r, _⟩ => ⟨i, r⟩), ?_⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨read.lookup, kept, kind⟩
  | borrowed _ _ formed _ base kept kinds _ _ =>
    exact ⟨formed.1, fun l hl => ⟨base l hl, kept.lookup l hl, kinds l hl⟩⟩
  | nested read prior _ kept _ _ kind ih =>
    refine ⟨.inner _ ih.1 prior.root, ?_⟩
    intro l hl
    have now := kept l hl
    rcases List.mem_cons.mp hl with rfl | rest
    · exact ⟨read.lookup, now, kind⟩
    · exact ⟨(ih.2 l rest).1, now, (ih.2 l rest).2.2⟩

theorem Source.allLive {es s p route o} (h : Source c es s p route o)
    (res : Resources c.machine) (l : Link) (hl : l ∈ route.links o) :
    c.machine.liveRoot l.obj (.frozen l.obj) = true :=
  res.live (h.chain.2 l hl).1 (h.chain.2 l hl).2.2

/-- A control selects the result of its own handle read. The containing
object can be borrowed, but that borrow cannot replace the final read. -/
structure Final where
  read : Read
  parent : Option (Route × ObjId)

def Selected (c : Context P) (es : List RowEvent) (v : Final) (o : ObjId) : Prop :=
  Crossing c es v.read o ∧
    match v.parent with
    | none => LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect v.read.access.place ∧
        ((∃ a n, v.read.access.place.root = .binding a n) ∨
          ∃ i, v.read.access.place.root = .state i ∧ i ∈ c.strand.reach.holding)
    | some (route, i) => Source c v.read.prior v.read.store v.read.access.place route i

theorem Selected.read {es v o} (sel : Selected c es v o) :
    ∃ q w, ReadIn (RowEvent.accesses es) q ∧ c.machine.store.get? q = some w ∧ o ∈ w.handleList :=
  ⟨_, _, sel.1.occurs.earlier sel.1.earlier, sel.1.lookup, List.mem_cons_self⟩

/-- These are projections of operand evaluations supplied by the source
correspondence, indexed by access ordinal and in written control order. -/
structure Operands where
  access : Nat → Option Evaluation
  control : List (ObjId × Final)
  target : Nat

def At (c : Context P) (es : List RowEvent) (ops : Operands) (prior : List Access) (p : Place) : Prop :=
  ∀ o, p.root = .frozen o → ∃ ev, ops.access prior.length = some ev ∧
    ev.use.before es ∧ RowEvent.accesses ev.use.prior = prior ∧ ev.use.access.place = p ∧ Checked c ev o

/-- Same non-frozen obligations as RowFacts. Only words take a live-root
premise. The control retains state liveness for each atomic target. -/
structure Rest (c : Context P) (env : Env) (es : List RowEvent) (ctl : Control P)
    (selection : Prop) : Prop where
  supplied : ctl.receivesValue env c.machine c.frame.origin = true
  origins : ∀ e ∈ es, e.validOrigin c.machine.store c.frame.act = true
  wordLive : RowPlaces.Uses (RowEvent.accesses es) ctl.guardWords
    (fun _ p => ∀ o, p.root = .word o → c.machine.liveRoot o p.root = true)
  words : RowPlaces.Uses (RowEvent.accesses es) ctl.guardWords
    (RowPlaces.WordRead c.machine c.strand c.frame)
  selectedControl : selection
  events : ∀ p ∈ RowEvent.places es, LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect p
  control : ∀ p ∈ ctl.places, LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect p
  arguments : ∀ v ∈ ctl.passes, ∀ p ∈ v.sources c.machine.store (ctl.argumentReads c.machine c.frame es),
    LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect p

variable {es : List RowEvent} {ctl : Control P} {env : Env} {ops : Operands}

theorem oldRow (h : RowPlaces.RowFacts c.machine c.strand c.frame env es ctl) :
    Rest c env es ctl (ctl.handleSelected c.machine
      (SelectsHandle c.machine.store c.strand c.frame (ReadIn (RowEvent.accesses es)))) := by
  refine ⟨h.supplied, h.origins, ⟨?_, ?_⟩, h.words, h.selected, h.events, h.control, h.arguments⟩
  · intro pre a rest eq o root
    simpa [RowPlaces.Live, root] using h.live.1 pre a rest eq
  · intro p hp o root
    simpa [RowPlaces.Live, root] using h.live.2 p hp

def Controls (c : Context P) (es : List RowEvent) (ops : Operands) (o : ObjId) : Prop :=
  ∃ v, (o, v) ∈ ops.control ∧ Selected c es v o

/-- The source chooses the target position before erasing it from
the list beside the target. Only the lifetime projection uses held. -/
def Matches (ops : Operands) : Control P → Prop
  | .atomicBegin o header _ => ∃ left right : List ObjId, ops.target = left.length ∧
      ops.control.map Prod.fst = left ++ o :: right ∧ header.beside = left ++ right
  | .share o _ _ => ops.control.map Prod.fst = [o]
  | _ => ops.control = []

structure Ordered (c : Context P) (es : List RowEvent) (ctl : Control P) (ops : Operands) : Prop where
  matchesControl : Matches ops ctl
  selections : ∀ x ∈ ops.control, Selected c es x.2 x.1
  order : ops.control.Pairwise fun a b =>
    (RowEvent.accesses a.2.read.prior).length < (RowEvent.accesses b.2.read.prior).length
  live : ctl.handleSelected c.machine (fun _ => True)

theorem Ordered.project (h : Ordered c es ctl ops) :
    ctl.handleSelected c.machine (Controls c es ops) := by
  have one : ∀ i ∈ ops.control.map Prod.fst, Controls c es ops i := by
    intro i hi
    obtain ⟨⟨o,v⟩, mem, rfl⟩ := List.mem_map.mp hi
    exact ⟨v, mem, h.selections _ mem⟩
  have targets := h.matchesControl
  cases ctl with
  | share o _ _ =>
    change ops.control.map Prod.fst = [o] at targets
    exact one o (by rw [targets]; simp)
  | atomicBegin o header _ =>
    obtain ⟨left, right, _, ids, beside⟩ := targets
    intro i hi
    refine ⟨one i ?_, (h.live i hi).2⟩
    rw [Atomic.mem_held, beside, List.mem_append] at hi
    rw [ids, List.mem_append, List.mem_cons]
    exact hi.elim (fun eq => .inr (.inl eq)) (fun x => x.imp_right Or.inr)
  | _ => trivial

structure LocalRow (c : Context P) (env : Env) (es : List RowEvent) (ctl : Control P)
    (ops : Operands) : Prop extends Rest c env es ctl (Ordered c es ctl ops) where
  frozen : RowPlaces.Uses (RowEvent.accesses es) ctl.guardWords (At c es ops)
  live : RowPlaces.Uses (RowEvent.accesses es) ctl.guardWords (RowPlaces.Live c.machine)

theorem compose (res : Resources c.machine) (other : Rest c env es ctl (Ordered c es ctl ops))
    (reads : RowPlaces.Uses (RowEvent.accesses es) ctl.guardWords (At c es ops)) :
    LocalRow c env es ctl ops := by
  have one (pre p) (a : At c es ops pre p)
      (word : ∀ o, p.root = .word o → c.machine.liveRoot o p.root = true) :
      RowPlaces.Live c.machine pre p := by
    cases root : p.root with
    | frozen o =>
      obtain ⟨ev, _, _, rfl, rfl, h⟩ := a o root
      exact h.live res
    | word o => simpa [RowPlaces.Live, root] using word o root
    | _ => simp [RowPlaces.Live, root]
  exact ⟨other, reads, fun pre a rest eq => one _ _ (reads.1 pre a rest eq)
    (other.wordLive.1 pre a rest eq), fun p hp => one _ _ (reads.2 p hp) (other.wordLive.2 p hp)⟩

/-- Read the local obligations at the member installed by this precise
launch. The source proof supplies the batch-specific evaluated operands
and the non-frozen clauses for the successful first row. -/
theorem atBirth {Q : Type} {code : Started SiteCode} {J : Judges Q} {V : SourcePt → SiteView Q}
    {den : Denotes Q} {endpt b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    (birth : MemberEntry.BirthFacts code env J V den endpt y k b)
    {st : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
    {out : Store} {control : Control SourcePt}
    (here : b.strand? y = some st) (frames : st.frames = f :: fs)
    (ran : execRow st.reach (Code.rowAt code f.point f.act) b.store [] = .ok out es control)
    (inputs : ∀ u s, MemberEntry.Edge code env J V endpt u b s y k →
      ∀ parent g entries cells next, MemberEntry.SourceBatch code u b parent g entries cells next →
      parent.id = s → k.index < entries.length →
      y = g.origin ++ [(u.counts g.origin).started + k.index] →
      b.strand? y = some st → st.frames = f :: fs →
      execRow st.reach (Code.rowAt code f.point f.act) b.store [] = .ok out es control →
      let x : Context SourcePt := ⟨b, st, f, Code.rowAt code f.point f.act⟩
      Rest x env es control (Ordered x es control ops) ∧
      RowPlaces.Uses (RowEvent.accesses es) control.guardWords (At x es ops)) :
    LocalRow ⟨b, st, f, Code.rowAt code f.point f.act⟩ env es control ops := by
  obtain ⟨u, s, edge⟩ := birth.launch
  obtain ⟨ms, p, j, run, last, lt, atU, atB⟩ := edge.history
  obtain ⟨_, parent, g, entries, cells, next, id, launch, batch⟩ :=
    edge.indexed ms p j run last lt atU atB
  have child := launch.id
  rw [atU] at child
  obtain ⟨other, reads⟩ := inputs u s edge parent g entries cells next batch id launch.index child
    here frames ran
  exact compose ⟨birth.live, birth.counted⟩ other reads

end Kernel.FrozenBorrow
