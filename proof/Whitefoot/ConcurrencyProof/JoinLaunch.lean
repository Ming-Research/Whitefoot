module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.StateProof.Basics
public import Whitefoot.ConcurrencyProof.StorePut

/-! # Correspondence of child strands and frames on the starter (#1127)

The two launch functions use the same sequence of origins. Their entries
come from running the same row with agreement on the places it reads.
-/

@[expose] public section


namespace Kernel
namespace Launch

open StorePut

variable {C P Q : Type} {m n u : Machine P} {o s : StrandId}

/-- The bindings a launch gives an activation. -/
abbrev Args := List (String × Held)
/-- A site's entries: each one's point and its bindings. -/
abbrev Entries (P : Type) := List (P × Args)

private theorem countsSet (m : Machine P) (o : StrandId) (c : Counts) (x : StrandId) :
    (m.setCounts o c).counts x = if x = o then c else m.counts x := by
  by_cases eq : x = o
  · subst x
    simp [Machine.counts, Machine.setCounts]
  · have kept := own_find?_filter_of_keeps (fun e : StrandId × Counts => e.1 != o)
      (fun e => e.1 == x) (fun e he => by simp [beq_iff_eq.mp he, eq]) m.origins
    simp [Machine.counts, Machine.setCounts, eq, Ne.symm eq, kept]

private theorem emitCounts (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).counts = m.counts := by
  funext x
  simp only [Machine.counts, Machine.emit_origins]

private theorem emitMembers (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).members = m.members := by
  unfold Machine.emit
  split <;> rfl

private theorem emitEnded (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

/-! ## Bindings in one new activation -/

def writeArg (a : ActId) (t : Store) (arg : String × Held) :=
  t.setRoot (.binding a arg.1) (some arg.2)

private theorem bindActs (t : Store) (a : ActId) (args : Args) :
    (bindArgs t a args).acts = a :: t.acts := by
  suffices ∀ v : Store, (args.foldl (writeArg a) v).acts = v.acts from
    this (t.beginActivation a)
  induction args with
  | nil => intro v; rfl
  | cons arg args ih =>
    intro v
    rw [List.foldl_cons, ih]
    rfl

private theorem foldOther (t : Store) (a : ActId) (r : Root) (args : Args)
    (apart : ∀ arg ∈ args, r ≠ .binding a arg.1) :
    (args.foldl (writeArg a) t).root? r = t.root? r := by
  induction args generalizing t with
  | nil => rfl
  | cons arg args ih =>
    rw [List.foldl_cons, ih _ (fun b h => apart b (List.mem_cons_of_mem _ h))]
    exact Store.root?_setRoot_other _ _ (apart arg (by simp))

private theorem bindOther (t : Store) (a b : ActId) (name : String) (args : Args) (ne : b ≠ a) :
    (bindArgs t a args).root? (.binding b name) = t.root? (.binding b name) :=
  foldOther (t.beginActivation a) a _ args (by intros; simp [ne])

private theorem foldSame (t v : Store) (a : ActId) (name : String) (args : Args)
    (prior : t.root? (.binding a name) = v.root? (.binding a name)) :
    (args.foldl (writeArg a) t).root? (.binding a name) =
      (args.foldl (writeArg a) v).root? (.binding a name) := by
  induction args generalizing t v with
  | nil => exact prior
  | cons arg args ih =>
    apply ih
    unfold writeArg
    by_cases e : name = arg.1
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · have ne : Root.binding a name ≠ .binding a arg.1 := by simp [e]
      rw [Store.root?_setRoot_other _ _ ne, Store.root?_setRoot_other _ _ ne, prior]

/-- The bindings of a member's copies: each starts as `Cell.initialCopy` says,
and one that starts holding nothing has none. -/
def copies (cells : List Cell) : Args :=
  ((List.range cells.length).zip cells).filterMap fun (i, cl) =>
    cl.initialCopy.map fun h => (copyName i, h)

/-- Each copy has a reserved name. -/
theorem copyNames (cells : List Cell) (arg : String × Held) (h : arg ∈ copies cells) :
    arg.1.startsWith copyPrefix = true := by
  obtain ⟨⟨i, cl⟩, _, e⟩ := List.mem_filterMap.mp h
  change cl.initialCopy.map (fun v => (copyName i, v)) = some arg at e
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
  change (copyPrefix ++ toString i).startsWith copyPrefix = true
  rw [String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

/-- Binding arguments none of which has a name leaves that name as it was. -/
theorem bindAbsent (t : Store) (a : ActId) (name : String) (args : Args)
    (absent : ∀ arg ∈ args, arg.1 ≠ name) :
    (bindArgs t a args).root? (.binding a name) = t.root? (.binding a name) :=
  foldOther (t.beginActivation a) a _ args fun arg h eq => absent arg h (Root.binding.inj eq).2.symm

private theorem copyIndex (cells : List Cell) (arg : String × Held) (h : arg ∈ copies cells) :
    ∃ i, i < cells.length ∧ arg.1 = copyName i := by
  obtain ⟨⟨i, cl⟩, mem, e⟩ := List.mem_filterMap.mp h
  change cl.initialCopy.map (fun v => (copyName i, v)) = some arg at e
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨i, List.mem_range.mp (List.of_mem_zip mem).1, rfl⟩

/-- Binding `args ++ extra` leaves a name that `extra` does not bind where
binding `args` into the empty store leaves it. -/
private theorem boundNe (t : Store) (a : ActId) (args extra : Args) (name : String)
    (ne : ∀ arg ∈ extra, arg.1 ≠ name)
    (empty : t.root? (.binding a name) = none) :
    (bindArgs t a (args ++ extra)).root? (.binding a name) =
      (bindArgs {} a args).root? (.binding a name) := by
  change ((args ++ extra).foldl (writeArg a) (t.beginActivation a)).root? _ = _
  rw [List.foldl_append, foldOther]
  · exact foldSame (t.beginActivation a) (({} : Store).beginActivation a) a name args empty
  · intro arg h eq
    exact ne arg h ((Root.binding.inj eq).2).symm

/-- A name no earlier root holds binds the same in any starting store. -/
private theorem bindSame (t : Store) (a : ActId) (name : String) (args : Args)
    (empty : t.root? (.binding a name) = none) :
    (bindArgs t a args).root? (.binding a name) =
      (bindArgs {} a args).root? (.binding a name) :=
  foldSame (t.beginActivation a) (({} : Store).beginActivation a) a name args empty

/-! ## What either launch adds at each index -/

/-- The keys of `len` members of a site from entry `k` on, the first being its
origin's child number `d`. -/
def records (o : StrandId) (site : Nat) (taken : Bool) :
    Nat → Nat → Nat → List (StrandId × MemberKey)
  | _, _, 0 => []
  | d, k, len + 1 =>
    (o ++ [d], ⟨o, site, k, taken⟩) :: records o site taken (d + 1) (k + 1) len

/-- The key at an index. -/
theorem recordAt (o : StrandId) (site : Nat) (taken : Bool) (d k len j : Nat)
    (hj : j < len) :
    (records o site taken d k len)[j]? =
      some (o ++ [d + j], ⟨o, site, k + j, taken⟩) := by
  induction len generalizing d k j with
  | zero => omega
  | succ len ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [records, List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1] using
        ih (d + 1) (k + 1) j (by omega)

/-- There is one key per entry. -/
theorem recordSize (o : StrandId) (site : Nat) (taken : Bool) (d k len : Nat) :
    (records o site taken d k len).length = len := by
  induction len generalizing d k <;> simp_all [records]

/-- The counts after `len` more children. -/
def bump (c : Counts) (len : Nat) : Counts := { c with started := c.started + len }

/-- What a launch's loop over the entries `es` makes of `m`, from entry `k` on:
the counts, the exact members and activations, and each binding. -/
structure Batch (m n : Machine P) (o : StrandId) (site k : Nat)
    (taken : Bool) (es : Entries P) (extra : Args) : Prop where
  count : n.counts o = bump (m.counts o) es.length
  other : ∀ x, x ≠ o → n.counts x = m.counts x
  members : n.members = m.members ++ records o site taken (m.counts o).started k es.length
  acts : ∀ a, a ∈ n.store.acts ↔ a ∈ m.store.acts ∨
    ∃ j, j < es.length ∧ a = (o ++ [(m.counts o).started + j], 0)
  roots : RootsExist m.store → RootsExist n.store
  keep : ∀ r, (∀ j, j < es.length → ∀ name, r ≠ .binding (o ++ [(m.counts o).started + j], 0) name) →
    n.store.root? r = m.store.root? r
  args : ∀ j e, es[j]? = some e → ∀ name : String,
    let a : ActId := (o ++ [(m.counts o).started + j], 0)
    m.store.root? (.binding a name) = none →
      n.store.root? (.binding a name) = (bindArgs {} a (e.2 ++ extra)).root? (.binding a name)
  record : n.record = m.record
  ended : n.ended = m.ended

variable {site k : Nat} {taken : Bool} {es : Entries P} {extra : Args}

theorem Batch.nil (m : Machine P) (o : StrandId) (site k : Nat) (taken : Bool) :
    Batch m m o site k taken [] extra := by
  constructor <;> simp [records, bump]

theorem Batch.cons {e : P × Args}
    (count : u.counts o = bump (m.counts o) 1)
    (other : ∀ x, x ≠ o → u.counts x = m.counts x)
    (members : u.members = m.members ++ [(o ++ [(m.counts o).started], ⟨o, site, k, taken⟩)])
    (store : u.store = bindArgs m.store (o ++ [(m.counts o).started], 0) (e.2 ++ extra))
    (record : u.record = m.record) (ended : u.ended = m.ended)
    (tail : Batch u n o site (k + 1) taken es extra) :
    Batch m n o site k taken (e :: es) extra := by
  have offset (j : Nat) : (u.counts o).started + j = (m.counts o).started + (j + 1) := by
    rw [count]; simp only [bump]; omega
  have apart (j : Nat) : ((o ++ [(m.counts o).started], 0) : ActId) ≠
      (o ++ [(u.counts o).started + j], 0) := by
    simp [offset]
  refine ⟨?_, fun x h => (tail.other x h).trans (other x h), ?_, ?_,
    ?_, ?_, ?_, tail.record.trans record,
    tail.ended.trans ended⟩
  · rw [tail.count, count]
    simp [bump, Nat.add_assoc, Nat.add_comm 1]
  · rw [tail.members, members, count, List.length_cons, records, List.append_assoc]
    rfl
  · intro a
    rw [tail.acts, store, bindActs, List.mem_cons, List.length_cons]
    constructor
    · rintro ((rfl | h) | ⟨j, hj, rfl⟩)
      · exact .inr ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact .inl h
      · exact .inr ⟨j+1, Nat.succ_lt_succ hj, by rw [offset]⟩
    · rintro (h | ⟨_ | j, hj, rfl⟩)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr ⟨j, Nat.lt_of_succ_lt_succ hj, by rw [offset]⟩
  · intro h
    apply tail.roots
    rw [store]
    exact h.bind _ _
  · intro r away
    rw [tail.keep, store]
    · exact PlaceFrame.bind_root _ _ _ _ (away 0 (Nat.zero_lt_succ _))
    intro j hj
    rw [offset]
    exact away _ (Nat.succ_lt_succ hj)
  · intro j x hx name
    dsimp only
    cases j with
    | zero =>
      have eq : e = x := Option.some.inj hx
      subst x
      intro empty
      change n.store.root? (.binding (o ++ [(m.counts o).started], 0) name) = _
      rw [tail.keep (.binding (o ++ [(m.counts o).started], 0) name)
        (fun j _ _ h => apart j (Root.binding.inj h).1), store]
      exact bindSame _ _ name _ empty
    | succ j =>
      intro empty
      have h := tail.args j x hx name
      dsimp only at h
      rw [offset] at h
      apply h
      rw [store, bindOther]
      · exact empty
      · rw [← offset]
        exact (apart j).symm

/-- The output of one constructor per entry, in entry order. -/
def column {α : Type} (project : Nat → P × Args → α) : Nat → Entries P → List α
  | _, [] => []
  | d, e :: rest => project d e :: column project (d + 1) rest

/-- A column has one output per entry. -/
theorem columnSize {α : Type} (project : Nat → P × Args → α) (d : Nat) (es : Entries P) :
    (column project d es).length = es.length := by
  induction es generalizing d <;> simp_all [column]

/-- The output at an entry's index. -/
theorem columnAt {α : Type} (project : Nat → P × Args → α) (d : Nat)
    {j : Nat} {e : P × Args} (h : es[j]? = some e) :
    (column project d es)[j]? = some (project (d + j) e) := by
  induction es generalizing d j with
  | nil => simp at h
  | cons a es ih =>
    cases j with
    | zero =>
      cases Option.some.inj h
      rfl
    | succ j =>
      rw [column, List.getElem?_cons_succ, ih (d+1) (j := j) h]
      rw [show d + 1 + j = d + j.succ by omega]

/-- Each output of a column is an entry's. -/
theorem columnMem {α : Type} {project : Nat → P × Args → α} {d : Nat} {v : α}
    (h : v ∈ column project d es) :
    ∃ j e, es[j]? = some e ∧ v = project (d + j) e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [columnSize] at lt
  have he := List.getElem?_eq_getElem lt
  exact ⟨j, _, he, Option.some.inj (hj.symm.trans (columnAt project d he))⟩

/-- The strand of a site's entry, or its origin where it is executed in order. -/
def childId (o : StrandId) (d : Nat) (_ : P × Args) := o ++ [d]

/-- The first frame of an entry. -/
def childFrame (o : StrandId) (d : Nat) (e : P × Args) : Frame P :=
  { point := e.1, act := (o ++ [d], 0), origin := o ++ [d] }

/-- The strand a taken launch gives an entry. -/
def childStrand (s o : StrandId) (cells : List Cell) (r : StrandReach)
    (d : Nat) (e : P × Args) : Strand P :=
  let z := o ++ [d]
  { id := z, frames := [childFrame o d e], member := true, starter := s,
    redirect := (((List.range cells.length).zip cells).map fun (i, cl) =>
      (cl.places, copyPlace (z, 0) i)) ++ r.redirect,
    within := r.holding, withinReadOnly := r.readOnly }

private theorem started (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (es : Entries P) :
    let out := startMembers m s o site cells r k es
    Batch m out.1 o site k true es (copies cells) ∧
    out.1.strands = m.strands ++ column (childStrand s o cells r) (m.counts o).started es ∧
    out.2 = column (childId o) (m.counts o).started es := by
  induction es generalizing m k with
  | nil => exact ⟨Batch.nil _ _ _ _ _, (List.append_nil _).symm, rfl⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    let c := m.counts o
    let z := o ++ [c.started]
    let a : ActId := (z, 0)
    let t := childStrand s o cells r c.started (entry, args)
    let v : Machine P :=
      { m with store := bindArgs m.store a (args ++ copies cells),
               strands := m.strands ++ [t], members := m.members ++ [(z, ⟨o, site, k, true⟩)] }
    let u := (v.setCounts o (bump c 1)).emit s (.start z :: bindEvents a args)
    have count : u.counts o = bump (m.counts o) 1 := by
      unfold u
      rw [emitCounts, countsSet, ite_eq_left rfl]
    have other (x : StrandId) (ne : x ≠ o) : u.counts x = m.counts x := by
      unfold u
      rw [emitCounts, countsSet, ite_eq_right ne]
      rfl
    obtain ⟨tail, strands, ids⟩ := ih u (k + 1)
    simp only [startMembers]
    refine ⟨Batch.cons count other ?_ ?_ ?_ ?_ tail, ?_, ?_⟩
    · exact emitMembers _ _ _
    · exact Machine.emit_store _ _ _
    · exact Machine.emit_record _ _ _
    · exact emitEnded _ _ _
    · have push : u.strands = m.strands ++ [t] := Machine.emit_strands _ _ _
      rw [count, push, List.append_assoc] at strands
      exact strands
    · rw [count] at ids
      exact congrArg (List.cons z) ids

private theorem ordered (m : Machine P) (o : StrandId) (site k : Nat) (es : Entries P) :
    let out := inOrderMembers m o site k es
    Batch m out.1 o site k false es [] ∧ out.1.strands = m.strands ∧
    out.2 = column (childFrame o) (m.counts o).started es := by
  induction es generalizing m k with
  | nil => exact ⟨Batch.nil _ _ _ _ _, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨entry, args⟩ := e
    let c := m.counts o
    let z := o ++ [c.started]
    let v : Machine P :=
      { m with store := bindArgs m.store (z, 0) args,
               members := m.members ++ [(z, ⟨o, site, k, false⟩)] }
    let u := v.setCounts o (bump c 1)
    have count : u.counts o = bump (m.counts o) 1 := by
      unfold u
      rw [countsSet, ite_eq_left rfl]
    have other (x : StrandId) (ne : x ≠ o) : u.counts x = m.counts x := by
      unfold u
      rw [countsSet, ite_eq_right ne]
      rfl
    obtain ⟨tail, strands, frames⟩ := ih u (k + 1)
    simp only [inOrderMembers]
    refine ⟨Batch.cons count other rfl ?_ rfl rfl tail, strands, ?_⟩
    · simp only [List.append_nil]; rfl
    · rw [count] at frames
      exact congrArg (List.cons (childFrame o c.started (entry, args))) frames

/-! ## Reading a row after earlier writes in the same row -/

def SameOperands (events : List RowEvent) (a b : Store) : Prop :=
  ∀ access ∈ RowEvent.accesses events, a.get? access.place = b.get? access.place

theorem SameOperands.put {events : List RowEvent} {a b a' b' : Store}
    {p : Place} {x : Option Held} (same : SameOperands events a b)
    (left : a.put p x = some a') (right : b.put p x = some b') :
    SameOperands events a' b' :=
  fun access h => pairedPut left right (same access h)

theorem SameOperands.read {events : List RowEvent} {a b t final : Store} {v w : Held}
    {r : StrandReach} {row : Row P} {acc : List RowEvent} {access : Access}
    {value : Option Held} {ctl : Control P} (same : SameOperands events a b)
    (left : a.get? access.place = some v) (right : b.get? access.place = some w)
    (run : execRow r row t (acc ++ [.access access value]) = .ok final events ctl) :
    v = w := by
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
  have mem : access ∈ RowEvent.accesses events := by rw [eq]; simp [RowEvent.accesses]
  exact Option.some.inj (left.symm.trans ((same access mem).trans right))


private theorem rowControl {r : StrandReach} {row : Row P} {a b a' b' : Store}
    {acc evs log : List RowEvent} {actual solo : Control P}
    (left : execRow r row a acc = .ok a' evs actual)
    (right : execRow r row b acc = .ok b' log solo)
    (same : SameOperands log a b) :
    actual = solo ∧ ∀ q, Compared a b q → Compared a' b' q := by
  induction row generalizing a b acc with
  | outside => simp [execRow] at left
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at left right
    obtain ⟨rfl, _, eq⟩ := left
    obtain ⟨rfl, _, eq'⟩ := right
    exact ⟨eq.symm.trans eq', fun _ h => h⟩
  | read p k ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v _ hv
    split at right <;> try contradiction
    rename_i w _ hw
    cases same.read hv hw right
    exact ih _ left right same
  | consume p k mark ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v t validL hv put
    split at right <;> try contradiction
    rename_i w u valid hw put'
    cases same.read hv hw right
    obtain ⟨eq, keep⟩ := ih _ left right (same.put put put')
    exact ⟨eq, fun q h => keep q (h.put put put' validL valid)⟩
  | write p v next ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i t validL put
    split at right <;> try contradiction
    rename_i u valid put'
    obtain ⟨eq, keep⟩ := ih left right (same.put put put')
    exact ⟨eq, fun q h => keep q (h.put put put' validL valid)⟩
  | claim p update k ih =>
    rw [execRow] at left right
    split at left <;> try contradiction
    rename_i v validL hv
    split at right <;> try contradiction
    rename_i w valid hw
    split at right
    · rename_i no
      cases same.read hv hw right
      rw [no] at left
      exact ih _ left right same
    · rename_i x changed
      split at right <;> try contradiction
      rename_i u put'
      cases same.read hv hw right
      simp only [changed] at left
      split at left <;> try contradiction
      rename_i t put
      obtain ⟨eq, keep⟩ := ih _ left right (same.put put put')
      exact ⟨eq, fun q h => keep q (h.put put put' validL valid)⟩

private theorem putActs {a b : Store} {p : Place} {x : Option Held}
    (h : a.put p x = some b) : b.acts = a.acts := by
  unfold Store.put at h
  split at h
  · cases h; cases x <;> rfl
  · split at h <;> try contradiction
    all_goals
      obtain ⟨_, _, rfl⟩ := rel_map_some h
      rfl

private theorem rowFacts {r : StrandReach} {row : Row P} {a b : Store}
    {evs : List RowEvent} {ctl : Control P}
    (h : execRow r row a [] = .ok b evs ctl) :
    b.acts = a.acts ∧ ∀ x ∈ RowEvent.accesses evs,
      x.admitted r.holding = true ∨ x.admitted r.writeHolding = true := by
  refine execRow_induction _ _ _ _ _ _ h (fun t acc =>
    t.acts = a.acts ∧ ∀ x ∈ RowEvent.accesses acc,
      x.admitted r.holding = true ∨ x.admitted r.writeHolding = true) ⟨rfl, by simp [RowEvent.accesses]⟩ ?_
  intro row s acc x added next t _ advance _ prior
  constructor
  · refine Eq.trans ?_ prior.1
    cases advance with
    | read => rfl
    | consume _ _ _ put => exact putActs put
    | write _ _ put => exact putActs put
    | claim _ _ _ _ put =>
      split at put
      · cases put; rfl
      · exact putActs put
  · intro y hy
    have append : RowEvent.accesses (acc ++ added) = RowEvent.accesses acc ++ [x] := by
      rw [← advance.one_access]
      simp only [RowEvent.accesses, List.filterMap_append]
    rw [append, List.mem_append, List.mem_singleton] at hy
    rcases hy with old | rfl
    · exact prior.2 _ old
    cases advance with
    | read _ hd _ => exact .inl (Bool.and_eq_true_iff.mp hd).2
    | consume _ hd _ _ => exact .inr (Bool.and_eq_true_iff.mp hd).2
    | write _ hd _ => exact .inr (Bool.and_eq_true_iff.mp hd).2
    | claim _ hd _ _ _ => exact .inr (Bool.and_eq_true_iff.mp hd).2

private theorem selected {t : Strand P} {f : Frame P} {source : Place → Prop} {w : ObjId}
    (h : SelectsHandle n.store t f source w) :
    SelectsHandle n.store t f (fun _ => True) w := by
  induction h with
  | selected _ localTo get mem kind => exact .selected trivial localTo get mem kind
  | frozen _ _ root get mem ih => exact .frozen ih trivial root get mem

private theorem rowStorage {t : Strand P} {f : Frame P} {env : Env} {evs : List RowEvent}
    {row : Row P} {ctl : Control P} {store : Store} {a : Access}
    (run : execRow t.reach row n.store [] = .ok store evs ctl)
    (frame : f ∈ t.frames) (sources : RowSources env n t f evs ctl)
    (words : ∀ x ∈ RowEvent.accesses evs, x.shared = true → n.privateWord t.id x.place.root = true)
    (mem : a ∈ RowEvent.accesses evs) : MemberStorage n t a.place := by
  have allowed := (rowFacts run).2 a mem
  obtain ⟨prior, rest, eq⟩ := List.append_of_mem mem
  have source := sources.2.2.1.1 prior a rest eq
  unfold MemberStorage
  cases root : a.place.root with
  | state w =>
    rcases allowed with read | write
    · simpa [Access.admitted, root] using read
    · unfold StrandReach.writeHolding at write
      split at write <;> simp [Access.admitted, root] at write
      exact List.mem_of_mem_take write
  | frozen w =>
    simp only [HandleSource, root] at source
    exact ⟨f, frame, selected source.1⟩
  | word w =>
    have shared : a.shared = true := by
      simp [Access.shared, root]
      simp [Access.admitted, root] at allowed
      grind
    simp only [HandleSource, root] at source
    exact ⟨by simpa only [root] using words a mem shared, by simpa only [root] using source.2⟩
  | _ => trivial

/-! ## Allocation along a path -/

/-- The last component of an origin has already been issued by its parent.
Activation zero alone is no evidence of that fact. -/
def Used (m : Machine P) (z : StrandId) : Prop :=
  z = [] ∨ ∃ x i, z = x ++ [i] ∧ i < (m.counts x).started

/-- A child not yet issued is not used. -/
theorem Used.fresh {i : Nat} (le : (m.counts o).started ≤ i) :
    ¬ Used m (o ++ [i]) := by
  rintro (empty | ⟨x, j, eq, lt⟩)
  · simp at empty
  · have rev := congrArg List.reverse eq
    simp at rev
    obtain ⟨rfl, rfl⟩ := rev
    omega

def Wider (m n : Machine P) := ∀ z, Used m z → Used n z

private theorem wider (h : ∀ x, (m.counts x).started ≤ (n.counts x).started) : Wider m n := by
  rintro z (rfl | ⟨x, i, eq, lt⟩)
  · exact .inl rfl
  · exact .inr ⟨x, i, eq, Nat.lt_of_lt_of_le lt (h x)⟩

/-- Each frame runs in an origin already issued, at or below strand `s`. -/
def Frames (m : Machine P) (s : StrandId) (fs : List (Frame P)) : Prop :=
  ∀ f ∈ fs, Used m f.origin ∧ s <+: f.origin

/-- A strand's id and the origins of its frames are issued. -/
def Thread (m : Machine P) (t : Strand P) : Prop :=
  Used m t.id ∧ Frames m t.id t.frames

/-- What every machine an execution or a member's run alone reaches keeps:
it records its trace, its roots exist, and every activation and strand
belongs to an issued origin. -/
structure Valid (m : Machine P) : Prop where
  record : m.record = true
  roots : RootsExist m.store
  acts : ∀ a ∈ m.store.acts, Used m a.1
  strands : ∀ t ∈ m.strands, Thread m t

theorem initial [Code C P] (c : C) : Valid (Machine.start c) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro r h mem
    exact Machine.start_rootExists mem
  · intro a h
    exact .inl (Machine.start_acts h).1
  · intro t h
    cases List.mem_singleton.mp h
    refine ⟨.inl rfl, ?_⟩
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨.inl rfl, ⟨[], rfl⟩⟩

theorem Frames.cons {f : Frame P} {fs : List (Frame P)}
    (head : Used m f.origin ∧ s <+: f.origin) (tail : Frames m s fs) :
    Frames m s (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | h
  · exact head
  · exact tail g h

theorem Thread.later {t : Strand P} (ht : Thread m t) (h : Wider m n) : Thread n t :=
  ⟨h _ ht.1, fun f hf => ⟨h _ (ht.2 f hf).1, (ht.2 f hf).2⟩⟩

theorem Thread.goto {t : Strand P} (h : Thread m t) (next : P) :
    Thread m (t.goto next) := by
  cases eq : t.frames with
  | nil => simpa only [Strand.goto, eq] using h
  | cons f fs =>
    simp only [Strand.goto, eq]
    refine ⟨h.1, Frames.cons (h.2 f (by rw [eq]; simp)) ?_⟩
    exact fun g hg => h.2 g (by rw [eq]; exact List.mem_cons_of_mem _ hg)

theorem Valid.set (h : Valid m) (t : Strand P) (good : Thread m t) :
    Valid (m.setStrand t) := by
  refine ⟨h.record, h.roots, h.acts, ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  split
  · exact good
  · exact h.strands v hv

theorem Valid.noteLaunch (h : Valid m) (o : StrandId) (site : Nat) (pt : P) :
    Valid (m.noteLaunch o site pt) :=
  ⟨h.record, h.roots, h.acts, h.strands⟩

theorem Valid.commit (h : Valid m) (eff : List Effect) : Valid (commit m eff) :=
  ⟨h.record, h.roots, h.acts, h.strands⟩

/-- Intermediate operations that neither register members nor end execution. -/
structure Keeps (m n : Machine P) : Prop where
  valid : Valid n
  up : Wider m n
  members : n.members = m.members
  live : n.ended = m.ended
  log : m.trace.toList <+: n.trace.toList

namespace Keeps

private theorem refl (h : Valid m) : Keeps m m :=
  ⟨h, fun _ hx => hx, rfl, rfl, ⟨[], List.append_nil _⟩⟩

private theorem trans (a : Keeps m n) (b : Keeps n u) : Keeps m u :=
  ⟨b.valid, fun z h => b.up z (a.up z h), b.members.trans a.members,
    b.live.trans a.live, a.log.trans b.log⟩

private theorem emit (h : Keeps m n) (s : StrandId) (ks : List EvKind) :
    Keeps m (n.emit s ks) := by
  unfold Machine.emit
  split
  · exact ⟨⟨h.valid.record, h.valid.roots, h.valid.acts, h.valid.strands⟩, h.up, h.members, h.live,
      h.log.trans ⟨ks.map (fun k => ({ strand := s, kind := k, origin := n.originOf s } : Event)),
        by simp⟩⟩
  · rename_i off
    exact absurd h.valid.record off

private theorem set (h : Keeps m n) (t : Strand P) (ht : Thread m t) :
    Keeps m (n.setStrand t) :=
  ⟨h.valid.set t (ht.later h.up), h.up, h.members, h.live, h.log⟩

private theorem obj (h : Keeps m n) (x : ObjId) (ob : Obj) : Keeps m (n.setObj x ob) :=
  ⟨⟨h.valid.record, h.valid.roots, h.valid.acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem claims (h : Keeps m n) (xs : List Access) : Keeps m (n.noteClaims xs) := by
  induction xs generalizing n with
  | nil => exact h
  | cons a xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> try exact h
    split <;> first | exact h | exact h.obj _ _

private theorem store (h : Keeps m n) (v : Store) (roots : RootsExist v)
    (acts : ∀ a ∈ v.acts, Used n a.1) : Keeps m { n with store := v } :=
  ⟨⟨h.valid.record, roots, acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem put (h : Keeps m n) {p : Place} {v : Store} {x : Option Held}
    (ok : n.store.put p x = some v) (roots : RootsExist v) : Keeps m { n with store := v } :=
  h.store v roots (by rw [putActs ok]; exact h.valid.acts)

private theorem dropAll (h : Keeps m n) (acts : List ActId) : Keeps m (n.dropActivations acts) := by
  have fold : ∀ t : Store, RootsExist t →
      RootsExist (acts.foldl Store.dropActivation t) ∧
        ∀ a ∈ (acts.foldl Store.dropActivation t).acts, a ∈ t.acts := by
    induction acts with
    | nil => exact fun _ roots => ⟨roots, fun _ ha => ha⟩
    | cons x rest ih =>
      intro t roots
      obtain ⟨kept, sub⟩ := ih _ (roots.drop x)
      exact ⟨kept, fun a ha => (List.mem_filter.mp (sub a ha)).1⟩
  obtain ⟨roots, sub⟩ := fold n.store h.valid.roots
  exact ⟨⟨h.valid.record, roots, fun a ha => h.valid.acts a (sub a ha), h.valid.strands⟩, h.up,
    h.members, h.live, h.log⟩

private theorem dropOne (h : Keeps m n) (act : ActId) : Keeps m (n.dropActivation act) :=
  h.dropAll [act]

private theorem count (h : Keeps m n) (x : StrandId) (c : Counts)
    (le : (n.counts x).started ≤ c.started) : Keeps m (n.setCounts x c) := by
  have w : Wider n (n.setCounts x c) := by
    apply wider
    intro y
    rw [countsSet]
    split
    · subst y; exact le
    · exact Nat.le_refl _
  exact ⟨⟨h.valid.record, h.valid.roots, fun a ha => w _ (h.valid.acts a ha),
    fun t ht => (h.valid.strands t ht).later w⟩, fun z hz => w z (h.up z hz),
    h.members, h.live, h.log⟩

private theorem write (h : Keeps m n) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n s hs p v = .ok u) : Keeps m u := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t hd hp
  cases ok
  exact (h.put hp (h.valid.roots.of_access hd hp)).emit _ _

private theorem writes (h : Keeps m n) {hs : List ObjId} {pairs : List (Place × Held)}
    (ok : writePairs n s hs pairs = .ok u) : Keeps m u := by
  induction pairs generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨p, v⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i w hw
      exact ih (h.write hw) ok
    · cases ok

private theorem creation (h : Keeps m n) {hs : List ObjId} {x : ObjId} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : create n s hs x k walk v p = .ok u) : Keeps m u := by
  unfold create at ok
  refine Keeps.write (Keeps.emit ?_ _ _) ok
  exact ⟨⟨h.valid.record, h.valid.roots.set (by cases k <;> intros <;> rfl),
    h.valid.acts, h.valid.strands⟩, h.up, h.members, h.live, h.log⟩

private theorem shared (h : Keeps m n) {hs : List ObjId} {x : ObjId} {p : Place}
    (ok : share n s hs x p = .ok u) : Keeps m u := by
  unfold share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ((h.obj _ _).emit _ _).write ok

private theorem beginAtomic (h : Keeps m n) {xs : List ObjId}
    (ok : beginStatements n s xs = .ok u) : Keeps m u := by
  refine beginStatements_keeps (R := fun v => Keeps m v) (fun _ h ok => ?_) h ok
  unfold beginStatement at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact (h.obj _ _).emit _ _)

variable {ps : List Pending}

private theorem endOne (h : Keeps m n) {x : ObjId} {dest : Option Place}
    (ok : endHandle n s x dest = .ok (u, ps)) : Keeps m u := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; exact (h.obj _ _).emit _ _)

private theorem endMany (h : Keeps m n) {xs : List ObjId}
    (ok : endHandles n s xs = .ok (u, ps)) : Keeps m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons x xs ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i v a first
    split at ok <;> try contradiction
    rename_i w b rest
    cases ok
    exact ih (h.endOne first) rest

private theorem endAtomic (h : Keeps m n) {xs : List ObjId}
    (ok : completeStatement n s xs = .ok (u, ps)) : Keeps m u := by
  induction xs generalizing n ps with
  | nil => cases ok; exact h
  | cons x xs ih =>
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i v a first
    split at ok <;> try contradiction
    rename_i w b rest
    cases ok
    exact ih ((h.emit _ _).endOne first) rest

private theorem closed (h : Keeps m n) {hs : List ObjId} {handle dest : Place}
    (ok : close n s hs handle dest = .ok (u, ps)) : Keeps m u := by
  simp only [close] at ok
  split at ok <;> try contradiction
  rename_i x store hd _ _ put
  exact ((h.put put (h.valid.roots.of_access hd put)).emit _ _).endOne ok

private theorem released (h : Keeps m n) {p : Place} {walk : Owned → List ObjId}
    (ok : release walk n s p = .ok (u, ps)) : Keeps m u := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i v store hg hp
  have existsRoot : n.store.rootExists p.root = true := by
    cases he : n.store.root? p.root with
    | some x => exact h.valid.roots _ _ (ov_root?_mem he)
    | none => cases path : p.path <;> simp [Store.get?, path, he] at hg
  have changed := (h.put hp (h.valid.roots.put existsRoot hp)).emit s
    [.access {kind := .consume, place := p}]
  repeat' split at ok
  all_goals first | (cases ok; exact changed) | exact changed.endMany ok |
    exact (changed.emit _ _).endMany ok

private theorem life (h : Keeps m n) {x : ObjId} {dest : Option Place}
    (ok : endOfLife n s x dest = .ok (u, ps)) : Keeps m u := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have event := (h.obj x {ob with live := false}).emit s [.endOfLife x dest.isSome]
  cases dest <;> simp only at ok
  · split at ok <;> try contradiction
    cases ok
    exact event
  · split at ok <;> try contradiction
    rename_i hex
    simp [Store.placeExists] at hex
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i hp
    cases ok
    refine Keeps.emit (event.store _ ?_ ?_) _ _
    · exact event.valid.roots.put_after_removal hex.1.1 hp
    · rw [putActs hp]
      exact event.valid.acts

private theorem reduce (h : Keeps m n) {r : StrandReach} {acts : List ActId} {i : Nat}
    {cells : List Cell} (ok : reduceCells n s r acts i cells = .ok u) : Keeps m u := by
  refine reduceCells_keeps (R := Keeps m) ok (fun _ _ => h.emit _ _) (fun a b x _ h first => ?_)
  simp only [reduceCell] at first
  split at first
  · split at first <;> try contradiction
    split at first <;> try contradiction
    exact (h.emit _ _).write first
  · split at first
    · exact (h.emit _ _).write first
    · cases first; exact h.emit _ _

private theorem results (h : Keeps m n) {r : StrandReach} {ids : List StrandId}
    (ok : joinResults n s r ids = .ok u) : Keeps m u := by
  induction ids generalizing n with
  | nil => cases ok; exact h
  | cons id ids ih =>
    rw [joinResults] at ok
    split at ok <;> try exact ih h ok
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      rename_i v first
      exact ih (h.write first) ok
    · exact ih h ok

end Keeps

theorem Batch.up (batch : Batch m n o site k taken es extra) : Wider m n := by
  apply wider
  intro x
  by_cases eq : x = o
  · rw [eq, batch.count]
    exact Nat.le_add_right _ _
  · rw [batch.other x eq]; exact Nat.le_refl _

theorem Batch.issued (batch : Batch m n o site k taken es extra) {j : Nat}
    (lt : j < es.length) : Used n (o ++ [(m.counts o).started + j]) :=
  .inr ⟨o, _, rfl, by rw [batch.count]; exact Nat.add_lt_add_left lt _⟩

theorem Batch.valid (batch : Batch m n o site k taken es extra) (ok : Valid m)
    (threads : ∀ t ∈ n.strands, Thread n t) : Valid n := by
  refine ⟨batch.record.trans ok.record, batch.roots ok.roots, ?_, threads⟩
  intro a ha
  rcases (batch.acts a).mp ha with old | ⟨j, lt, rfl⟩
  · exact batch.up _ (ok.acts _ old)
  · exact batch.issued lt

theorem Batch.childThreads {cells : List Cell} {r : StrandReach}
    (batch : Batch m n o site k true es extra) (ok : Valid m)
    (strands : n.strands = m.strands ++ column (childStrand s o cells r) (m.counts o).started es) :
    Valid n := by
  apply batch.valid ok
  intro t h
  rw [strands] at h
  rcases List.mem_append.mp h with old | born
  · exact (ok.strands _ old).later batch.up
  obtain ⟨j, e, he, rfl⟩ := columnMem born
  have used := batch.issued (List.getElem?_eq_some_iff.mp he).1
  refine ⟨used, ?_⟩
  intro f hf
  cases List.mem_singleton.mp hf
  exact ⟨used, ⟨[], List.append_nil _⟩⟩

theorem Batch.frames (batch : Batch m n o site k false es extra) (pre : s <+: o) :
    Frames n s (column (childFrame o) (m.counts o).started es) := by
  intro f h
  obtain ⟨j, e, he, rfl⟩ := columnMem h
  exact ⟨batch.issued (List.getElem?_eq_some_iff.mp he).1,
    pre.trans ⟨_, rfl⟩⟩

private theorem orderTrace (m : Machine P) (o : StrandId) (site k : Nat) (es : Entries P) :
    (inOrderMembers m o site k es).1.trace = m.trace := by
  induction es generalizing m k with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨entry, args⟩ := pair
    rw [inOrderMembers]
    exact ih _ _

theorem Keeps.call (h : Valid m) {o : StrandId} (used : Used m o) (i : Nat)
    (args : Args) : Keeps m {m with store := bindArgs m.store (o, i) args} := by
  apply (Keeps.refl h).store _ (h.roots.bind _ _)
  intro a ha
  rw [bindActs] at ha
  rcases List.mem_cons.mp ha with rfl | old
  · exact used
  · exact h.acts _ old

private theorem spawn (h : Valid m) (o : StrandId) (entry : P) (args : Args) (dest : Option Place)
    (release : Option (Owned → List ObjId)) :
    let c := m.counts o
    let z := o ++ [c.started]
    let child : Strand P :=
      { id := z, frames := [{ point := entry, act := (z, 0), origin := z }], resultTo := dest,
        resultRelease := release }
    let before : Machine P :=
      { m with store := bindArgs m.store (z, 0) args, strands := m.strands ++ [child] }
    Keeps m (before.setCounts o (bump c 1)) := by
  intro c z child before
  let after := before.setCounts o (bump c 1)
  have up : Wider m after := by
    apply wider
    intro x
    unfold after
    rw [countsSet]
    split
    · subst x; exact Nat.le_succ _
    · exact Nat.le_refl _
  have issued : Used after z :=
    .inr ⟨o, _, rfl, by unfold after; rw [countsSet, ite_eq_left rfl]; exact Nat.lt_succ_self _⟩
  refine ⟨⟨h.record, h.roots.bind _ _, ?_, ?_⟩, up, rfl, rfl, ⟨[], List.append_nil _⟩⟩
  · intro a ha
    change a ∈ (bindArgs m.store (z, 0) args).acts at ha
    rw [bindActs] at ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact issued
    · exact up _ (h.acts _ old)
  · intro t ht
    rcases List.mem_append.mp ht with old | new
    · exact (h.strands _ old).later up
    rw [List.mem_singleton.mp new]
    refine ⟨issued, ?_⟩
    intro f hf
    cases List.mem_singleton.mp hf
    exact ⟨issued, ⟨[], List.append_nil _⟩⟩

/-- Only a taken overlap can introduce a new taken pair. Recover its
index from the entire suffix, without assuming unique machine histories. -/
structure ControlFacts (env : Env) (m n : Machine P) (t : Strand P) (f : Frame P)
    (ctl : Control P) : Prop where
  valid : Valid n
  keep : ∀ p ∈ m.members, p ∈ n.members ∨
    ∃ g : GuardAttempt P, g.child p.1 = true ∧ n.members = m.members.filter (fun x => !g.child x.1)
  birth : ∀ z key, (z, key) ∈ n.members → (z, key) ∉ m.members → key.taken = true →
    ∃ entries cells next, ctl = .overlap entries cells next ∧
      env.overlap f.origin (m.counts f.origin).sites = true ∧
      key.origin = f.origin ∧ key.site = (m.counts f.origin).sites ∧
      key.index < entries.length ∧ z ≠ []
  live : t.id ≠ [] → ctl.waits = false → n.ended = m.ended
  log : env.overlap f.origin (m.counts f.origin).sites = false → m.trace.toList <+: n.trace.toList

variable {env : Env} {t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {ctl : Control P} {accs : List Access} {eff e : List Effect}

theorem Keeps.control (h : Keeps m n) : ControlFacts env m n t f ctl := by
  refine ⟨h.valid, ?_, ?_, fun _ _ => h.live, fun _ => h.log⟩
  · rw [h.members]; exact fun _ hp => .inl hp
  · rw [h.members]; exact fun _ _ hp absent => (absent hp).elim

private theorem stopped (ok : Valid m) (status : List Held)
    (why : t.id = [] ∨ ctl.waits = true) :
    ControlFacts env m (({m with ended := some status} : Machine P).emit t.id [.ended]) t f ctl := by
  have valid : Valid ({m with ended := some status} : Machine P) :=
    ⟨ok.record, ok.roots, ok.acts, ok.strands⟩
  have endRun := (Keeps.refl valid).emit t.id [.ended]
  refine ⟨endRun.valid, ?_, ?_, ?_, fun _ => endRun.log⟩
  · rw [endRun.members]; exact fun _ h => .inl h
  · rw [endRun.members]; exact fun _ _ hp absent => (absent hp).elim
  · intro ne no
    rcases why with eq | waits
    · exact (ne eq).elim
    · rw [no] at waits; contradiction

/-- A waiting step that ends the execution registers no member. -/
private theorem endFacts {status : List Held} (k : Keeps ({ m with ended := some status } : Machine P) n)
    (waits : ctl.waits = true) : ControlFacts env m n t f ctl := by
  refine ⟨k.valid, ?_, ?_, ?_, fun _ => k.log⟩
  · intro p hp
    rw [k.members]
    exact .inl hp
  · intro z key mem absent _
    rw [k.members] at mem
    exact (absent mem).elim
  · intro _ no
    rw [waits] at no
    cases no

private theorem usedRetire {g : GuardAttempt P} {z : StrandId}
    (used : Used m z) (out : g.child z = false) : Used (g.retire m) z := by
  rcases used with rfl | ⟨o, i, rfl, lt⟩
  · exact .inl rfl
  have parent : g.child o = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have bad := StepWalk.child_below hit (List.prefix_append o [i])
    rw [out] at bad
    contradiction
  refine .inr ⟨o, i, rfl, ?_⟩
  rw [StepWalk.counts_retire, parent, ite_eq_right (by decide : ¬ false = true)]
  split
  · subst o
    apply Nat.lt_of_not_ge
    intro bound
    have bad := (StepWalk.child_iff g _).mpr ⟨i, bound, List.prefix_refl (g.origin ++ [i])⟩
    rw [out] at bad
    contradiction
  · exact lt

private theorem validRetire {g : GuardAttempt P} (ok : Valid m)
    (ready : g.canRetire m s = true) : Valid (g.retire m) := by
  simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at ready
  refine ⟨ok.record, ok.roots, ?_, ?_⟩
  · intro a ha
    apply usedRetire (ok.acts a ha)
    apply Bool.eq_false_iff.mpr
    intro hit
    have bad : m.store.acts.any g.localAct = true :=
      List.any_eq_true.mpr ⟨a, ha, by simp [GuardAttempt.localAct, hit]⟩
    rw [ready.1.2] at bad
    contradiction
  · intro z hz
    obtain ⟨old, out⟩ := List.mem_filter.mp hz
    have safe : g.child z.id = false := by simpa using out
    have prior := ok.strands z old
    refine ⟨usedRetire prior.1 safe, fun f hf => ⟨usedRetire (prior.2 f hf).1 ?_, (prior.2 f hf).2⟩⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    have bad : m.strands.any g.usesPrivate = true := by
      refine List.any_eq_true.mpr ⟨z, old, ?_⟩
      simp only [GuardAttempt.usesPrivate, safe, Bool.false_eq_true, ↓reduceIte]
      exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨f, hf, hit⟩))
    rw [ready.2] at bad
    contradiction

private theorem resumed {order : List StrandId} {dests : List Place} {caller : Strand P}
    (h : Keeps m u) (thread : Thread m caller)
    (step : resumeCaller order eff u caller dests = .next n e) :
    ControlFacts env m n t f ctl := by
  unfold resumeCaller at step
  split at step
  · rename_i g _
    split at step
    · rename_i test
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
      have origins : caller.frames.map Frame.origin = g.frames.map Frame.origin := test.1.2.2
      split at step <;> try contradiction
      unfold finishGuard at step
      split at step
      · cases step
      · rename_i answer reads evaluated
        let v := ({ u with store := u.store.setRoot g.result none } : Machine P).emit caller.id
          (g.resultEvents reads)
        have cut : Keeps m v :=
          (h.store (u.store.setRoot g.result none)
            (h.valid.roots.set (fun _ eq => by cases eq)) h.valid.acts).emit _ _
        simp only [settleGuard] at step
        split at step
        · cases step
          refine Keeps.control (Keeps.set (cut.emit _ _) _ ?_)
          exact thread
        · split at step
          · rename_i ready
            cases step
            have safe := ready
            simp only [GuardAttempt.canRetire, Bool.and_eq_true, Bool.not_eq_true'] at safe
            have id : g.child caller.id = false := safe.1.1.1.2
            have frames : Frames (g.retire v) caller.id g.frames := by
              intro q hq
              have mem : q.origin ∈ g.frames.map Frame.origin := List.mem_map.mpr ⟨q, hq, rfl⟩
              rw [← origins] at mem
              obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
              rw [← eq]
              refine ⟨usedRetire (cut.up _ (thread.2 r hr).1) ?_, (thread.2 r hr).2⟩
              rw [eq]
              apply Bool.eq_false_iff.mpr
              intro hit
              have bad : g.frames.any (fun x => g.child x.origin) = true :=
                List.any_eq_true.mpr ⟨q, hq, hit⟩
              rw [safe.1.1.2] at bad
              contradiction
            refine ⟨(validRetire cut.valid ready).set _ ⟨usedRetire (cut.up _ thread.1) id, frames⟩,
              ?_, ?_, fun _ _ => cut.live, fun _ => cut.log⟩
            · intro p hp
              change p ∈ v.members.filter (fun x => !g.child x.1) ∨ _
              cases hit : g.child p.1 with
              | false => exact .inl (List.mem_filter.mpr ⟨by rwa [cut.members], by simp [hit]⟩)
              | true => exact .inr ⟨g, hit, by rw [← cut.members]; rfl⟩
            · intro z key mem absent
              have old : (z, key) ∈ v.members := (List.mem_filter.mp mem).1
              rw [cut.members] at old
              exact (absent old).elim
          · cases step
    · cases step
      exact (h.set _ thread).control
  · cases step
    exact (h.set _ thread).control

private theorem returned {results : List Owned} (ok : Valid m) (id : Used m t.id)
    (rest : Frames m t.id fs)
    (step : applyControl env m t f fs (.ret results) accs eff = .next n e) :
    ControlFacts env m n t f (.ret results) := by
  have h := Keeps.refl ok
  simp only [applyControl] at step
  split at step
  · cases step
  split at step
  · rename_i root
    cases step
    exact stopped ok _ (.inl (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp root).1))
  cases fs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (cases step
         refine Keeps.control (Keeps.set h _ ?_)
         exact ⟨id, fun _ mem => by cases mem⟩)
      | (cases step
         refine Keeps.control (Keeps.set (h.write ‹_›) _ ?_)
         exact ⟨id, fun _ mem => by cases mem⟩)
      | (cases step
         have last : Keeps m (m.lastReturn t.id f.act) := by
           rcases Machine.lastReturn_cases m t.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
           · exact h
           · exact (h.emit _ _).dropOne f.act
         refine Keeps.control (Keeps.set last _ ?_)
         exact ⟨id, fun _ mem => by cases mem⟩)
  | cons g gs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
    repeat' (split at step <;> try (rename_i hc; simp at hc; done))
    all_goals first
      | (cases step; done)
      | (exact resumed (caller := {t with frames := g :: gs})
          (((h.emit _ _).dropOne f.act).writes ‹_›) ⟨id, rest⟩ step)

/-- The machine after its origin `o` reached one more site. -/
def incrementSite (m : Machine P) (o : StrandId) :=
  m.setCounts o {m.counts o with sites := (m.counts o).sites + 1}

private theorem incCount (m : Machine P) (o : StrandId) :
    (incrementSite m o).counts o = {m.counts o with sites := (m.counts o).sites + 1} := by
  rw [incrementSite, countsSet, ite_eq_left rfl]

private theorem overlap {entries : Entries P} {cells : List Cell} {next : P}
    (ok : Valid m) (ht : Thread m t) (head : Used m f.origin ∧ t.id <+: f.origin)
    (rest : Frames m t.id fs)
    (step : applyControl env m t f fs (.overlap entries cells next) accs eff = .next n e) :
    ControlFacts env m n t f (.overlap entries cells next) := by
  let o := f.origin
  let site := (m.counts o).sites
  let v := incrementSite m o
  have inc : Keeps m v := (Keeps.refl ok).count _ _ (Nat.le_refl _)
  simp only [applyControl] at step
  split at step
  · rename_i choice
    cases step
    obtain ⟨batch, strands, _⟩ := started v t.id o site cells t.reach 0 entries
    have valid := batch.childThreads inc.valid strands
    refine ⟨(valid.noteLaunch _ _ _).set _ ((ht.later inc.up).later batch.up), ?_, ?_,
      fun _ _ => batch.ended, fun no => by rw [choice] at no; contradiction⟩
    · intro p hp
      left
      change p ∈ (startMembers v t.id o site cells t.reach 0 entries).1.members
      rw [batch.members]
      exact List.mem_append_left _ hp
    · intro z key hz absent taken
      change (z, key) ∈ (startMembers v t.id o site cells t.reach 0 entries).1.members at hz
      rw [batch.members] at hz
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((List.mem_append.mp hz).resolve_left absent)
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [recordSize] at lt
      have eq := Option.some.inj (hj.symm.trans (recordAt _ _ _ _ _ _ j lt))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨entries, cells, next, rfl, choice, rfl, rfl, by simpa using lt, by simp⟩
  · cases step
    let out := inOrderMembers v o site 0 entries
    obtain ⟨batch, strands, frames⟩ := ordered v o site 0 entries
    have valid := batch.valid inc.valid (by
      rw [strands]
      exact fun x hx => (inc.valid.strands _ hx).later batch.up)
    let ks := (out.2.zip entries).flatMap fun (g, (_, args)) => bindEvents g.act args
    have noted : Keeps out.1 (out.1.emit t.id ks) := (Keeps.refl valid).emit _ _
    have up : Wider m out.1 := fun x hx => batch.up x (inc.up x hx)
    have stack : Frames out.1 t.id (out.2 ++ {f with point := next} :: fs) := by
      have added := batch.frames head.2
      change out.2 = _ at frames
      rw [frames]
      intro g hg
      rcases List.mem_append.mp hg with a | b
      · exact added _ a
      · have old : Frames m t.id ({f with point := next} :: fs) := Frames.cons head rest
        exact ⟨up _ (old g b).1, (old g b).2⟩
    have members : (out.1.emit t.id ks).members =
        m.members ++ records o site false (v.counts o).started 0 entries.length :=
      noted.members.trans batch.members
    refine ⟨(noted.valid.noteLaunch _ _ _).set _ (Thread.later (t := {t with frames := out.2 ++ {f with point := next} :: fs})
      ⟨up _ ht.1, stack⟩ noted.up), ?_, ?_, fun _ _ => noted.live.trans batch.ended, ?_⟩
    · intro p hp
      left
      change p ∈ (out.1.emit t.id ks).members
      rw [members]; exact List.mem_append_left _ hp
    · intro z key hz absent taken
      change (z, key) ∈ (out.1.emit t.id ks).members at hz
      rw [members] at hz
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ((List.mem_append.mp hz).resolve_left absent)
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [recordSize] at lt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans (recordAt _ _ _ _ _ _ j lt)))
      cases taken
    · intro _
      have eq : out.1.trace = m.trace := orderTrace v o site 0 entries
      rw [← eq]
      exact noted.log

private theorem writeCount {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m s hs p v = .ok n) : n.counts = m.counts := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  exact emitCounts _ _ _

private theorem control (ok : Valid m) (ht : Thread m t) (frames : t.frames = f :: fs)
    (step : applyControl env m t f fs ctl accs eff = .next n e) :
    ControlFacts env m n t f ctl := by
  have head := ht.2 f (by rw [frames]; simp)
  have rest : Frames m t.id fs := fun g hg => ht.2 g (by rw [frames]; exact List.mem_cons_of_mem _ hg)
  have here : ∀ next, Thread m {t with frames := {f with point := next} :: fs} :=
    fun _ => ⟨ht.1, Frames.cons head rest⟩
  have h := Keeps.refl ok
  cases ctl with
  | ret => exact returned ok ht.1 rest step
  | overlap => exact overlap ok ht head rest step
  | endExecution fn args status dest =>
    simp only [applyControl] at step
    split at step
    · contradiction
    · cases step
      have valid : Valid ({ m with ended := some [status] } : Machine P) :=
        ⟨ok.record, ok.roots, ok.acts, ok.strands⟩
      refine endFacts (((Keeps.refl valid).emit t.id _).count f.origin _ ?_) rfl
      rw [emitCounts]
      exact Nat.le_refl _
  | goto next =>
    cases step
    exact (h.set _ (here next)).control
  | call entry args dests next =>
    simp only [applyControl] at step
    cases step
    refine Keeps.control (Keeps.set (Keeps.count ((Keeps.call ok head.1 _ args).emit _ _) _ _ ?_)
      _ ⟨ht.1, Frames.cons head (here next).2⟩)
    rw [emitCounts]; exact Nat.le_refl _
  | tail entry args rel =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         refine Keeps.control (Keeps.set (Keeps.count ((Keeps.call ok head.1 _ args).emit _ _) _ _ ?_)
           _ ⟨ht.1, Frames.cons head rest⟩)
         rw [emitCounts]; exact Nat.le_refl _)
  | start entry args dest next release =>
    simp only [applyControl] at step
    cases step
    refine Keeps.control (Keeps.set ((spawn ok f.origin entry args dest release).emit _ _) _ ?_)
    exact ⟨ht.1, Frames.cons head rest⟩
  | join | joinOne =>
    simp only [applyControl] at step
    try split at step <;> try contradiction
    cases step
    refine Keeps.control (Keeps.set h _ ?_)
    exact ⟨ht.1, Frames.cons head rest⟩
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u created
    cases step
    refine Keeps.control (Keeps.set ((h.creation created).count _ _ ?_) _ (here next))
    unfold create at created
    rw [writeCount created, emitCounts]
    exact Nat.le_refl _
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u shared
    cases step
    exact ((h.shared shared).set _ (here next)).control
  | close handle dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u ps closed
    cases step
    refine Keeps.control (Keeps.set (h.closed closed) _ ?_)
    exact here next
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    refine Keeps.control (Keeps.set ?_ _ (here next))
    split
    · exact h
    · exact h.emit _ _
  | atomicBegin =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i u begun
    cases step
    refine Keeps.control (Keeps.set (h.beginAtomic begun) _ ?_)
    exact ht
  | atomicEnd next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u ps ended
    cases step
    refine Keeps.control (Keeps.set (h.endAtomic ended) _ ?_)
    exact here next
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step
         refine Keeps.control (Keeps.set ((h.count _ _ ?_).emit _ _) _ (here next))
         exact Nat.le_refl _)
      | (cases step
         refine Keeps.control
           (Keeps.set ((((h.count _ _ ?_).emit _ _).writes ‹_›).write ‹_›) _ (here next))
         exact Nat.le_refl _)
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i u written
    cases step
    refine Keeps.control (Keeps.set ((h.write written).count _ _ ?_) _ (here next))
    rw [writeCount written]; exact Nat.le_refl _

private theorem pending {owed : Pending} (ok : Valid m) (ht : Thread m t)
    (step : pendingStep m t owed = .next n e) : Keeps m n := by
  cases owed <;> simp only [pendingStep] at step <;> split at step <;> try contradiction
  · rename_i u ps run
    cases step
    exact ((Keeps.refl ok).released run).set _ ht
  · rename_i u ps run
    cases step
    exact ((Keeps.refl ok).life run).set _ ht
  · cases step
    exact (((Keeps.refl ok).emit _ _).dropAll _).set _ ht

private theorem atomic {i : ObjId} {header : Atomic} {seen : List (Held × Nat)}
    {next : P} (ok : Valid m) (step : atomicStep m t i header seen next = .next n e)
    (ht : Thread m t) : Keeps m n := by
  have h := Keeps.refl ok
  simp only [atomicStep] at step
  split at step
  · split at step <;> try contradiction
    cases step
    exact (h.emit _ _).set _ ht
  · split at step <;> try contradiction
    split at step <;> try contradiction
    · split at step <;> try contradiction
      split at step <;> try contradiction
      cases step
      refine Keeps.set h _ ?_
      apply Thread.goto
      exact ht
    · split at step <;> try contradiction
      · cases step
        refine Keeps.set (h.emit _ _) _ ?_
        apply Thread.goto
        exact ht
      · split at step <;> try contradiction
        cases step
        exact h.set _ ht

private theorem afterRow {row : Row P} {r : StrandReach} {store : Store} {evs : List RowEvent}
    (ok : Valid m) (run : execRow r row m.store [] = .ok store evs ctl) (s : StrandId) :
    (w : WindowStamp) → Keeps m (m.afterStampedRow s store evs w) := by
  intro w
  rw [Machine.afterStampedRow_eq]
  have a := (Keeps.refl ok).store store (ok.roots.row run) (by rw [(rowFacts run).1]; exact ok.acts)
  exact (a.emit _ _).claims _


/-! ## Recovering the enclosing launch from the supplied birth -/

variable [Code C P] {c : C} {y : StrandId} {key : MemberKey} {start : Machine P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

structure StepFacts (c : C) (env : Env) (m n : Machine P) (s : StrandId) : Prop where
  valid : Valid n
  keep : ∀ p ∈ m.members, p ∈ n.members ∨
    ∃ g : GuardAttempt P, g.child p.1 = true ∧ n.members = m.members.filter (fun x => !g.child x.1)
  birth : ∀ z key, (z, key) ∈ n.members → (z, key) ∉ m.members → key.taken = true →
    ∀ last, Reaches c env (Machine.start c) m → Reaches c env n last →
    z ≠ [] ∧ ∃ b : MemberSite P, b.Occurs c env last ∧
      key.origin = b.frame.origin ∧ key.site = (b.before.counts b.frame.origin).sites ∧
      key.index < b.entries.length ∧ b.before = m ∧ b.start = n
  live : s ≠ [] → ∀ source, SoloRow c source m s → n.ended = m.ended

theorem Keeps.step (h : Keeps m n) : StepFacts c env m (commit n e) s := by
  refine ⟨h.valid.commit e, ?_, ?_, fun _ _ _ => h.live⟩
  · intro p hp
    left
    change p ∈ n.members
    rw [h.members]
    exact hp
  · intro z key mem absent
    change (z, key) ∈ n.members at mem
    rw [h.members] at mem
    exact (absent mem).elim

def effects (evs : List RowEvent) : List Effect :=
  ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared

/-- The strand after one more step. -/
def tick (t : Strand P) := {t with steps := t.steps + 1}

private theorem rowEquation {store : Store} {evs : List RowEvent}
    (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    rowStep c env m (tick t) = applyControl env (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) f fs ctl
      (RowEvent.accesses evs) (effects evs) := by
  rw [Machine.afterStampedRow_eq]
  simp only [rowStep, tick, frames, Strand.reach] at row ⊢
  rw [row] <;> rfl

private theorem running {store : Store} {evs : List RowEvent}
    (live : m.ended = none) (lookup : m.strand? s = some t) (active : t.completed = false)
    (room : m.exhausted env = false) (empty : t.pending = []) (mode : t.mode = .run)
    (frames : t.frames = f :: fs)
    (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    stepStrand c env m s = applyControl env (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) f fs ctl
      (RowEvent.accesses evs) (effects evs) := by
  exact (stepStrand_row live lookup active room empty mode).trans (rowEquation frames row)

private theorem fromRow (ok : Valid m) (lookup : m.strand? s = some t)
    (empty : t.pending = []) (mode : t.mode = .run)
    (raw : rowStep c env m (tick t) = .next n e)
    (step : stepBy c env m s = some (commit n e)) : StepFacts c env m (commit n e) s := by
  cases frames : t.frames with
  | nil => simp [rowStep, tick, frames] at raw
  | cons f fs =>
    cases row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck why =>
      have stuck : rowStep c env m (tick t) = .stop (.stuck why) := by
        simp only [rowStep, tick, frames, Strand.reach] at row ⊢
        rw [row]
      rw [stuck] at raw
      cases raw
    | ok store evs ctl =>
      have id := strand?_id lookup
      have ht := ok.strands t (List.mem_of_find?_eq_some lookup)
      have before := afterRow ok row t.id (rowStamp c m store t f fs ctl)
      rw [rowEquation frames row] at raw
      have facts := control before.valid (Thread.later (t := windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) ht before.up) frames raw
      refine ⟨facts.valid.commit e, ?_, ?_, ?_⟩
      · intro p hp
        have keep := facts.keep p (by rw [before.members]; exact hp)
        rw [before.members] at keep
        exact keep
      · intro z key mem absent taken last reached suffix
        obtain ⟨entries, cells, next, rfl, chosen, origin, site, index, ne⟩ :=
          facts.birth z key mem (by rw [before.members]; exact absent) taken
        rw [Machine.afterStampedRow_counts] at chosen site
        let b : MemberSite P := ⟨m, t, f, entries, cells, next, store, commit n e⟩
        refine ⟨ne, b, ?_, origin, site, index, rfl, rfl⟩
        exact ⟨reached, by change m.strand? t.id = _; rw [id]; exact lookup,
          mode, empty, ⟨fs, frames⟩, ⟨evs, row⟩, chosen,
          by change stepBy c env m t.id = _; rw [id]; exact step, suffix⟩
      · intro nonroot source rows
        have no := (rows _ _ _ _ _ _ lookup mode empty frames row).1
        exact (facts.live (show t.id ≠ [] by rw [id]; exact nonroot) no).trans before.live

theorem progress (ok : Valid m) (step : stepBy c env m s = some n) :
    StepFacts c env m n s := by
  obtain ⟨u, e, raw⟩ := stepBy_next step
  have eq : n = commit u e := by
    simp only [stepBy, raw] at step
    split at step
    · exact (Option.some.inj step).symm
    · contradiction
  subst n
  obtain ⟨live, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape raw
  have ht := ok.strands x (List.mem_of_find?_eq_some hs)
  have h := Keeps.refl ok
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending live hs active room hp] at raw
    exact (pending ok (t := {tick x with pending := rest}) ht raw).step
  | nil =>
    cases mode : x.mode with
    | run =>
      rw [stepStrand_row live hs active room hp mode] at raw
      exact fromRow ok hs hp mode raw step
    | joining ids cells next =>
      simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte, hp, mode] at raw
      split at raw <;> try contradiction
      split at raw <;> try contradiction
      rename_i v reduced
      split at raw <;> try contradiction
      rename_i w joined
      cases raw
      have endJoin := ((h.emit _ _).reduce reduced).results joined
      refine Keeps.step (Keeps.set ((endJoin.emit _ _).dropAll _) _ ?_)
      apply Thread.goto
      exact ht
    | host k dest writes next produced =>
      simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte, hp, mode] at raw
      split at raw <;> try contradiction
      split at raw <;> try contradiction
      cases raw
      refine Keeps.step (Keeps.set ((h.emit _ _).write ‹_›) _ ?_)
      apply Thread.goto
      exact ht
    | atomic o header seen next =>
      simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte, hp, mode] at raw
      exact (atomic ok raw ht).step

/-- The host's production writes through the call's arguments and marks
the events it made. It starts no strand and registers no member. -/
private theorem produced {hs : List ObjId} {call : Nat} {v : Held} {ws : List (Place × Held)}
    (ok : Valid m) (run : produce m s hs call v ws = .ok u) :
    Valid u ∧ Wider m u ∧ u.members = m.members := by
  unfold produce at run
  cases w : writePairs (m.emit s [.hostProduce call v (ws.map Prod.snd)]) s hs ws with
  | error e =>
    rw [w] at run
    simp [Except.map] at run
  | ok x =>
    rw [w] at run
    simp only [Except.map] at run
    cases run
    have k := ((Keeps.refl ok).emit s _).writes w
    exact ⟨⟨k.valid.record, k.valid.roots, k.valid.acts, k.valid.strands⟩, k.up, k.members⟩

theorem progressAt {src : StepSource} (ok : Valid m) (step : stepAt c env m src = some n) :
    Valid n ∧ ∀ p ∈ m.members, p ∈ n.members ∨
    ∃ g : GuardAttempt P, g.child p.1 = true ∧ n.members = m.members.filter (fun x => !g.child x.1) := by
  cases src with
  | strand s =>
    have first := progress ok step
    exact ⟨first.valid, first.keep⟩
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st found
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i u made
    cases step
    obtain ⟨valid, up, members⟩ := produced ok made
    have ht := (ok.strands st (List.mem_of_find?_eq_some found)).later up
    refine ⟨Valid.commit (Valid.set valid _ ?_) _, ?_⟩
    · exact ht
    · intro p hp
      left
      change p ∈ u.members
      rw [members]
      exact hp
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨⟨ok.record, ok.roots, ok.acts, ok.strands⟩, fun _ h => .inl h⟩

private theorem stepAt_live {src : StepSource} (step : stepAt c env m src = some n) :
    m.ended = none := by
  cases src with
  | strand s =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    exact (stepStrand_next_shape raw).1
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      simp only [Machine.hostMay, Bool.and_eq_true] at may
      exact Option.isNone_iff_eq_none.mp may.1
    · contradiction
  | terminate =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      simp only [Machine.hostMay, Bool.and_eq_true] at may
      exact Option.isNone_iff_eq_none.mp may.1
    · contradiction

private theorem path (ok : Valid m) (steps : Reaches c env m n) : Valid n := by
  induction steps with
  | refl => exact ok
  | step _ _ _ _ step _ ih => exact ih (progressAt ok step).1

/-- Every machine an execution reaches is valid. -/
theorem reachedValid (reached : Reaches c env (Machine.start c) m) : Valid m :=
  path (initial c) reached

private theorem snoc (prior : StepsAlone c env y (fun _ => True) start u)
    (step : stepBy c env u y = some n) : StepsAlone c env y (fun _ => True) start n := by
  induction prior with
  | refl => exact .step _ _ _ trivial step (.refl _)
  | step _ _ _ inside first _ ih => exact .step _ _ _ inside first (ih step)

/-- Along a member's run alone from its actual launch, the machine stays
valid and the execution unended: every step is a row of the member's that
`SoloRow` says ends nothing. -/
theorem alone (facts : MemberFacts c env J V den T m)
    (birth : MemberStart c env m y key start) (nonroot : y ≠ [])
    (proved : J.obligations ((V key.origin key.site).member key.index) = .proved)
    (ok : Valid u) (live : u.ended = none)
    (prior : StepsAlone c env.solo y (fun _ => True) start u)
    (rest : StepsAlone c env.solo y (fun _ => True) u n) : Valid n ∧ n.ended = none := by
  induction rest with
  | refl => exact ⟨ok, live⟩
  | step a b d _ step _ ih =>
    have now := progress ok step
    have rows := (facts.obligations y key start birth proved a prior).2.1
    exact ih now.valid ((now.live nonroot env rows).trans live) (snoc prior step)

/-- From a member's actual launch: the member is no root, the derivation
proved its obligations (the site's step started it under a view that is not
barred), and its run alone keeps the machine valid and unended. -/
theorem fromBirth (facts : MemberFacts c env J V den T m)
    (birth : MemberStart c env m y key start) (live : m.ended = none)
    (solo : StepsAlone c env.solo y (fun _ => True) start n) :
    y ≠ [] ∧ J.obligations ((V key.origin key.site).member key.index) = .proved ∧
      Valid n ∧ n.ended = none := by
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := id birth
  have born := progress (path (initial c) reached) step
  obtain ⟨ne, b, launch, origin, site, index, _⟩ :=
    born.birth y key mem absent taken m reached suffix
  have free := MemberSite.unbarred launch facts.faithful.sites facts.permitted index
  simp [Member.barred] at free
  have proved : J.obligations ((V key.origin key.site).member key.index) = .proved := by
    rw [origin, site]; exact free.2
  have began : start.ended = none := by
    cases suffix with
    | refl => exact live
    | step _ _ _ _ first _ => exact stepAt_live first
  obtain ⟨valid, unended⟩ := alone facts birth ne proved born.valid began (.refl _) solo
  exact ⟨ne, proved, valid, unended⟩

/-- At a position of a member's run alone, the machine is valid and
unended, the member is listed as taken, and its next step is not stuck and
has `SoloRow`. -/
theorem pause (facts : MemberFacts c env J V den T m)
    (pos : MemberPosition c env m y key t start n) (live : m.ended = none) :
    Valid n ∧ n.ended = none ∧ (y, key) ∈ m.members ∧ key.taken = true ∧
    (∀ why, stepStrand c env.solo n y ≠ .stop (.stuck why)) ∧ SoloRow c env n y := by
  obtain ⟨_, proved, valid, unended⟩ := fromBirth facts pos.birth live pos.alone
  obtain ⟨_, _, _, _, _, _, _, taken⟩ := pos.birth
  have sound := facts.obligations y key start pos.birth proved n pos.alone
  exact ⟨valid, unended, pos.currentKey, taken, sound.1, sound.2.1⟩


/-! ## The next isolated step, before comparing controls -/

private theorem noPending {st : Strand P} (ctrl : MemberControl m n t st) (empty : t.pending = []) :
    st.pending = [] := by
  obtain ⟨_, _, _, same, head, _⟩ := ctrl
  cases h : st.pending with
  | nil => rfl
  | cons p rest =>
    have keep := head p (by simp [h])
    simp [empty, h, keep] at same

def GoesOrStuck : StrandStep P → Prop
  | .next _ _ | .stop (.stuck _) => True
  | _ => False

private theorem controlShape :
    GoesOrStuck (applyControl env m t f fs ctl accs eff) := by
  cases ctl <;> simp only [applyControl] <;> (repeat' split)
  all_goals first
    | exact True.intro
    | (simp only [resumeCaller, finishGuard, settleGuard]; (repeat' split) <;> exact True.intro)

private theorem soloTurn (env : Env) (m : Machine P) (s : StrandId) (eff : List Effect) :
    stepInTurn env.solo m s eff = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  cases eff[i]'(List.mem_range.mp hi) <;>
    simp [inTurn, Env.solo, Env.unordered, namesNext, terminatesBy] <;> split <;> rfl

private theorem rowEvents {evs : List RowEvent} {store : Store} {a : Access}
    (ok : Valid m) (row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (ht : Thread m t) (frames : t.frames = f :: fs)
    (run : applyControl env.solo (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) f fs ctl
      (RowEvent.accesses evs) (effects evs) = .next n e)
    (mem : a ∈ RowEvent.accesses evs) :
    ∃ event ∈ stepEvents m (commit n e), event.kind = .access ((rowStamp c m store t f fs ctl).access a) := by
  have before := afterRow ok row t.id (rowStamp c m store t f fs ctl)
  have ctrl := control before.valid (Thread.later (t := windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) ht before.up) frames run
  let v : Machine P := {m with store}
  rw [Machine.afterStampedRow_eq] at ctrl
  let stamp := rowStamp c m store t f fs ctl
  let ks := stamp.kinds evs
  have emitted := ((Keeps.refl ok).store store (ok.roots.row row)
    (by rw [(rowFacts row).1]; exact ok.acts)).emit t.id ks
  have claims := (Keeps.refl emitted.valid).claims (RowEvent.accesses evs)
  obtain ⟨rest, trace⟩ := claims.log.trans (ctrl.log rfl)
  change (v.emit t.id ks).trace.toList ++ rest = n.trace.toList at trace
  have events : (v.emit t.id ks).trace.toList = m.trace.toList ++
      ks.map (fun k => ({ strand := t.id, kind := k, origin := v.originOf t.id } : Event)) := by
    have record : v.record = true := ok.record
    simp [Machine.emit, record, show v.trace = m.trace from rfl]
  rw [events, List.append_assoc] at trace
  change ∃ event ∈ n.trace.toList.drop m.trace.size, event.kind = .access ((rowStamp c m store t f fs ctl).access a)
  rw [← trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left]
  have present : EvKind.access (stamp.access a) ∈ ks := stamp.mem.mpr ⟨a, mem, rfl⟩
  exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem present), rfl⟩

/-- Strand `t` runs the row of its frame `f` at `m`, which finishes with
`store`, the records `evs` and the control `ctl`. -/
structure Running (c : C) (env : Env) (m : Machine P) (t : Strand P)
    (f : Frame P) (fs : List (Frame P)) (store : Store) (evs : List RowEvent) (ctl : Control P) : Prop where
  live : m.ended = none
  lookup : m.strand? t.id = some t
  active : t.completed = false
  room : m.exhausted env = false
  empty : t.pending = []
  mode : t.mode = .run
  frames : t.frames = f :: fs
  row : execRow t.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl

/-- Where a member's step alone is not stuck and has `SoloRow`, the step
is its row's, defined, and every access of the row is a place it needs. -/
theorem soloStep (ok : Valid n) (live : n.ended = none)
    (lookup : n.strand? y = some t) (active : t.completed = false)
    (empty : t.pending = []) (mode : t.mode = .run) (frames : t.frames = f :: fs)
    (safe : ∀ why, stepStrand c env.solo n y ≠ .stop (.stuck why)) (rows : SoloRow c env n y) :
    ∃ store evs ctl after, Running c env.solo n t f fs store evs ctl ∧
      stepBy c env.solo n y = some after ∧
      ∀ a ∈ RowEvent.accesses evs, MemberNeeds c env n y a.place := by
  have room : n.exhausted env.solo = false := by
    simp [Machine.exhausted, Env.solo, Env.unordered, Exhaust.never]
  have id := strand?_id lookup
  cases row : execRow t.reach (Code.rowAt c f.point f.act) n.store [] with
  | stuck why =>
    apply False.elim
    apply safe why
    rw [stepStrand_row live lookup active room empty mode]
    simp only [rowStep, frames, Strand.reach] at row ⊢
    rw [row]
  | ok store evs ctl =>
    have raw := running (c := c) live lookup active room empty mode frames row
    have shape : GoesOrStuck (stepStrand c env.solo n y) := by rw [raw]; exact controlShape
    have next : ∃ u eff, stepStrand c env.solo n y = .next u eff := by
      cases h : stepStrand c env.solo n y with
      | next u eff => exact ⟨u, eff, rfl⟩
      | stop why =>
        rw [h] at shape
        cases why <;> first | exact (safe _ h).elim | contradiction
      | _ => rw [h] at shape; contradiction
    obtain ⟨u, eff, step⟩ := next
    have move : stepBy c env.solo n y = some (commit u eff) := by
      simp only [stepBy, step, soloTurn, ↓reduceIte]
    refine ⟨store, evs, ctl, _, ⟨live, by rw [id]; exact lookup, active, room,
      empty, mode, frames, row⟩, move, ?_⟩
    intro a mem
    obtain ⟨_, sources, words, _⟩ := rows _ _ _ _ _ _ lookup mode empty frames row
    have storage := rowStorage row (by rw [frames]; simp) sources
      (by rw [id]; exact words) mem
    obtain ⟨ev, he, kind⟩ := rowEvents ok row (ok.strands t (List.mem_of_find?_eq_some lookup))
      frames (raw.symm.trans step) mem
    exact ⟨t, lookup, storage, .inr ⟨_, move, .inl ⟨ev, he, _, kind, rfl⟩⟩⟩

variable {b : MemberSite P} {ids : List StrandId} {st : Strand P}

private theorem common (places : MemberPlacesStable) (facts : MemberFacts c env J V den T b.before)
    (pos : MemberPosition c env b.before y key b.starter start n)
    {evs : List RowEvent}
    (actual : Running c env b.before b.starter b.frame fs b.store evs
      (.overlap b.entries b.cells b.next)) :
    ∃ t store log after, Valid n ∧ t.id = b.starter.id ∧ t.reach = b.starter.reach ∧
      Running c env.solo n t b.frame fs store log (.overlap b.entries b.cells b.next) ∧
      stepBy c env.solo n y = some after ∧
      ∀ q, Compared b.before.store n.store q → Compared b.store store q := by
  obtain ⟨valid, live, mem, taken, safe, rows⟩ := pause facts pos actual.live
  obtain ⟨t, lookup, ctrl, _⟩ := pos.control
  have empty := noPending ctrl actual.empty
  obtain ⟨frames, done, reach, _, _, _, mode, id, _⟩ := ctrl
  obtain ⟨store, log, ctl, after, solo, step, needs⟩ := soloStep valid live lookup
    (done.symm.trans actual.active) empty mode (frames.symm.trans actual.frames) safe rows
  have protectedAt := (places C P Q c env J V den T b.before facts y key b.starter
    mem taken actual.live actual.active).1 start n pos
  have same : SameOperands log b.before.store n.store :=
    fun a h => (protectedAt a.place (needs a h)).2 _ (ov_covers_refl _)
  have row := solo.row
  rw [← reach] at row
  obtain ⟨controls, keep⟩ := rowControl actual.row row same
  subst ctl
  exact ⟨t, store, log, after, valid, id.symm, reach.symm, solo, step, keep⟩


/-! ## Installing a batch and looking up its children -/

private theorem distinct (o : StrandId) (d : Nat) (es : Entries P) :
    (column (childId o) d es).Nodup := by
  induction es generalizing d with
  | nil => simp [column]
  | cons a es ih =>
    rw [column, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro mem
    obtain ⟨j, e, _, eq⟩ := columnMem mem
    simp [childId] at eq <;> omega

private theorem findUnique (present : t ∈ m.strands)
    (unique : ∀ x ∈ m.strands, x.id = t.id → x = t) :
    m.strand? t.id = some t := by
  cases lookup : m.strand? t.id with
  | none =>
    have miss := List.find?_eq_none.mp lookup t present
    simp at miss
  | some x => rw [unique x (List.mem_of_find?_eq_some lookup) (strand?_id lookup)]

private theorem install {x : Strand P} (present : x ∈ m.strands) (same : t.id = x.id) :
    (m.setStrand t).strand? t.id = some t := by
  apply findUnique
  · exact List.mem_map.mpr ⟨x, present, by simp [same]⟩
  intro u hu id
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  by_cases eq : v.id = t.id
  · simp [eq]
  · simp [eq] at id

private theorem childLookup {cells : List Cell} {r : StrandReach} {j : Nat} {a : P × Args}
    (ok : Valid m) (used : Used m t.id)
    (strands : n.strands = m.strands ++ column (childStrand s o cells r) (m.counts o).started es)
    (ha : es[j]? = some a) :
    let d := (m.counts o).started
    (n.setStrand t).strand? (o ++ [d + j]) = some (childStrand s o cells r (d + j) a) := by
  intro d
  let child := childStrand s o cells r (d + j) a
  have fresh : ¬ Used m child.id := Used.fresh (o := o) (Nat.le_add_right _ j)
  have ne : child.id ≠ t.id := fun eq => fresh (eq.symm ▸ used)
  have present : child ∈ n.strands := by
    rw [strands]
    exact List.mem_append_right _ (List.mem_iff_getElem?.mpr ⟨j, columnAt _ _ ha⟩)
  apply findUnique (t := child)
  · exact List.mem_map.mpr ⟨child, present, by simp [ne]⟩
  intro x hx id
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  by_cases same : v.id = t.id
  · simp [same] at id
    exact (ne id.symm).elim
  simp only [beq_iff_eq, ite_eq_right same] at id ⊢
  rw [strands] at hv
  rcases List.mem_append.mp hv with old | born
  · exact (fresh (id ▸ (ok.strands v old).1)).elim
  obtain ⟨i, e, he, rfl⟩ := columnMem born
  have eq : i = j := by simpa [child, childStrand, d] using id
  subst i
  cases Option.some.inj (he.symm.trans ha)
  rfl

/-- The machine a launch's loop over the entries starts from: after the row, with
the site counted. -/
def prepare (m : Machine P) (s o : StrandId) (store : Store) (evs : List RowEvent) :=
  incrementSite (m.afterRow s store evs) o

/-- The counts a launch's loop starts from. -/
theorem preparedCount (m : Machine P) (s o : StrandId) (store : Store) (evs : List RowEvent) :
    (prepare m s o store evs).counts o = {m.counts o with sites := (m.counts o).sites + 1} := by
  rw [prepare, incCount, Machine.afterRow_counts]

/-- The counts of an origin after a launch of `len` entries. -/
def finishedCount (c : Counts) (len : Nat) : Counts :=
  {c with sites := c.sites + 1, started := c.started + len}

/-- The visible part common to the two choices. Binding agreement is
relative to a fresh activation, even when the names in an entry repeat.
`extra` are the bindings a launch adds after an entry's own, and `store` is
the row's store before the activations are bound. -/
structure Installed (m n : Machine P) (o : StrandId) (taken : Bool) (es : Entries P)
    (extra : Args) (store : Store) : Prop where
  counts : ∀ x, n.counts x = if x = o then finishedCount (m.counts x) es.length else m.counts x
  entry : ∀ j a, es[j]? = some a →
    let z := o ++ [(m.counts o).started + j]
    (z, ⟨o, (m.counts o).sites, j, taken⟩) ∈ n.members ∧
    (z, 0) ∉ m.store.acts ∧ (z, 0) ∈ n.store.acts ∧
    ∀ name : String, name.startsWith copyPrefix = false →
      let p := Place.binding (z, 0) name
      n.store.get? p = (bindArgs {} (z, 0) a.2).get? p
  /-- A name `extra` does not bind holds what the entry's arguments bind. -/
  argsAll : ∀ j a, es[j]? = some a → ∀ name : String, (∀ arg ∈ extra, arg.1 ≠ name) →
    let z := o ++ [(m.counts o).started + j]
    n.store.root? (.binding (z, 0) name) = (bindArgs {} (z, 0) a.2).root? (.binding (z, 0) name)
  /-- Outside the new activations' first bindings the row's store is kept. -/
  agrees : ∀ p : Place, (∀ j, j < es.length → ∀ name : String,
      p.root ≠ .binding (o ++ [(m.counts o).started + j], 0) name) →
    PlaceAgrees store n.store p

private theorem finish {store : Store} {evs : List RowEvent} {row : Row P} {r : StrandReach}
    {site : Nat} (ok : Valid m) (run : execRow r row m.store [] = .ok store evs ctl)
    (batch : Batch (prepare m s o store evs) u o site 0 taken es extra)
    (reserved : ∀ arg ∈ extra, arg.1.startsWith copyPrefix = true)
    (siteEq : site = (m.counts o).sites)
    (counts : n.counts = u.counts) (members : n.members = u.members) (bindings : n.store = u.store) :
    Installed m n o taken es extra store := by
  subst siteEq
  have d : ((prepare m s o store evs).counts o).started = (m.counts o).started := by
    rw [preparedCount]
  have fresh : ∀ j : Nat, ((o ++ [(m.counts o).started + j]), 0) ∉ m.store.acts := fun j h =>
    Used.fresh (m := m) (o := o) (Nat.le_add_right _ j) (ok.acts _ h)
  have empty : ∀ (z : StrandId), (z, 0) ∉ m.store.acts → ∀ name : String,
      (m.afterRow s store evs).store.root? (.binding (z, 0) name) = none := by
    intro z notYet name
    rw [Machine.afterRow_store]
    cases h : store.root? (.binding (z, 0) name) with
    | none => rfl
    | some v =>
      have live := ok.roots.row run _ _ (ov_root?_mem h)
      simp only [Store.rootExists, (rowFacts run).1, List.contains_iff_mem] at live
      exact (notYet live).elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [counts]
    split
    · subst x
      rw [batch.count, preparedCount]
      rfl
    · rename_i ne
      rw [batch.other x ne, prepare, incrementSite, countsSet, ite_eq_right ne, Machine.afterRow_counts]
  · intro j a ha z
    have lt := (List.getElem?_eq_some_iff.mp ha).1
    refine ⟨?_, fresh j, ?_, ?_⟩
    · rw [members, batch.members, d]
      apply List.mem_append_right
      exact List.mem_iff_getElem?.mpr ⟨j, by rw [recordAt _ _ _ _ _ _ j lt, Nat.zero_add]⟩
    · rw [bindings, batch.acts, d]
      exact .inr ⟨j, lt, rfl⟩
    · intro name plain p
      rw [bindings]
      change u.store.root? (.binding (z, 0) name) = (bindArgs {} (z, 0) a.2).root? (.binding (z, 0) name)
      have eq := batch.args j a ha name
      dsimp only at eq
      rw [d] at eq
      refine (eq (empty _ (fresh j) name)).trans (boundNe {} _ a.2 extra name ?_ rfl)
      intro arg h same
      have mark := reserved arg h
      rw [same, plain] at mark
      exact absurd mark (by simp)
  · intro j a ha name ne z
    rw [bindings]
    have eq := batch.args j a ha name
    dsimp only at eq
    rw [d] at eq
    exact (eq (empty _ (fresh j) name)).trans (boundNe {} _ a.2 extra name ne rfl)
  · intro p away
    rw [bindings]
    have prior : (prepare m s o store evs).store = store := Machine.afterRow_store m s store evs
    rw [← d] at away
    apply PlaceFrame.by_root
    · cases hr : p.root with
      | binding a name =>
        have acts := batch.acts a
        rw [prior] at acts
        apply Bool.eq_iff_iff.mpr
        simp only [Store.rootExists, List.contains_iff_mem]
        rw [acts]
        refine ⟨Or.inl, ?_⟩
        rintro (ha | ⟨j, hj, eq⟩)
        · exact ha
        · exact (away j hj name (by rw [hr, eq])).elim
      | _ => rfl
    · have root := batch.keep p.root away
      rw [prior] at root
      exact root.symm


variable {store : Store} {evs : List RowEvent} {cells : List Cell} {next : P}

/-- The root of a place that exists after a launch's row is no binding of a
child the launch starts. -/
theorem Running.apart (ok : Valid m) (run : Running c env m t f fs store evs ctl) {r : Root}
    (live : store.rootExists r = true) {o : StrandId} {i : Nat} (le : (m.counts o).started ≤ i)
    (name : String) : r ≠ .binding (o ++ [i], 0) name := by
  rintro rfl
  simp only [Store.rootExists, (rowFacts run.row).1, List.contains_iff_mem] at live
  exact Used.fresh le (ok.acts _ live)

theorem Running.result (run : Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n)
    (result : applyControl env (m.afterStampedRow t.id store evs (rowStamp c m store t f fs ctl))
      (windowStrand (tick t) fs ctl (windowBoundary c m.store store t f fs ctl)) f fs ctl
      (RowEvent.accesses evs) (effects evs) = .next u (effects evs)) :
    n = commit u (effects evs) := by
  have raw := (running run.live run.lookup run.active run.room run.empty run.mode
    run.frames run.row).trans result
  simp only [stepBy, raw] at step
  split at step
  · exact (Option.some.inj step).symm
  · contradiction

/-- The taken choice: one strand per entry, and the starter waits for them. -/
private theorem takenStep (choice : env.overlap f.origin (m.counts f.origin).sites = true) :
    let out := startMembers (incrementSite m f.origin) t.id f.origin (m.counts f.origin).sites cells
      t.reach 0 es
    applyControl env m t f fs (.overlap es cells next) accs eff =
      .next ((out.1.noteLaunch f.origin (m.counts f.origin).sites f.point).setStrand
        { t with mode := .joining out.2 cells next }) eff := by
  simp only [applyControl, choice, ↓reduceIte, incrementSite] <;> rfl

/-- The choice in order: one frame per entry above the continuation. -/
private theorem orderedStep (choice : env.overlap f.origin (m.counts f.origin).sites = false) :
    let out := inOrderMembers (incrementSite m f.origin) f.origin (m.counts f.origin).sites 0 es
    ∃ ks, applyControl env m t f fs (.overlap es cells next) accs eff =
      .next (((out.1.emit t.id ks).noteLaunch f.origin (m.counts f.origin).sites f.point).setStrand
        { t with frames := out.2 ++ { f with point := next } :: fs }) eff := by
  simp only [applyControl, choice, Bool.false_eq_true, ↓reduceIte, incrementSite]
  exact ⟨_, rfl⟩

/-- All that a launch by strand `t` leaves in `n`: the loop's result
(`Batch`), and the strands of `m` with those of `born`, `t` replaced by
`parent`. -/
structure Launched (m n : Machine P) (t : Strand P) (o : StrandId) (taken : Bool) (es : Entries P)
    (extra : Args) (store : Store) (evs : List RowEvent) (parent : Strand P)
    (born : List (Strand P)) : Prop where
  batch : ∃ u, Batch (prepare m t.id o store evs) u o (m.counts o).sites 0 taken es extra ∧
    n.counts = u.counts ∧ n.members = u.members ∧ n.store = u.store
  strands : n.strands = (m.strands ++ born).map fun x => if x.id == parent.id then parent else x

/-- The strand a launch replaced, looked up after it. -/
theorem Launched.parentAt {parent : Strand P} {born : List (Strand P)}
    (left : Launched m n t o taken es extra store evs parent born)
    (present : t ∈ m.strands) (same : parent.id = t.id) : n.strand? t.id = some parent := by
  let w : Machine P := { m with strands := m.strands ++ born }
  have found : (w.setStrand parent).strand? parent.id = some parent :=
    install (m := w) (t := parent) (List.mem_append_left _ present) same
  rw [same] at found
  unfold Machine.strand?
  rw [left.strands]
  exact found

/-- An entry's strand, looked up after a taken launch. -/
theorem Launched.childAt {parent : Strand P} {s : StrandId} {cells : List Cell} {r : StrandReach}
    (ok : Valid m)
    (left : Launched m n t o taken es extra store evs parent
      (column (childStrand s o cells r) (m.counts o).started es))
    (used : Used m parent.id) {j : Nat} {a : P × Args} (ha : es[j]? = some a) :
    n.strand? (o ++ [(m.counts o).started + j]) =
      some (childStrand s o cells r ((m.counts o).started + j) a) := by
  let w : Machine P :=
    { m with strands := m.strands ++ column (childStrand s o cells r) (m.counts o).started es }
  have found := childLookup (n := w) (t := parent) ok used rfl ha
  unfold Machine.strand?
  rw [left.strands]
  exact found

/-- The committed batch before projecting out the strands and bindings. -/
theorem takenCommit
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = true)
    (step : stepBy c env m t.id = some n) :
    let site := ((m.afterRow t.id store evs).counts f.origin).sites
    let out := startMembers (prepare m t.id f.origin store evs) t.id f.origin site cells t.reach 0 es
    let parent : Strand P := { tick t with mode := .joining out.2 cells next }
    n = commit ((out.1.noteLaunch f.origin site f.point).setStrand parent) (effects evs) := by
  have taken : env.overlap f.origin ((m.afterRow t.id store evs).counts f.origin).sites = true := by
    rw [Machine.afterRow_counts]
    exact choice
  exact run.result step (takenStep (t := tick t) (f := f) (fs := fs) (es := es) taken)

/-- The ordered branch emits the bindings of the entire frame column on
the starter. No child start event intervenes between these bindings. -/
theorem orderedTrace
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = false)
    (step : stepBy c env m t.id = some n) :
    let site := ((m.afterRow t.id store evs).counts f.origin).sites
    let out := inOrderMembers (prepare m t.id f.origin store evs) f.origin site 0 es
    let ks := (out.2.zip es).flatMap fun (g, (_, args)) => bindEvents g.act args
    n.trace = (out.1.emit t.id ks).trace := by
  have orderedChoice : env.overlap f.origin ((m.afterRow t.id store evs).counts f.origin).sites = false := by
    rw [Machine.afterRow_counts]
    exact choice
  let site := ((m.afterRow t.id store evs).counts f.origin).sites
  let out := inOrderMembers (prepare m t.id f.origin store evs) f.origin site 0 es
  let ks := (out.2.zip es).flatMap fun (g, (_, args)) => bindEvents g.act args
  let parent := { tick t with frames := out.2 ++ { f with point := next } :: fs }
  have result : applyControl env (m.afterRow t.id store evs) (tick t) f fs (.overlap es cells next)
      (RowEvent.accesses evs) (effects evs) =
      .next (((out.1.emit t.id ks).noteLaunch f.origin site f.point).setStrand parent) (effects evs) := by
    simp only [applyControl, orderedChoice, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [run.result step result]
  rfl

private theorem orderRecording (m : Machine P) (o : StrandId) (site k : Nat) (es : Entries P) :
    (inOrderMembers m o site k es).1.record = m.record := by
  induction es generalizing m k with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨entry, args⟩ := pair
    rw [inOrderMembers]
    exact ih _ _

def orderedBindings (o : StrandId) (d : Nat) (es : Entries P) : List EvKind :=
  ((column (childFrame o) d es).zip es).flatMap fun (g, (_, args)) => bindEvents g.act args

theorem orderedHistory
    (run : Running c env m t f fs m.store [] (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = false)
    (step : stepBy c env m t.id = some n) (on_ : m.record = true) :
    ∃ origin, n.trace = m.trace ++
      ((orderedBindings f.origin (m.counts f.origin).started es).map fun k =>
        (⟨t.id, k, origin, false⟩ : Event)).toArray := by
  let base := prepare m t.id f.origin m.store []
  let site := ((m.afterRow t.id m.store []).counts f.origin).sites
  let out := inOrderMembers base f.origin site 0 es
  have same : m.afterRow t.id m.store [] = m := by
    simp only [Machine.afterRow, List.map_nil, Machine.emit_nil]
    rfl
  have trace : out.1.trace = m.trace := by
    rw [show out.1.trace = base.trace from orderTrace base f.origin site 0 es]
    unfold base prepare
    rw [same]
    rfl
  have recOn : out.1.record = true := by
    rw [show out.1.record = base.record from orderRecording base f.origin site 0 es]
    unfold base prepare
    rw [same]
    exact on_
  have frames : out.2 = column (childFrame f.origin) (m.counts f.origin).started es := by
    have eq := (ordered base f.origin site 0 es).2.2
    have count : (base.counts f.origin).started = (m.counts f.origin).started :=
      (congrArg Counts.started (preparedCount m t.id f.origin m.store [])).trans rfl
    rw [count] at eq
    exact eq
  refine ⟨out.1.originOf t.id, ?_⟩
  have result := orderedTrace run choice step
  change n.trace = (out.1.emit t.id ((out.2.zip es).flatMap fun (g, (_, args)) =>
    bindEvents g.act args)).trace at result
  rw [result, frames, Machine.emit, ite_eq_left recOn]
  simp only [trace, orderedBindings]

/-- The taken choice in full. -/
theorem takenExact
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = true)
    (step : stepBy c env m t.id = some n) :
    Launched m n t f.origin true es (copies cells) store evs
      { tick t with
        mode := .joining (column (childId f.origin) (m.counts f.origin).started es) cells next }
      (column (childStrand t.id f.origin cells t.reach) (m.counts f.origin).started es) := by
  let v := prepare m t.id f.origin store evs
  let site := ((m.afterRow t.id store evs).counts f.origin).sites
  let out := startMembers v t.id f.origin site cells t.reach 0 es
  let parent : Strand P := { tick t with mode := .joining out.2 cells next }
  have eq : n = commit ((out.1.noteLaunch f.origin site f.point).setStrand parent) (effects evs) :=
    takenCommit run choice step
  subst eq
  have siteEq : site = (m.counts f.origin).sites :=
    congrArg Counts.sites (Machine.afterRow_counts m t.id store evs f.origin)
  obtain ⟨batch, strands, names⟩ := started v t.id f.origin site cells t.reach 0 es
  have d : (v.counts f.origin).started = (m.counts f.origin).started := by
    have count := congrArg Counts.started (preparedCount m t.id f.origin store evs)
    exact count
  have old : v.strands = m.strands := Machine.afterRow_strands _ _ _ _
  change out.1.strands = _ at strands
  change out.2 = _ at names
  rw [old, d] at strands
  rw [d] at names
  have full : Batch v out.1 f.origin (m.counts f.origin).sites 0 true es (copies cells) := by
    rw [← siteEq]
    exact batch
  refine ⟨⟨out.1, full, rfl, rfl, rfl⟩, ?_⟩
  exact congr (congrArg (fun (xs : List (Strand P)) (p : Strand P) =>
      xs.map fun x => if x.id == p.id then p else x) strands)
    (congrArg (fun ids => ({ tick t with mode := .joining ids cells next } : Strand P)) names)

/-- What the taken choice leaves, as `Installed` reads it, with the children's
strands. -/
theorem takenLaunch (ok : Valid m)
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = true)
    (step : stepBy c env m t.id = some n)
    (same : n.strand? t.id = some st) (waiting : st.mode = .joining ids cells next) :
    Installed m n f.origin true es (copies cells) store ∧
    ids = column (childId f.origin) (m.counts f.origin).started es ∧
    ∀ j a, es[j]? = some a →
      let d := (m.counts f.origin).started + j
      n.strand? (f.origin ++ [d]) = some (childStrand t.id f.origin cells t.reach d a) := by
  have left := takenExact run choice step
  have present : t ∈ m.strands := List.mem_of_find?_eq_some run.lookup
  have eqParent := Option.some.inj (same.symm.trans (left.parentAt present rfl))
  rw [eqParent] at waiting
  obtain ⟨_, batch, counts, members, bindings⟩ := left.batch
  exact ⟨finish ok run.row batch (copyNames cells) rfl counts members bindings,
    (Mode.joining.inj waiting).1.symm,
    fun j a ha => left.childAt ok (ok.strands _ present).1 ha⟩

/-- Each strand the starter waits for at a taken launch is a new one that has
not completed, listed as a taken member. -/
theorem takenChildren (ok : Valid m)
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = true)
    (step : stepBy c env m t.id = some n)
    (same : n.strand? t.id = some st) (waiting : st.mode = .joining ids cells next)
    {z : StrandId} (mem : z ∈ ids) :
    m.strand? z = none ∧ ∃ child key, n.strand? z = some child ∧ child.completed = false ∧
      key.taken = true ∧ (z, key) ∈ n.members := by
  obtain ⟨inst, order, kids⟩ := takenLaunch ok run choice step same waiting
  rw [order] at mem
  obtain ⟨j, e, he, eq⟩ := columnMem mem
  have name : z = f.origin ++ [(m.counts f.origin).started + j] := eq
  subst name
  refine ⟨?_, _, ⟨f.origin, (m.counts f.origin).sites, j, true⟩, kids j e he, rfl, rfl,
    (inst.entry j e he).1⟩
  apply List.find?_eq_none.mpr
  intro x hx found
  have id : x.id = f.origin ++ [(m.counts f.origin).started + j] := beq_iff_eq.mp found
  have used := (ok.strands x hx).1
  rw [id] at used
  exact Used.fresh (Nat.le_add_right _ j) used

/-- The choice in order in full, under any environment that does not take the
site. -/
theorem orderedExact
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = false)
    (step : stepBy c env m t.id = some n) :
    Launched m n t f.origin false es [] store evs
      { tick t with
        frames := column (childFrame f.origin) (m.counts f.origin).started es ++
          { f with point := next } :: fs } [] := by
  let v := prepare m t.id f.origin store evs
  let site := ((m.afterRow t.id store evs).counts f.origin).sites
  let out := inOrderMembers v f.origin site 0 es
  have inOrder : env.overlap f.origin ((m.afterRow t.id store evs).counts f.origin).sites = false := by
    rw [Machine.afterRow_counts]
    exact choice
  obtain ⟨ks, result⟩ := orderedStep (t := tick t) (f := f) (fs := fs) (es := es) (cells := cells) (next := next)
    (accs := RowEvent.accesses evs) (eff := effects evs) inOrder
  have eq := run.result step result
  subst eq
  have siteEq : site = (m.counts f.origin).sites :=
    congrArg Counts.sites (Machine.afterRow_counts m t.id store evs f.origin)
  obtain ⟨batch, strands, frames⟩ := ordered v f.origin site 0 es
  have d : (v.counts f.origin).started = (m.counts f.origin).started := by
    have count := congrArg Counts.started (preparedCount m t.id f.origin store evs)
    exact count
  change out.2 = _ at frames
  rw [d] at frames
  have kept : (out.1.emit t.id ks).strands = m.strands ++ [] := by
    rw [List.append_nil]
    exact (Machine.emit_strands out.1 t.id ks).trans
      (strands.trans (Machine.afterRow_strands m t.id store evs))
  have full : Batch v out.1 f.origin (m.counts f.origin).sites 0 false es [] := by
    rw [← siteEq]
    exact batch
  refine ⟨⟨out.1, full, emitCounts out.1 t.id ks, emitMembers out.1 t.id ks,
    Machine.emit_store out.1 t.id ks⟩, ?_⟩
  exact congr (congrArg (fun (xs : List (Strand P)) (p : Strand P) =>
      xs.map fun x => if x.id == p.id then p else x) kept)
    (congrArg (fun gs => ({ tick t with frames := gs ++ { f with point := next } :: fs } : Strand P)) frames)

/-- What the choice in order leaves, as `Installed` reads it, with the
starter's record. -/
theorem orderedLaunch (ok : Valid m)
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (choice : env.overlap f.origin (m.counts f.origin).sites = false)
    (step : stepBy c env m t.id = some n) :
    Installed m n f.origin false es [] store ∧
    n.strand? t.id = some { tick t with
      frames := (column (childFrame f.origin) (m.counts f.origin).started es ++
        { f with point := next } :: fs) } := by
  have left := orderedExact run choice step
  obtain ⟨_, batch, counts, members, bindings⟩ := left.batch
  exact ⟨finish ok run.row batch (by simp) rfl counts members bindings,
    left.parentAt (List.mem_of_find?_eq_some run.lookup) rfl⟩

private theorem launchAll (restrict : MemberFactsRestrict) (places : MemberPlacesStable)
    (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n) :
    ∃ after, stepBy c env.solo n y = some after ∧ JoinLaunch b ids n after ∧
      b.starter.id <+: b.frame.origin ∧
      (∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
        PlaceAgrees b.before.store n.store p → b.store.placeExists p = true →
        b.store.get? p = after.store.get? p ∧ after.store.placeExists p = true) ∧
      (∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ q, p.covers q = true → PlaceAgrees b.before.store n.store q) →
        PlaceAgrees after.store b.start.store p) ∧
      (∀ z ∈ ids, ∀ name : String, (∀ i, i < b.cells.length → name ≠ copyName i) →
        after.store.root? (.binding (z, 0) name) = b.start.store.root? (.binding (z, 0) name) ∧
        (z, 0) ∈ after.store.acts ∧ (z, 0) ∈ b.start.store.acts) := by
  obtain ⟨reached, lookup, mode, empty, ⟨fs, frames⟩, ⟨events, row⟩, choice, step, suffix⟩ := wait.launch
  have before := restrict C P Q c env J V den T m facts b.before
    ⟨reached, .step _ _ _ (.strand _) step suffix⟩
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, hx, active⟩, room⟩ := stepStrand_next_shape raw
  have eq : x = b.starter := Option.some.inj (hx.symm.trans lookup)
  subst x
  have run : Running c env b.before b.starter b.frame fs b.store events
      (.overlap b.entries b.cells b.next) :=
    ⟨live, lookup, active, room, empty, mode, frames, row⟩
  obtain ⟨t, v, log, after, valid, id, reach, solo, move, compare⟩ := common places before pos run
  have ok := path (initial c) reached
  obtain ⟨left, names, children⟩ := takenLaunch ok run choice step
    (by rw [pos.id]; exact wait.same) wait.waiting
  obtain ⟨right, parent⟩ := orderedLaunch (n := after) valid solo rfl (by rw [id, pos.id]; exact move)
  have thread := ok.strands _ (List.mem_of_find?_eq_some lookup)
  have pre := (thread.2 b.frame (by rw [frames]; simp)).2
  have counts (o : StrandId) (p : b.starter.id <+: o) : b.before.counts o = n.counts o :=
    pos.counts o (by rw [← pos.id]; exact p)
  have same := counts _ pre
  rw [id, ← same] at parent
  let d := (b.before.counts b.frame.origin).started
  let additions := column (childFrame b.frame.origin) d b.entries
  refine ⟨after, move, ?_, pre, ?targets, ?starts, ?firsts⟩
  case targets =>
    intro p away prior live
    have agree : PlaceAgrees v after.store p := by
      apply right.agrees
      intro j hj name
      rw [← same]
      refine away _ ?_ name
      have ha : b.entries[j]? = some b.entries[j] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
      rw [names]
      exact List.mem_iff_getElem?.mpr ⟨j, columnAt (childId b.frame.origin) d ha⟩
    have atRow := compare p ⟨prior.2 p (ov_covers_refl _),
      ⟨fun h => prior.1.symm.trans h, fun h => prior.1.trans h⟩⟩
    exact ⟨atRow.1.trans (agree.2 p (ov_covers_refl _)), agree.1.symm.trans (atRow.2.mp live)⟩
  case starts =>
    intro p away prot
    apply PlaceFrame.observe_agrees
    intro q hq
    have rq : q.root = p.root := (ov_covers_iff.mp hq).1
    have awayQ : ∀ z ∈ ids, ∀ name, q.root ≠ .binding (z, 0) name := by
      intro z hz name
      rw [rq]
      exact away z hz name
    have member : ∀ j, j < b.entries.length →
        b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] ∈ ids := by
      intro j hj
      have ha : b.entries[j]? = some b.entries[j] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
      rw [names]
      exact List.mem_iff_getElem?.mpr ⟨j, columnAt (childId b.frame.origin) d ha⟩
    have isoAway : ∀ j, j < b.entries.length → ∀ name : String,
        q.root ≠ .binding (b.frame.origin ++ [(n.counts b.frame.origin).started + j], 0) name := by
      intro j hj name
      rw [← same]
      exact awayQ _ (member j hj) name
    have tookAway : ∀ j, j < b.entries.length → ∀ name : String,
        q.root ≠ .binding
          (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j], 0) name := by
      intro j hj name
      exact awayQ _ (member j hj) name
    have atQ := prot q hq
    have e1 := PlaceFrame.agrees_observe (right.agrees q isoAway)
    have e2 := PlaceFrame.agrees_observe (left.agrees q tookAway)
    have e3 : b.store.observe q = v.observe q :=
      Compared.observe (compare q ⟨atQ.2 q (ov_covers_refl q),
        ⟨fun h => atQ.1.symm.trans h, fun h => atQ.1.trans h⟩⟩)
    exact e1.symm.trans (e3.symm.trans e2)
  case firsts =>
    intro z hz name nc
    rw [names] at hz
    obtain ⟨j, e, he, rfl⟩ := columnMem hz
    have rootR := right.argsAll j e he name (by simp)
    dsimp only at rootR
    rw [← same] at rootR
    have noCopy : ∀ arg ∈ copies b.cells, arg.1 ≠ name := by
      intro arg h eq
      obtain ⟨i, hi, e'⟩ := copyIndex b.cells arg h
      exact nc i hi (eq.symm.trans e')
    have rootL := left.argsAll j e he name noCopy
    dsimp only at rootL
    obtain ⟨_, _, la, _⟩ := left.entry j e he
    obtain ⟨_, _, ra, _⟩ := right.entry j e he
    rw [← same] at ra
    exact ⟨rootR.trans rootL.symm, ra, la⟩
  refine ⟨by rw [names, columnSize], by rw [names]; exact distinct .., ?_, ?_⟩
  · refine ⟨_, additions, fs, frames, parent, rfl, reach, solo.mode, solo.empty, solo.active,
      ?_, ?_⟩
    · rw [names, columnSize, columnSize]
    intro j z entry args hz ha
    rw [names, columnAt _ _ ha] at hz
    have eqz : b.frame.origin ++ [d + j] = z := Option.some.inj hz
    subst z
    have other := right.entry j _ ha
    rw [← same] at other
    obtain ⟨lm, lf, la, lv⟩ := left.entry j _ ha
    obtain ⟨rm, rf, ra, rv⟩ := other
    refine ⟨rfl, columnAt _ _ ha, lm, rm, lf, rf, la, ra,
      ⟨_, children j _ ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro name plain
    exact ⟨(lv name plain).trans (rv name plain).symm, rv name plain⟩
  · intro o p
    rw [left.counts, right.counts, counts o p]

/-- Keep the post-row comparison as well as the indexed launch. Only
the child bindings are installed between the row and the isolated stack. -/
theorem launch (restrict : MemberFactsRestrict) (places : MemberPlacesStable)
    (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n) :
    ∃ after, stepBy c env.solo n y = some after ∧ JoinLaunch b ids n after ∧
      b.starter.id <+: b.frame.origin ∧
      ∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
        PlaceAgrees b.before.store n.store p → b.store.placeExists p = true →
        b.store.get? p = after.store.get? p ∧ after.store.placeExists p = true := by
  obtain ⟨after, step, launched, pre, keep, _⟩ := launchAll restrict places facts wait pos
  exact ⟨after, step, launched, pre, keep⟩

/-- The isolated launch `after` against the actual launch `b.start`. Away
from the children's first bindings, a place whose every covered place the
isolated pause and the actual launch row agree on is the same in the two
launches; and a first binding no copy of the site names is bound to the
same value in both. -/
theorem launchStart (restrict : MemberFactsRestrict) (places : MemberPlacesStable)
    (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n)
    {after : Machine P} (step : stepBy c env.solo n y = some after) :
    (∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
      (∀ q, p.covers q = true → PlaceAgrees b.before.store n.store q) →
      PlaceAgrees after.store b.start.store p) ∧
    (∀ z ∈ ids, ∀ name : String, (∀ i, i < b.cells.length → name ≠ copyName i) →
      after.store.root? (.binding (z, 0) name) = b.start.store.root? (.binding (z, 0) name) ∧
      (z, 0) ∈ after.store.acts ∧ (z, 0) ∈ b.start.store.acts) ∧
    b.starter.id <+: b.frame.origin := by
  obtain ⟨after', step', _, pre, _, starts, firsts⟩ := launchAll restrict places facts wait pos
  have eq : after' = after := Option.some.inj (step'.symm.trans step)
  subst eq
  exact ⟨starts, firsts, pre⟩

/-- The isolated launch keeps the starter's member flag and the binding its
result goes to. -/
theorem launchRecord (restrict : MemberFactsRestrict) (places : MemberPlacesStable)
    (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n) :
    ∃ after t x, stepBy c env.solo n y = some after ∧ after.strand? b.starter.id = some t ∧
      n.strand? y = some x ∧ t.member = x.member ∧ t.resultTo = x.resultTo := by
  obtain ⟨reached, lookup, mode, empty, ⟨fs, frames⟩, ⟨events, row⟩, _, step, suffix⟩ := wait.launch
  have before := restrict C P Q c env J V den T m facts b.before
    ⟨reached, .step _ _ _ (.strand _) step suffix⟩
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, hx, active⟩, room⟩ := stepStrand_next_shape raw
  have eq : x = b.starter := Option.some.inj (hx.symm.trans lookup)
  subst x
  have run : Running c env b.before b.starter b.frame fs b.store events
      (.overlap b.entries b.cells b.next) :=
    ⟨live, lookup, active, room, empty, mode, frames, row⟩
  obtain ⟨t, _, _, after, valid, id, _, solo, move, _⟩ := common places before pos run
  obtain ⟨_, parent⟩ := orderedLaunch (n := after) valid solo rfl (by rw [id, pos.id]; exact move)
  rw [id] at parent
  have here : n.strand? y = some t := by
    rw [← pos.id, ← id]
    exact solo.lookup
  exact ⟨after, _, t, move, parent, here, rfl, rfl⟩

/-- A child the actual launch started runs and owes nothing. -/
theorem childStart (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n)
    {z : StrandId} (hz : z ∈ ids) {child : Strand P} (look : b.start.strand? z = some child) :
    child.mode = .run ∧ child.pending = [] := by
  obtain ⟨reached, lookup, mode, empty, ⟨fs, frames⟩, ⟨events, row⟩, choice, step, suffix⟩ :=
    wait.launch
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, hx, active⟩, room⟩ := stepStrand_next_shape raw
  have eq : x = b.starter := Option.some.inj (hx.symm.trans lookup)
  subst x
  have run : Running c env b.before b.starter b.frame fs b.store events
      (.overlap b.entries b.cells b.next) :=
    ⟨live, lookup, active, room, empty, mode, frames, row⟩
  have ok := path (initial c) reached
  obtain ⟨_, names, children⟩ := takenLaunch ok run choice step
    (by rw [pos.id]; exact wait.same) wait.waiting
  rw [names] at hz
  obtain ⟨j, e, he, hze⟩ := columnMem hz
  have hz' : z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] := hze
  have found : b.start.strand? (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) =
      some (childStrand b.starter.id b.frame.origin b.cells b.starter.reach
        ((b.before.counts b.frame.origin).started + j) e) := children j e he
  rw [hz'] at look
  have same := Option.some.inj (look.symm.trans found)
  rw [same]
  exact ⟨rfl, rfl⟩

/-- The record of a child the actual launch started: it runs, owes nothing,
belongs to a member, holds no statement of its own and reaches what the
starter's statement holds; its redirects send each cell of the site to one
of its copies, ahead of the starter's redirects. -/
theorem childRecord (wait : MemberWaiting c env m y key st b ids n)
    (pos : MemberPosition c env b.before y key b.starter start n)
    {z : StrandId} (hz : z ∈ ids) {child : Strand P} (look : b.start.strand? z = some child) :
    child.mode = .run ∧ child.pending = [] ∧ child.member = true ∧ child.completed = false ∧
      child.holding = [] ∧ child.within = b.starter.reach.holding ∧
      ∃ A : List (CellPlaces × Place), child.redirect = A ++ b.starter.reach.redirect ∧
        (∀ e ∈ A, ∃ i, e.2 = copyPlace (z, 0) i) ∧
        ∀ cl ∈ b.cells, ∃ i, (cl.places, copyPlace (z, 0) i) ∈ A := by
  obtain ⟨reached, lookup, mode, empty, ⟨fs, frames⟩, ⟨events, row⟩, choice, step, suffix⟩ :=
    wait.launch
  obtain ⟨_, _, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨x, hx, active⟩, room⟩ := stepStrand_next_shape raw
  have eq : x = b.starter := Option.some.inj (hx.symm.trans lookup)
  subst x
  have run : Running c env b.before b.starter b.frame fs b.store events
      (.overlap b.entries b.cells b.next) :=
    ⟨live, lookup, active, room, empty, mode, frames, row⟩
  have ok := path (initial c) reached
  obtain ⟨_, names, children⟩ := takenLaunch ok run choice step
    (by rw [pos.id]; exact wait.same) wait.waiting
  rw [names] at hz
  obtain ⟨j, e, he, hze⟩ := columnMem hz
  have hz' : z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] := hze
  have found : b.start.strand? (b.frame.origin ++ [(b.before.counts b.frame.origin).started + j]) =
      some (childStrand b.starter.id b.frame.origin b.cells b.starter.reach
        ((b.before.counts b.frame.origin).started + j) e) := children j e he
  subst hz'
  have same := Option.some.inj (look.symm.trans found)
  subst same
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨i, cl⟩, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  · intro cl hcl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    refine ⟨i, List.mem_map.mpr ⟨(i, b.cells[i]), ?_, rfl⟩⟩
    apply List.mem_iff_getElem.mpr
    exact ⟨i, by simp [hi], by simp⟩

/-! ## What the launch puts at a copy -/

private theorem foldLookup (t : Store) (a : ActId) (args : Args) (name : String) (h : Held)
    (mem : (name, h) ∈ args) (one : ∀ arg ∈ args, arg.1 = name → arg = (name, h)) :
    (args.foldl (writeArg a) t).root? (.binding a name) = some h := by
  induction args generalizing t with
  | nil => cases mem
  | cons arg args ih =>
    rw [List.foldl_cons]
    by_cases later : (name, h) ∈ args
    · exact ih _ later fun x hx => one x (List.mem_cons_of_mem _ hx)
    · have here := (List.mem_cons.mp mem).resolve_right later
      subst here
      rw [foldOther _ a _ args fun x hx eq =>
        later (one x (List.mem_cons_of_mem _ hx) (Root.binding.inj eq).2.symm ▸ hx)]
      exact Store.root?_setRoot_self _ _ _

/-- The last list of arguments may repeat an input if all occurrences
agree. Earlier arguments, such as the iteration counter, are immaterial. -/
theorem bindSuffix (t : Store) (a : ActId) (prior args : Args) (name : String) (h : Held)
    (mem : (name, h) ∈ args) (one : ∀ arg ∈ args, arg.1 = name → arg = (name, h)) :
    (bindArgs t a (prior ++ args)).root? (.binding a name) = some h := by
  unfold bindArgs
  rw [List.foldl_append]
  exact foldLookup _ a args name h mem one

private theorem copyName_inj {i j : Nat} (h : copyName i = copyName j) : i = j :=
  Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp h)

private theorem copyCell {cells : List Cell} {arg : String × Held} (h : arg ∈ copies cells) :
    ∃ i cl, cells[i]? = some cl ∧ cl.initialCopy = some arg.2 ∧ arg.1 = copyName i := by
  obtain ⟨⟨i, cl⟩, mem, e⟩ := List.mem_filterMap.mp h
  change cl.initialCopy.map (fun v => (copyName i, v)) = some arg at e
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
  have bound : k < cells.length := by simpa using hk
  rw [List.getElem_zip, List.getElem_range] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨k, _, List.getElem?_eq_getElem bound, hv, rfl⟩

/-- A launch starts each member's copy of a cell as `Cell.initialCopy` says. -/
theorem startedCopy (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (es : Entries P) {j i : Nat} {e : P × Args} {cl : Cell}
    (he : es[j]? = some e) (plain : ∀ arg ∈ e.2, arg.1.startsWith copyPrefix = false)
    (empty : ∀ name, m.store.root? (.binding (o ++ [(m.counts o).started + j], 0) name) = none)
    (hi : cells[i]? = some cl) :
    (startMembers m s o site cells r k es).1.store.root?
      (copyPlace (o ++ [(m.counts o).started + j], 0) i).root = cl.initialCopy := by
  refine ((started m s o site cells r k es).1.args j e he (copyName i) (empty _)).trans ?_
  have reserved : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  have names : ∀ arg ∈ e.2 ++ copies cells, arg.1 = copyName i → cl.initialCopy = some arg.2 := by
    intro arg mem same
    rcases List.mem_append.mp mem with mem | mem
    · have no := plain arg mem
      rw [same, reserved] at no
      cases no
    · obtain ⟨i', cl', at', init, name⟩ := copyCell mem
      obtain rfl := copyName_inj (name.symm.trans same)
      rw [hi] at at'
      obtain rfl := Option.some.inj at'
      exact init
  change (List.foldl (writeArg _) (({} : Store).beginActivation _) (e.2 ++ copies cells)).root? _ = _
  cases init : cl.initialCopy with
  | none =>
    refine (foldOther _ _ _ _ fun arg mem eq => ?_).trans rfl
    have h := names arg mem (Root.binding.inj eq).2.symm
    rw [init] at h
    cases h
  | some h =>
    refine foldLookup _ _ _ _ _ (List.mem_append_right _ ?_) fun arg mem same => ?_
    · refine List.mem_filterMap.mpr ⟨(i, cl), ?_, ?_⟩
      · have bound := (List.getElem?_eq_some_iff.mp hi).1
        have value := (List.getElem?_eq_some_iff.mp hi).2
        refine List.mem_iff_getElem.mpr ⟨i, by simpa using bound, ?_⟩
        rw [List.getElem_zip, List.getElem_range, value]
      · change cl.initialCopy.map _ = _
        rw [init]
        rfl
    · have value := names arg mem same
      rw [init] at value
      obtain ⟨name, held⟩ := arg
      obtain rfl := Option.some.inj value
      exact congrArg (·, _) same

end Launch

/-- The outer member's obligations give the isolated step. Protection at
the pause then fixes the values that select the nested launch. -/
theorem memberJoinLaunch_of (restrict : MemberFactsRestrict)
    (places : MemberPlacesStable) : MemberJoinLaunch := by
  intro C P Q _ c env J V den T m facts y key st b ids n start wait pos
  obtain ⟨after, step, launched, _⟩ := Launch.launch restrict places facts wait pos
  exact ⟨after, step, launched⟩

end Kernel
