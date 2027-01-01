module

public import Whitefoot.Rows
public import Whitefoot.FrozenBorrow
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.StateProof.Basics
public import Whitefoot.PremiseFormsProof

/-! # Direct projection through a frozen handle [SHARE-3] -/

@[expose] public section

namespace Kernel.FrozenField

variable {P : Type} {p : KeyedPlace} {field : Option Nat}
  {k : KeyedPlace → Row P} {r : StrandReach} {s out : Store}
  {prior es : List RowEvent} {ctl : Control P} {kept : ObjId → Prop}

def access (r : StrandReach) (p : KeyedPlace) : Access :=
  { kind := .read, place := p.place.redirectBy r.redirect }

/-- Keep the exact evaluation of the suffix, including its initial event
prefix and its inherited dependencies. No later read supplies the handle. -/
theorem executed (run : execRow r (withField true field p k) s prior = .ok out es ctl) :
    ∃ o, (access r p).defined s r.holding = true ∧
      s.get? (access r p).place = some (.owned (.handle o)) ∧
      execRow r (k ⟨⟨.frozen o, []⟩, p.keys⟩) s
        (prior ++ [.access (access r p) none]) = .ok out es ctl := by
  simp only [withField, ↓reduceIte] at run
  rw [execRow] at run
  cases hd : (access r p).defined s r.holding <;>
    cases hv : s.get? (access r p).place <;>
    simp only [access] at hd hv <;> simp only [hd, hv, reduceCtorEq] at run
  rename_i h
  cases h with
  | owned v =>
    cases v <;> try cases run
    exact ⟨_, rfl, rfl, run⟩
  | ref => cases run
  | range => cases run

/-- A handle read from a binding or held state, or in a frozen object that is
selected already or kept. Locality is needed only in the first case. -/
def Origin (kept : ObjId → Prop) (s : Store) (st : Strand P) (f : Frame P) (reads : List Access) (q : Place) : Prop :=
  (LocalTo [s] f.act st.reach.redirect q ∧
    ((∃ a n, q.root = .binding a n) ∨ ∃ t, q.root = .state t ∧ t ∈ st.reach.holding)) ∨
  ∃ t, q.root = .frozen t ∧ (SelectsHandle kept s st f (ReadIn reads) t ∨ kept t)

theorem selected {st : Strand P} {f : Frame P} {o : ObjId} {later : List Access}
    (got : s.get? (access st.reach p).place = some (.owned (.handle o)))
    (from_ : Origin kept s st f (RowEvent.accesses prior)
      (access st.reach p).place) :
    SelectsHandle kept s st f (ReadIn
      (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  have read : ReadIn (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)
      (access st.reach p).place := by
    apply List.mem_append_left
    simp [RowEvent.accesses, access]
  rcases from_ with ⟨loc, root⟩ | ⟨t, root, earlier | here⟩
  · exact .selected read loc got List.mem_cons_self root
  · refine .frozen (earlier.mono (fun _ => id) ?_) read root got List.mem_cons_self
    intro q hq
    apply List.mem_append_left
    unfold RowEvent.accesses
    rw [List.filterMap_append]
    exact List.mem_append_left _ hq
  · exact .field here read root got List.mem_cons_self

/-- At a row cut, only the handle cell has to agree with the initial
store. The suffix may read other cells written earlier in this row. -/
theorem atCut {m : Machine P} {st : Strand P} {f : Frame P}
    (run : execRow st.reach (withField true field p k) s prior = .ok out es ctl)
    (same : m.store.get? (access st.reach p).place = s.get? (access st.reach p).place)
    (source : Origin kept m.store st f (RowEvent.accesses prior) (access st.reach p).place) :
    ∃ o, s.get? (access st.reach p).place = some (.owned (.handle o)) ∧
      execRow st.reach (k ⟨⟨.frozen o, []⟩, p.keys⟩) s
        (prior ++ [.access (access st.reach p) none]) = .ok out es ctl ∧
      ∀ later, SelectsHandle kept m.store st f (ReadIn
        (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  obtain ⟨o, _, got, suffix⟩ := executed run
  exact ⟨o, got, suffix, fun _ => selected (p := p) (same.trans got) source⟩

/-- The projection in the common place walker, before any suffix step. -/
theorem stepsAtCut {m : Machine P} {st : Strand P} {f : Frame P}
    {prm : RowParams} {src : Source} {a : ActId} {scope : List (String × String)}
    {fuel : Nat} {step : Tree} {rest : List Tree} {dot name : Tok}
    (shape : step.kids = [.leaf dot, .leaf name])
    (cell : prm.throughFrozen src step = true)
    (run : execRow st.reach (withSteps prm src a scope (fuel + 1) p (step :: rest) k) s prior =
      .ok out es ctl)
    (same : m.store.get? (access st.reach p).place = s.get? (access st.reach p).place)
    (source : Origin kept m.store st f (RowEvent.accesses prior) (access st.reach p).place) :
    ∃ o, s.get? (access st.reach p).place = some (.owned (.handle o)) ∧
      execRow st.reach (withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k) s
        (prior ++ [.access (access st.reach p) none]) = .ok out es ctl ∧
      ∀ later, SelectsHandle kept m.store st f (ReadIn
        (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  simp only [withSteps, shape, cell] at run
  exact atCut run same source

/-- Earlier moves and claims can touch other fields of the same root. -/
theorem beforeRead {start row : Row P} {initial : Store} {q : Place}
    (path : RowPrefix r start initial row s prior)
    (apart : ∀ a ∈ RowEvent.accesses prior, a.writes = true → a.place.overlaps q = false) :
    s.get? q = initial.get? q := by
  induction path with
  | entry => rfl
  | @step row u acc a added next t _ move ih =>
    rw [RowEvent.accesses_append, move.one_access] at apart
    refine Eq.trans ?_ (ih fun b mem => apart b (List.mem_append_left _ mem))
    rcases move.storeEffect with ⟨rfl, _⟩ | ⟨_, put, write, _⟩
    · rfl
    · exact StateProof.get?_put_apart put (apart a (List.mem_append_right _ (List.mem_singleton_self _))
        (by simp [Access.writes, write]))

/-- After the handle read, even if the suffix stops, the next cut keeps
the store and records exactly one new read. Its source is in the prefix. -/
theorem afterRead {start : Row P} {initial : Store} {st : Strand P} {f : Frame P}
    {prm : RowParams} {src : Source} {a : ActId} {scope : List (String × String)}
    {fuel : Nat} {step : Tree} {rest : List Tree} {dot name : Tok} {o : ObjId}
    (shape : step.kids = [.leaf dot, .leaf name])
    (cell : prm.throughFrozen src step = true)
    (path : RowPrefix st.reach start initial
      (withSteps prm src a scope (fuel + 1) p (step :: rest) k) s prior)
    (apart : ∀ b ∈ RowEvent.accesses prior, b.writes = true →
      b.place.overlaps (access st.reach p).place = false)
    (source : Origin kept initial st f (RowEvent.accesses prior) (access st.reach p).place)
    (defined : (access st.reach p).defined s st.reach.holding = true)
    (got : s.get? (access st.reach p).place = some (.owned (.handle o))) :
    RowPrefix st.reach start initial
      (withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k) s
      (prior ++ [.access (access st.reach p) none]) ∧
    ∀ later, SelectsHandle kept initial st f (ReadIn
      (RowEvent.accesses (prior ++ [.access (access st.reach p) none]) ++ later)) o := by
  have atEntry := (beforeRead path apart).symm.trans got
  refine ⟨?_, fun _ => selected (p := p) atEntry source⟩
  simp only [withSteps, shape, withField, cell, ↓reduceIte] at path
  exact path.step (.read rfl defined got)

open FrozenBorrow

def handleRead (r : StrandReach) (p : KeyedPlace) (s : Store) (prior : List RowEvent) (o : ObjId) : Read :=
  ⟨prior, s, p.place, access r p, .owned (.handle o)⟩

variable {c : FrozenBorrow.Context P} {o : ObjId} {prm : RowParams} {src : Source} {a : ActId}
  {scope : List (String × String)} {fuel : Nat} {step : Tree} {rest : List Tree}

/-- The cut immediately before the field projection. No success of the
suffix or of the enclosing row is required. -/
structure Cut (c : FrozenBorrow.Context P) (prm : RowParams) (src : Source) (a : ActId)
    (scope : List (String × String)) (fuel : Nat) (p : KeyedPlace) (step : Tree)
    (rest : List Tree) (k : KeyedPlace → Row P) (s : Store) (prior : List RowEvent) (o : ObjId) : Prop where
  shape : ∃ dot name, step.kids = [.leaf dot, .leaf name]
  cell : prm.throughFrozen src step = true
  path : RowPrefix c.strand.reach c.row c.machine.store
    (withSteps prm src a scope (fuel + 1) p (step :: rest) k) s prior
  apart : ∀ b ∈ RowEvent.accesses prior, b.writes = true →
    b.place.overlaps (access c.strand.reach p).place = false
  defined : (access c.strand.reach p).defined s c.strand.reach.holding = true
  got : s.get? (access c.strand.reach p).place = some (.owned (.handle o))

theorem Cut.crossing (cut : Cut c prm src a scope fuel p step rest k s prior o) :
    Crossing c (prior ++ [.access (access c.strand.reach p) none])
      (handleRead c.strand.reach p s prior o) o := by
  refine ⟨⟨?_, rfl, cut.defined, cut.got⟩, ⟨[], rfl⟩, rfl, (beforeRead cut.path cut.apart).symm⟩
  obtain ⟨dot, name, shape⟩ := cut.shape
  have path := cut.path
  simp only [withSteps, shape, withField, cut.cell, ↓reduceIte] at path
  exact ⟨_, path⟩

private theorem intactRead (c : FrozenBorrow.Context P) (prior : List RowEvent) (p : KeyedPlace) (ls : List Link) :
    Intact ls ((FrozenBorrow.history c (prior ++ [.access (access c.strand.reach p) none])).toList.drop
      (FrozenBorrow.history c prior).size) := by
  let event : Event :=
    { strand := c.strand.id
      kind := .access (access c.strand.reach p)
      origin := c.machine.originOf c.strand.id }
  have eq : FrozenBorrow.history c (prior ++ [.access (access c.strand.reach p) none]) =
      FrozenBorrow.history c prior ++ #[event] := by
    apply Array.ext'
    simp [FrozenBorrow.history, RowEvent.toEvKind, event]
  rw [eq, Array.toList_append, List.drop_left' (by simp)]
  intro l _ e he
  obtain rfl := List.mem_singleton.mp he
  rfl

theorem Cut.advance (cut : Cut c prm src a scope fuel p step rest k s prior o) :
    RowPrefix c.strand.reach c.row c.machine.store
      (withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k) s
      (prior ++ [.access (access c.strand.reach p) none]) := by
  obtain ⟨dot, name, shape⟩ := cut.shape
  have path := cut.path
  simp only [withSteps, shape, withField, cut.cell, ↓reduceIte] at path
  exact path.step (.read rfl cut.defined cut.got)

/-- After crossing, the next read is at the actual suffix cut. -/
theorem Cut.useRead (cut : Cut c prm src a scope fuel p step rest k s prior o)
    {q : Place} {next : Held → Row P} {v : Held}
    (suffix : withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k = .read q next)
    (defined : Access.defined { kind := .read, place := q.redirectBy c.strand.reach.redirect }
      s c.strand.reach.holding = true)
    (got : s.get? (q.redirectBy c.strand.reach.redirect) = some v) :
    Occurs c ⟨prior ++ [.access (access c.strand.reach p) none], s, q,
      { kind := .read, place := q.redirectBy c.strand.reach.redirect }, v⟩ := by
  have after := cut.advance
  rw [suffix] at after
  exact ⟨⟨next, after⟩, rfl, defined, got⟩

/-- Only field and payload steps intervene here. The suffix supplies
the exact read instruction, so a read elsewhere of an equal object
cannot stand in for this operand. -/
theorem Cut.direct (cut : Cut c prm src a scope fuel p step rest k s prior o)
    (loc : LocalTo [c.machine.store] c.frame.act c.strand.reach.redirect (access c.strand.reach p).place)
    (root : (∃ b n, (access c.strand.reach p).place.root = .binding b n) ∨
      ∃ t, (access c.strand.reach p).place.root = .state t ∧ t ∈ c.strand.reach.holding)
    (kind : FrozenBorrow.Kind c.machine o .frozen)
    {q : Place} {next : Held → Row P} {v : Held}
    (suffix : withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k = .read q next)
    (target : (q.redirectBy c.strand.reach.redirect).root = .frozen o)
    (defined : Access.defined { kind := .read, place := q.redirectBy c.strand.reach.redirect }
      s c.strand.reach.holding = true)
    (got : s.get? (q.redirectBy c.strand.reach.redirect) = some v) :
    Checked c ⟨⟨prior ++ [.access (access c.strand.reach p) none], s, q,
      { kind := .read, place := q.redirectBy c.strand.reach.redirect }, v⟩,
      .direct (handleRead c.strand.reach p s prior o)⟩ o := by
  exact ⟨cut.useRead suffix defined got,
    .direct cut.crossing loc root cut.got (intactRead c prior p _) target kind⟩

/-- The previous crossing or saved loan must supply this very handle
location. All parent links are retained at the child's read. -/
theorem Cut.nested (cut : Cut c prm src a scope fuel p step rest k s prior o)
    {parent : FrozenBorrow.Route} {i : ObjId}
    (fromParent : FrozenBorrow.Source c prior s (access c.strand.reach p).place parent i)
    (safe : parent.protectedAt c.machine s
      (FrozenBorrow.history c (prior ++ [.access (access c.strand.reach p) none])))
    (kind : FrozenBorrow.Kind c.machine o .frozen)
    {q : Place} {next : Held → Row P} {v : Held}
    (suffix : withSteps prm src a scope fuel ⟨⟨.frozen o, []⟩, p.keys⟩ rest k = .read q next)
    (target : (q.redirectBy c.strand.reach.redirect).root = .frozen o)
    (defined : Access.defined { kind := .read, place := q.redirectBy c.strand.reach.redirect }
      s c.strand.reach.holding = true)
    (got : s.get? (q.redirectBy c.strand.reach.redirect) = some v) :
    Checked c ⟨⟨prior ++ [.access (access c.strand.reach p) none], s, q,
      { kind := .read, place := q.redirectBy c.strand.reach.redirect }, v⟩,
      .nested parent i (handleRead c.strand.reach p s prior o)⟩ o := by
  refine ⟨cut.useRead suffix defined got,
    .nested cut.crossing fromParent safe ?_ (intactRead c prior p _) target kind⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl | old
  · exact cut.got
  · exact (fromParent.chain.2 l old).2.1

#print axioms Cut.nested
#print axioms Cut.crossing
#print axioms Cut.direct
#print axioms beforeRead
#print axioms afterRead
#print axioms stepsAtCut
#print axioms atCut

#print axioms executed
#print axioms selected

end Kernel.FrozenField
