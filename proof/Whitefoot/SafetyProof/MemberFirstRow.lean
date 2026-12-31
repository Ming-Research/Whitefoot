module

public import Whitefoot.OwnProofs.RowPrefixPositions
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.SafetyProof.SourceBirth
public import Whitefoot.ConcurrencyProof.ReplayKeep
public import Whitefoot.OwnProofs.RowSteps

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

/-- Check the actual redirected roots, including consumes and claims. -/
theorem untouchedRoot {P : Type} {r : StrandReach} {start row : Row P}
    {initial s : Store} {events : List RowEvent}
    (path : RowPrefix r start initial row s events) {root : Root}
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) :
    s.root? root = initial.root? root := by
  induction path with
  | entry => rfl
  | @step row s acc a added next t _ move ih =>
    rw [RowEvent.accesses_append, move.one_access] at kept
    refine Eq.trans ?_ (ih fun b mem => kept b (List.mem_append_left _ mem))
    have off := kept a (List.mem_append_right _ (List.mem_singleton_self _))
    cases move with
    | read => rfl
    | consume ha _ _ put =>
      subst a
      exact ReplayKeep.put_root_other put (off rfl).symm
    | write ha _ put =>
      subst a
      exact ReplayKeep.put_root_other put (off rfl).symm
    | @claim _ _ _ _ _ _ value _ ha _ _ _ put =>
      subst a
      cases value with
      | none => cases Option.some.inj put; rfl
      | some v => exact ReplayKeep.put_root_other put (off rfl).symm

/-- Row edits may clear a binding but do not end its activation. -/
theorem rootAtCut {P : Type} {r : StrandReach} {start row : Row P}
    {initial s : Store} {events : List RowEvent}
    (path : RowPrefix r start initial row s events) (root : Root) :
    s.rootExists root = initial.rootExists root := by
  induction path with
  | entry => rfl
  | step _ move ih =>
    rcases move.storeEffect with ⟨rfl, _⟩ | ⟨_, put, _⟩
    · exact ih
    · exact (ReplayKeep.put_rootExists put root).trans ih

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- The child runs the indexed source point in its own activation. -/
theorem firstFrame (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y, 0) := by
  have found := (batch.batch.children k.index _ (List.getElem?_eq_getElem L.index)).2
  have idEq := L.id
  subst y
  rw [Option.some.inj (lookup.symm.trans found)] at top
  have frame := Option.some.inj top
  rw [← frame]
  exact ⟨rfl, rfl⟩

theorem firstBinding (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : MemberEntry.SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
    (x : String) (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true →
      a.place.root ≠ .binding (y, 0) x) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y, 0) ∧
    s.root? (.binding (y, 0) x) =
      (bindArgs {} (y, 0) ((es[k.index]'L.index).2 ++ Launch.copies cs)).root? (.binding (y, 0) x) := by
  obtain ⟨point, act⟩ := firstFrame L batch lookup top
  refine ⟨point, act, (untouchedRoot path kept).trans ?_⟩
  have idEq := L.id
  subst y
  exact batch.batch.bindings k.index _ (List.getElem?_eq_getElem L.index) x

#print axioms firstBinding

theorem firstLive (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {row : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
    (name : String) : f.act = (y,0) ∧ s.rootExists (.binding (y,0) name) = true := by
  refine ⟨(firstFrame L batch lookup top).2, ?_⟩
  rw [rootAtCut path, Store.rootExists, List.contains_iff_mem, L.id]
  exact (batch.batch.installed.entry k.index _ (List.getElem?_eq_getElem L.index)).2.2.1

/-- A whole mark starts vacant. Even an intervening write to its root
does not remove the member activation or require a read of that root. -/
theorem firstMark (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : MemberEntry.SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {dest : Place} {v : Owned} {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write dest (.owned v) next) s events)
    {i : Nat} {cell : Place} (mark : cs[i]? = some ⟨cell, .mark v, none⟩)
    (hit : child.reached dest = copyPlace (y,0) i) :
    (ms (j+1)).store.get? (child.reached dest) = none ∧
    ({ kind := .write, place := child.reached dest } : Access).defined s child.reach.writeHolding = true ∧
    s.takesAt (child.reached dest) v = true := by
  have live := (firstLive L batch lookup top path (copyName i)).2
  rw [hit]
  refine ⟨?_, ?_, rfl⟩
  · rw [L.id]
    exact batch.batch.copies k.index _ (List.getElem?_eq_getElem L.index) i _ mark
  · simp [Access.defined, Store.placeExists, copyPlace, Place.binding, live, Access.admitted]

#print axioms firstMark

end Kernel.MemberEntry

namespace Kernel.MemberEntry

variable {r : StrandReach} {start row next rest : Row SourcePt} {initial s t u : Store}
  {pre added events : List RowEvent} {a : Access}

/-- Compare cuts by access count. A binding can add a second event
to the same access, and a claim can leave the store unchanged. -/
theorem keptSince (before : RowPrefix r start initial row s pre)
    (later : RowPrefix r start initial rest u events)
    (le : (RowEvent.accesses pre).length ≤ (RowEvent.accesses events).length)
    (q : Place) (apart : ∀ b ∈ (RowEvent.accesses events).drop (RowEvent.accesses pre).length,
      b.writes = true → b.place.overlaps q = false) : u.get? q = s.get? q := by
  induction later with
  | entry =>
    rw [(RowPrefix.same_cut default before .entry (Nat.le_zero.mp le)).1]
  | @step row₁ s₁ acc b more next₁ t₁ path move ih =>
    by_cases earlier : (RowEvent.accesses pre).length ≤ (RowEvent.accesses acc).length
    · rw [RowEvent.accesses_append, move.one_access, List.drop_append_of_le_length earlier] at apart
      refine Eq.trans ?_ (ih earlier fun x mem => apart x (List.mem_append_left _ mem))
      rcases move.storeEffect with ⟨rfl, _⟩ | ⟨v, put, write, _⟩
      · rfl
      · exact StateProof.get?_put_apart put (apart b (List.mem_append_right _ (List.mem_singleton_self _))
          (by simp [Access.writes, write]))
    · have eq : (RowEvent.accesses pre).length = (RowEvent.accesses (acc ++ more)).length := by
        rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton] at le ⊢
        omega
      rw [(RowPrefix.same_cut default before (path.step move) eq).1]

/-- Compare a later cut with the cut immediately following this access. -/
private theorem afterAccess (before : RowPrefix r start initial row s pre)
    (edit : RowAdvance r row s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length) (q : Place)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps q = false) : u.get? q = t.get? q := by
  have count : (RowEvent.accesses (pre ++ added)).length = (RowEvent.accesses pre).length + 1 := by
    rw [RowEvent.accesses_append, edit.one_access, List.length_append, List.length_singleton]
  exact keptSince (before.step edit) later (by rw [count]; exact lt) q (by rw [count]; exact apart)

theorem afterConsume {p : Place} {k : Held → Row SourcePt} {mark : Bool}
    (before : RowPrefix r start initial (.consume p k mark) s pre)
    (edit : RowAdvance r (.consume p k mark) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false) :
    ∃ old, s.get? a.place = some old ∧ next = k old ∧
      added = [.access a (if mark then some old else none)] ∧ u.get? a.place = none := by
  rw [afterAccess before edit later lt _ apart]
  cases edit with
  | consume _ _ get put => exact ⟨_, get, rfl, rfl, StateProof.get?_put_self put⟩

theorem afterClaim {p : Place} {k : Held → Row SourcePt} {update : Held → Option Held}
    (before : RowPrefix r start initial (.claim p update k) s pre)
    (edit : RowAdvance r (.claim p update k) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false) :
    ∃ old, s.get? a.place = some old ∧ next = k old ∧ added = [.access a (update old)] ∧
      u.get? a.place = some ((update old).getD old) := by
  rw [afterAccess before edit later lt _ apart]
  cases edit with
  | @claim _ _ _ _ _ old value _ _ _ get changeValue put =>
    refine ⟨old, get, rfl, ?_⟩
    rw [changeValue]
    refine ⟨rfl, ?_⟩
    cases value with
    | none => cases Option.some.inj put; exact get
    | some v => exact StateProof.get?_put_self put

#print axioms afterConsume
#print axioms afterClaim

/-- All descendants come from the installed value until another edit
overlaps the particular descendant being read. -/
theorem afterPut (before : RowPrefix r start initial row s pre)
    (edit : RowAdvance r row s a added next t) {v : Option Held} (put : s.put a.place v = some t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length) (d : Path)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps ⟨a.place.root, a.place.path ++ d⟩ = false) :
    u.get? ⟨a.place.root, a.place.path ++ d⟩ = StorePut.descend v d := by
  rw [afterAccess before edit later lt _ apart,
    StorePut.get?_append, StateProof.get?_put_self put]

theorem afterWrite {p : Place} {v : Held}
    (before : RowPrefix r start initial (.write p v next) s pre)
    (edit : RowAdvance r (.write p v next) s a added next t)
    (later : RowPrefix r start initial rest u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length) (d : Path)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps ⟨a.place.root, a.place.path ++ d⟩ = false) :
    u.get? ⟨a.place.root, a.place.path ++ d⟩ = StorePut.descend (some v) d := by
  apply afterPut before edit _ later lt d apart
  cases edit with
  | write _ _ put => exact put

#print axioms afterWrite

end Kernel.MemberEntry
