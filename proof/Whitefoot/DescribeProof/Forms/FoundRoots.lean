module

public import Whitefoot.DescribeProof.Expressions.ReadingRoots
public import Whitefoot.DescribeProof.Forms.PartReads
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.OwnProofs.RowSteps

/-!
# Roots at a found place and after taking parts (part L8, #2122)

The walk of a found place gives the row prefix at the very same store.
For a delayed consumption the two stores can disagree. At a root the row
has already taken from, use the recorded access and the fact that no row
instruction removes an activation.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

private theorem advanced_root {P : Type} {reach : StrandReach} {row next : Row P}
    {s t : Store} {a : Access} {added : List RowEvent} (move : RowAdvance reach row s a added next t) :
    s.rootExists a.place.root = true := by
  cases move with
  | read _ hd _ | consume _ hd _ _ | write _ hd _ | claim _ hd _ _ _ =>
    simp only [Access.defined, Store.placeExists, Bool.and_eq_true] at hd
    exact hd.1.1.1.1

private theorem accessed_root {P : Type} {reach : StrandReach} {start row : Row P}
    {initial t : Store} {events : List RowEvent} (path : RowPrefix reach start initial row t events)
    {x : Access} (mem : x ∈ RowEvent.accesses events) : t.rootExists x.place.root = true := by
  induction path with
  | entry => cases mem
  | @step earlier u acc a added next final _ move ih =>
    have same : final.rootExists x.place.root = u.rootExists x.place.root := by
      cases x.place.root <;> simp only [Store.rootExists, RowFormedStep.advance_acts move]
    rw [same]
    rw [RowEvent.accesses_append, move.one_access] at mem
    rcases List.mem_append.1 mem with before | last
    · exact ih before
    · rw [List.mem_singleton.1 last]
      exact advanced_root move

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {row : Row SourcePt}
  {st0 : State (R.setting src)} {a : ArrivalAt (R.setting src)} {done : List (Act (R.setting src))}
  {acc : List RowEvent}

/-- The store used for the read, including any intervening steady acts
at the same arrival. This is the `exists_` premise of #2181. -/
theorem Found.roots_exist {fn : SourceFn} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    {p tag acts q place inputs held}
    (atPlace : Found R src m prior s f st0 inputs strand fn rd fuel written p tag acts q place done a held acc)
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) :
    ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true := by
  obtain ⟨_, _, _, _, path, _⟩ := atPlace.path
  exact prefix_roots_exist h free reach ready found path

/-- A root disjoint from the delayed consumptions has the same contents
in the prefix store. For the other roots the consumption itself is evidence. -/
theorem Ahead.roots_exist {taken : List Place} {u : Store}
    (ahead : Ahead R src m s f st0 strand row acc done a taken u)
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) :
    ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true := by
  intro r full
  rw [← ahead.holed.rootExists]
  by_cases hit : ∃ q ∈ taken, q.root = r
  · obtain ⟨q, mem, eq⟩ := hit
    obtain ⟨x, v, recorded, _, same⟩ := (ahead.eaten q mem).2
    have used : x ∈ RowEvent.accesses acc := List.mem_filterMap.2 ⟨.access x v, recorded, rfl⟩
    rw [← eq, ← same]
    exact accessed_root ahead.path used
  · have apart : ∀ q ∈ taken, q.root ≠ r := fun q mem eq => hit ⟨q, mem, eq⟩
    rw [← ahead.holed.root apart] at full
    exact prefix_roots_exist h free reach ready found ahead.path r full

end Kernel.FormsProof
