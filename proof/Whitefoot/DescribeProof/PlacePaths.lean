module

public import Whitefoot.Rows

/-!
# The path of a place a row reaches with no referent step (part L8, #2259)

A place written with a step, none of them a referent step, lies below the
binding it starts at. So the row that evaluates it goes on alike for two
continuations that agree on every place with a path (`place_congr`).
-/

@[expose] public section


namespace Kernel.DescribeProof.PlacePaths

variable {P : Type} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

/-- Where the place is written with steps and takes no referent step, what it
reaches has a path. -/
def Below (p : Tree) (q : Place) : Prop :=
  ∀ x ss, p.kids = .node "pbase" [.leaf x] :: ss → ss ≠ [] → ss.any isReferentStep = false → q.path ≠ []

/-- Each element of a run is a place with a path. -/
def Inner : Held → Prop
  | .range _ es _ => ∀ e ∈ es, e.path ≠ []
  | _ => True

private theorem extended {a b : Path} (h : b ≠ []) : a ++ b ≠ [] := fun no => h (List.append_eq_nil_iff.mp no).2

private theorem index_inner {h : Held} {i : Nat} {q : Place} (found : derefStep h (.index i) = some (.inl q))
    (inner : Inner h) : q.path ≠ [] := by
  cases h with
  | owned | ref => cases found
  | range b es ks =>
    obtain ⟨e, at_, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact inner _ (List.mem_of_getElem? at_)

private theorem slots_inner {b : RunBase} {ks : List Place} {sub : Subscript} {q : Place} {hd cap : Nat}
    {offs : List Nat} : Inner (.range b (slotPlaces sub q hd cap offs) ks) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact extended (List.cons_ne_nil _ _)

private theorem run_congr {sub? : Option Subscript} {base lo hi : Held} {k l : Held → Row P} (inner : Inner base)
    (same : ∀ h, Inner h → k h = l h) : withRun sub? base lo hi k = withRun sub? base lo hi l := by
  cases base with
  | owned v => simp only [withRun]
  | range b es ks =>
    have key : ∀ (b : RunBase) (i j : Nat) (ks : List Place), k (.range b ((es.drop i).take j) ks) =
        l (.range b ((es.drop i).take j) ks) :=
      fun _ _ _ _ => same _ fun e he => inner e (List.mem_of_mem_drop (List.mem_of_mem_take he))
    simp only [withRun, key]
  | ref q ks =>
    have key : ∀ (b : RunBase) (sub : Subscript) (hd cap : Nat) (offs : List Nat) (ks : List Place),
        k (.range b (slotPlaces sub q hd cap offs) ks) = l (.range b (slotPlaces sub q hd cap offs) ks) :=
      fun _ _ _ _ _ _ => same _ slots_inner
    simp only [withRun, key]

private theorem walk_congr (fuel : Nat) :
    (∀ (p : KeyedPlace) ss (k l : KeyedPlace → Row P),
      (∀ q : KeyedPlace, (ss ≠ [] ∨ p.place.path ≠ [] → ss.any isReferentStep = false → q.place.path ≠ []) →
        k q = l q) →
      withSteps prm src act scope fuel p ss k = withSteps prm src act scope fuel p ss l) ∧
    (∀ (h : Held) s ss (k l : KeyedPlace → Row P),
      (∀ q : KeyedPlace, (Inner h → ss.any isReferentStep = false → q.place.path ≠ []) → k q = l q) →
      withRangeStep prm src act scope fuel h s ss k = withRangeStep prm src act scope fuel h s ss l) ∧
    (∀ (h : Held) ss (k l : KeyedPlace → Row P),
      (∀ q : KeyedPlace, (Inner h → ss.any isReferentStep = false → q.place.path ≠ []) → k q = l q) →
      withElement prm src act scope fuel h ss k = withElement prm src act scope fuel h ss l) := by
  have tail : ∀ {s : Tree} {rest : List Tree}, (s :: rest).any isReferentStep = false →
      rest.any isReferentStep = false := fun h => by
    rw [List.any_cons] at h
    exact (Bool.or_eq_false_iff.mp h).2
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp only [withSteps, withRangeStep, withElement]
  | succ fuel ih =>
    obtain ⟨steps, range, element⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro p ss k l same
      cases ss with
      | nil =>
        rw [withSteps, withSteps]
        exact same p fun some_ _ => some_.resolve_left fun no => no rfl
      | cons s rest =>
        cases plain : (s :: rest).any isReferentStep with
        | true =>
          rw [show k = l from funext fun q => same q fun _ no => by rw [plain] at no; cases no]
        | false =>
          have step : isReferentStep s = false := by
            rw [List.any_cons] at plain
            exact (Bool.or_eq_false_iff.mp plain).1
          have below : ∀ q : KeyedPlace, q.place.path ≠ [] →
              withSteps prm src act scope fuel q rest k = withSteps prm src act scope fuel q rest l :=
            fun q path => steps q rest k l fun q' hq => same q' fun _ no => hq (.inr path) (tail no)
          have ranged : withRangeStep prm src act scope fuel p.borrowed s rest k =
              withRangeStep prm src act scope fuel p.borrowed s rest l :=
            range _ _ _ _ _ fun q hq => same q fun _ no => hq True.intro (tail no)
          simp only [withSteps, withSlot]
          repeat' first
            | with_reducible rfl
            | exact ranged
            | exact below _ (extended (List.cons_ne_nil _ _))
            | (rename_i kids
               unfold isReferentStep at step
               rw [kids] at step
               exact Bool.noConfusion (show true = false from step))
            | (refine congrArg (Row.read _) (funext fun _ => ?_))
            | (refine congrArg (withAtom prm src act scope fuel _) (funext fun _ => ?_))
            | (refine congrArg (Row.readKeyBytes _) (funext fun _ => ?_))
            | split
    · intro h s ss k l same
      by_cases inner : Inner h
      · rw [withRangeStep, withRangeStep]
        split
        · refine congrArg (withAtom prm src act scope fuel _) (funext fun _ => ?_)
          refine congrArg (withAtom prm src act scope fuel _) (funext fun _ => ?_)
          exact run_congr inner fun run hr => element run ss k l fun q hq => same q fun _ no => hq hr no
        · rfl
      · rw [show k = l from funext fun q => same q fun yes => absurd yes inner]
    · intro h ss k l same
      cases ss with
      | nil => rw [withElement, withElement]
      | cons s rest =>
        rw [withElement, withElement]
        repeat' first
          | with_reducible rfl
          | exact steps _ _ _ _ fun q hq => same q fun inner no =>
              hq (.inr (index_inner (by assumption) inner)) (tail no)
          | (refine congrArg (withAtom prm src act scope fuel _) (funext fun _ => ?_))
          | split

/-- The row of a place goes on with places below its binding alone where its
steps lead there. -/
theorem place_congr {p : Tree} {k l : KeyedPlace → Row P} (same : ∀ q : KeyedPlace, Below p q.place → k q = l q) :
    withPlace prm src act scope fuel p k = withPlace prm src act scope fuel p l := by
  cases fuel with
  | zero => rw [withPlace, withPlace]
  | succ fuel =>
    rw [withPlace, withPlace]
    split
    · rename_i x ss kids
      split
      · refine (walk_congr fuel).1 _ _ _ _ fun q hq => same q fun x' ss' kids' some_ no => ?_
        rw [kids] at kids'
        cases kids'
        exact hq (.inl some_) no
      · rfl
    · rfl

#print axioms place_congr

end Kernel.DescribeProof.PlacePaths
