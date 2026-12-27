import Whitefoot.StateProof.Header.SavedInput
import Whitefoot.StateSourceCode

/-!
# Suffixes at a loop's header [REF-1]

An input can project below a saved location. The header joins that
location by its prefix, folding the projection into the unknown tail.
Only a subsequent projection can supply a new suffix.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof.SavedInput

variable {σ : StateSetting}

def EmptySuffixes (ls : List HeaderLoc) : Prop := ∀ l ∈ ls, l.suffix = []

theorem join_empty {ls : List HeaderLoc} (ok : EmptySuffixes ls) (l : HeaderLoc) :
    EmptySuffixes (joinLoc ls l) := by
  intro d hd
  unfold joinLoc at hd
  split at hd
  · obtain ⟨t, ht, eq⟩ := List.mem_map.1 hd
    split at eq <;> subst d <;> exact ok t ht
  · rcases List.mem_append.1 hd with old | new
    · exact ok d old
    · rw [List.mem_singleton.1 new]

theorem join_inputs (inputs : List (State σ)) (r : String) {ls : List HeaderLoc}
    (ok : EmptySuffixes ls) :
    EmptySuffixes (inputs.foldl (fun acc st =>
      ((st.rootVer r).toList.flatMap st.locationsOf).foldl joinLoc acc) ls) := by
  induction inputs generalizing ls with
  | nil => exact ok
  | cons st inputs ih =>
    rw [List.foldl_cons]
    apply ih
    generalize (st.rootVer r).toList.flatMap st.locationsOf = ds
    induction ds generalizing ls with
    | nil => exact ok
    | cons d ds rest => exact rest (join_empty ok d)

def SettledShapes (hs : List (SPt × HeaderInfo)) : Prop :=
  ∀ x ∈ hs, NoSuffix x.2

theorem round_shapes (c : FnCode σ) (gone : List (SPt × String)) {hs : List (SPt × HeaderInfo)}
    (ok : SettledShapes hs) : SettledShapes (c.joinRound gone hs) := by
  intro x hx
  obtain ⟨⟨q, h⟩, mem, rfl⟩ := List.mem_map.1 hx
  intro r ls hr
  obtain ⟨y, _, eq⟩ := List.mem_filterMap.1 hr
  have old : EmptySuffixes ((h.summaries.lookup y).getD []) := by
    cases found : h.summaries.lookup y with
    | none => exact fun _ m => by cases m
    | some ds => exact ok (q, h) mem y ds (StateProof.mem_of_lookup _ found)
  dsimp only at eq
  split at eq
  · cases eq
  · cases eq
    exact join_inputs _ _ old

theorem rounds_shapes (c : FnCode σ) (gone : List (SPt × String)) (fuel : Nat)
    {hs result : List (SPt × HeaderInfo)} (ok : SettledShapes hs)
    (ran : c.rounds gone fuel hs = some result) : SettledShapes result := by
  induction fuel generalizing hs with
  | zero => cases ran
  | succ n ih =>
    rw [FnCode.rounds] at ran
    dsimp only at ran
    split at ran
    · cases ran
      exact ok
    · exact ih (round_shapes c gone ok) ran

end Kernel.DescribeProof.SavedPlaces
