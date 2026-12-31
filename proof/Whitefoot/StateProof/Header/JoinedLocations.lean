module

public import Whitefoot.StateProof.Basics
public import Whitefoot.StateSourceCode

/-!
# Suffixes at a loop's header [REF-1]

An input can project below a saved location. The header joins that
location by its prefix, folding the projection into the unknown tail.
Only a subsequent projection can supply a new suffix.
-/

@[expose] public section


namespace Kernel.StateProof.SavedInput

variable {σ : StateSetting}

/-- Settled summaries start with no steps below an unknown tail.
A projection can add them to an input location later. -/
def NoSuffix (h : HeaderInfo) : Prop :=
  ∀ r ls, (r, ls) ∈ h.summaries → ∀ l ∈ ls, l.suffix = []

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

theorem join_many (ds : List HeaderLoc) {ls : List HeaderLoc} (ok : EmptySuffixes ls) :
    EmptySuffixes (ds.foldl joinLoc ls) := by
  induction ds generalizing ls with
  | nil => exact ok
  | cons d ds ih => exact ih (join_empty ok d)

theorem join_inputs (hs : List (SPt × HeaderInfo)) (inputs : List (State σ)) (r : String) {ls : List HeaderLoc}
    (ok : EmptySuffixes ls) :
    EmptySuffixes (inputs.foldl (fun acc st =>
      ((st.rootVer r).toList.flatMap (FnCode.locations hs st)).foldl joinLoc acc) ls) := by
  induction inputs generalizing ls with
  | nil => exact ok
  | cons st inputs ih => exact ih (join_many ((st.rootVer r).toList.flatMap (FnCode.locations hs st)) ok)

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
    exact join_inputs hs (c.headerInputs (c.statesWith hs) q) _ old

end Kernel.StateProof.SavedInput
